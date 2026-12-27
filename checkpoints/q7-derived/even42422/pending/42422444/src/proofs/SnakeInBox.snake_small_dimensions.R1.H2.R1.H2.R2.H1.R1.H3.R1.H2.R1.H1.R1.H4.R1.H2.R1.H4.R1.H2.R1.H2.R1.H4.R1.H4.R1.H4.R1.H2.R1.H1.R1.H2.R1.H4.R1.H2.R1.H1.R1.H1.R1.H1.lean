import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s33857 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 6420151563962208682000) (lf 1171593) (lf 1171593)) (node (lf 3892674603) (lf 1157507577135939598) (lf 3892674603) (lf 3892674603)) (node (lf 117111747322053) (lf 7453250299084138692628) (lf 117111747322053) (lf 117111747322053)) (lf 1810593)) (node (node (lf 9346855575561) (lf 7379409283991684235292) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686381) (lf 88521021685786) (lf 16174686381) (lf 16174686381)) (node (lf 14027448523) (lf 91270471270436) (lf 14027448523) (lf 14027448523)) (lf 16846332147)) (node (node (lf 84628054252200188107210760) (lf 8043699237328807100446) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7010591510958326464662) (lf 1126007669787672644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 9224471008630530801706) (lf 134704470204565) (lf 134704470204565)) (lf 68727732084845)) (node (node (lf 86441664369572614550765582) (lf 9372026955618059157562) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8389107771) (lf 74774710419464) (lf 8389107771) (lf 8389107771)) (lf 120410684874907) (lf 3424565))) (node (node (node (lf 11342585993) (lf 7822176171160722800656) (lf 11342585993) (lf 11342585993)) (node (lf 59926403915789) (lf 1157559254183215118) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270217) (lf 9002956945263654748180) (lf 14564270217) (lf 14564270217)) (lf 15369543845)) (node (node (lf 114910844559501) (lf 6862972507520915324956) (lf 114910844559501) (lf 114910844559501)) (node (lf 133053390700723) (lf 141298250907684) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027448465) (lf 93469628776486) (lf 14027448465) (lf 14027448465)) (lf 139104664576213)) (node (node (lf 50029859676187) (lf 9297942734051098345516) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622839) (lf 1319030) (lf 16711622839) (lf 16711622839)) (node (lf 122060287959250) (lf 9002956961756329164850) (lf 122060287959250) (lf 122060287959250)) (lf 14093889002893308837950)) (node (node (lf 1319071) (lf 9372081028500401651824) (lf 1319071) (lf 1319071)) (node (lf 1564735) (lf 9002812825677532119052) (lf 1564735) (lf 1564735)) (lf 6241755165) (lf 3457359))) (node (node (node (lf 41783321034765) (lf 9372080975723843518480) (lf 41783321034765) (lf 41783321034765)) (node (lf 1433647) (lf 945844442366623764) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 115458787917846) (lf 44535388921925) (lf 44535388921925)) (lf 1925291)) (node (node (lf 117108525703317) (lf 9371864809538799108124) (lf 117108525703317) (lf 117108525703317)) (node (lf 99517816152213) (lf 882798996258062378) (lf 99517816152213) (lf 99517816152213)) (node (lf 133605361377491) (lf 137450094542886) (lf 133605361377491) (lf 133605361377491)) (lf 69827109511223)) (node (node (lf 1286173) (lf 9371783754641110941742) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 141303619682412) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384981) (lf 134153975529546) (lf 14564384981) (lf 14564384981)) (lf 3449251)) (node (node (lf 125356406571173) (lf 1157559253780561928) (lf 125356406571173) (lf 125356406571173)) (node (lf 17114325175) (lf 82472901722126) (lf 17114325175) (lf 17114325175)) (lf 6376054863) (lf 3424615))) (node (node (node (lf 43433863667727) (lf 7600842268271616311320) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226767) (lf 1157559254720086038) (lf 12819226767) (lf 12819226767)) (node (lf 121509793849541) (lf 765696606967513114) (lf 121509793849541) (lf 121509793849541)) (lf 17114734767)) (node (node (lf 47282624118807) (lf 6862999530218191224862) (lf 47282624118807) (lf 47282624118807)) (node (lf 1499191) (lf 909824992068845618) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 111062083518506) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 68727731871803)) (node (node (lf 8117288054694580748428) (lf 9371900852629469298742) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015911211163) (lf 91268592222216) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 115456640647250) (lf 50033349713947) (lf 50033349713947)) (lf 3391773)) (node (node (lf 97318121824421) (lf 801729253753634828) (lf 97318121824421) (lf 97318121824421)) (node (lf 1548465) (lf 9530343438) (lf 1548465) (lf 1548465)) (lf 9371950412022486253726) (lf 3375485)))) (node (node (node (node (lf 1368207) (lf 7895891089861657165840) (lf 1368207) (lf 1368207)) (node (lf 102266259734699) (lf 765700456868823054) (lf 102266259734699) (lf 102266259734699)) (node (lf 125358017413317) (lf 7748434233061047418900) (lf 125358017413317) (lf 125358017413317)) (lf 2105553)) (node (node (lf 44531361898505) (lf 8043492070646436053020) (lf 44531361898505) (lf 44531361898505)) (node (lf 32439284441139) (lf 88521021767706) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893197967) (lf 7231889378995314442276) (lf 13893197967) (lf 13893197967)) (lf 16846315699)) (node (node (lf 119307280507029) (lf 8855419026968287068190) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825655849) (lf 17248632906) (lf 3825655849) (lf 3825655849)) (node (lf 9002984002601856041108) (lf 9002893911361545863218) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329366109)) (node (node (lf 105014032031887) (lf 9371909871923351961676) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389107757) (lf 84671790792716) (lf 8389107757) (lf 8389107757)) (lf 8191345281055680184474) (lf 3408193))) (node (node (node (lf 13490266249) (lf 7895981161854204739600) (lf 13490266249) (lf 13490266249)) (node (lf 97318390292645) (lf 725164212334313492) (lf 97318390292645) (lf 97318390292645)) (node (lf 5235114059) (lf 6125057705276382412822) (lf 5235114059) (lf 5235114059)) (lf 16712081609)) (node (node (lf 7674638256168252850312) (lf 6862999529118679597084) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 29140480991253) (lf 1157518573862993958) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 7231925408891845099558) (lf 16174948553) (lf 16174948553)) (lf 136905641074869)) (node (node (lf 49480036745243) (lf 7527109346167288709164) (lf 49480036745243) (lf 49480036745243)) (node (lf 12416524441) (lf 16778535034) (lf 12416524441) (lf 12416524441)) (node (lf 122060287959190) (lf 9224471013028577312818) (lf 122060287959190) (lf 122060287959190)) (lf 17114587327)) (node (node (lf 1351717) (lf 93469293944874) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 111060070252556) (lf 8523341883) (lf 8523341883)) (lf 16980353243) (lf 3539285))) (node (node (node (lf 112710479126669) (lf 7526974227183351070744) (lf 112710479126669) (lf 112710479126669)) (node (lf 11142112670088899641358) (lf 1157559254585868308) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 42336231399437) (lf 137449020801046) (lf 42336231399437) (lf 42336231399437)) (lf 68727060930637)) (node (node (lf 116558702772373) (lf 9298140883638609985564) (lf 116558702772373) (lf 116558702772373)) (node (lf 134702591025317) (lf 17248370730) (lf 134702591025317) (lf 134702591025317)) (node (lf 133055538446547) (lf 945847189132427302) (lf 133055538446547) (lf 133055538446547)) (lf 8523800663)) (node (node (lf 33537051025421) (lf 9372026949020989390894) (lf 33537051025421) (lf 33537051025421)) (node (lf 94902964506261946789871642) (lf 141303619698804) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368585) (lf 134154512400466) (lf 14564368585) (lf 14564368585)) (lf 3383707)) (node (node (lf 3691372583) (lf 1157503178955145228) (lf 3691372583) (lf 3691372583)) (node (lf 516153) (lf 91268994875406) (lf 516153) (lf 516153)) (lf 6375989279) (lf 3441009))) (node (node (node (lf 42884040736783) (lf 9371765728147973521432) (lf 42884040736783) (lf 42884040736783)) (node (lf 7583703087) (lf 738678859909857306) (lf 7583703087) (lf 7583703087)) (node (lf 121509793800333) (lf 9224254827052323602458) (lf 121509793800333) (lf 121509793800333)) (lf 139654084772046)) (node (node (lf 12282175639) (lf 9371765731446508404766) (lf 12282175639) (lf 12282175639)) (node (lf 34638307680295) (lf 141299190513714) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330785989) (lf 11409473578) (lf 121510330785989) (lf 121510330785989)) (lf 68177976049722)) (node (node (lf 1302559) (lf 9372026953419035902006) (lf 1302559) (lf 1302559)) (node (lf 138001260109995) (lf 97865662087176) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439179) (lf 134148338385004) (lf 121510733439179) (lf 121510733439179)) (lf 3359007)) (node (node (lf 11879653543) (lf 945844441829752844) (lf 11879653543) (lf 11879653543)) (node (lf 1515681) (lf 945833994321805326) (lf 1515681) (lf 1515681)) (lf 761945) (lf 3473789)))) (node (node (node (node (lf 22541666230281) (lf 7600761199080276983824) (lf 22541666230281) (lf 22541666230281)) (node (lf 128655344124075) (lf 17248141326) (lf 128655344124075) (lf 128655344124075)) (node (lf 1477229061658451976) (lf 882786898744475668) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 1990885)) (node (node (lf 82209907356971112272592904) (lf 9371657643955939688476) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3892756531) (lf 801730904430362660) (lf 3892756531) (lf 3892756531)) (node (lf 5436465169) (lf 111061680865316) (lf 5436465169) (lf 5436465169)) (lf 68727597867093)) (node (node (lf 119309428007061) (lf 9372026940224896368670) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825639449) (lf 884769) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587159) (lf 115460666966066) (lf 48934106587159) (lf 48934106587159)) (lf 114852675792889672121417788)) (node (node (lf 8191210140627843104918) (lf 9372081008709192351820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685107357) (lf 6567788564747913576460) (lf 12685107357) (lf 12685107357)) (lf 9224371956382669815962) (lf 3522881))) (node (node (node (lf 110512261243017) (lf 8043564121643404345360) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460059277) (lf 1157516373631746068) (lf 103915460059277) (lf 103915460059277)) (node (lf 129206509478091) (lf 738672809508896790) (lf 129206509478091) (lf 129206509478091)) (lf 136355549839560)) (node (node (lf 46731190542357) (lf 7822257242551085383708) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 17248337958) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 882796793678037030) (lf 50033618231379) (lf 50033618231379)) (lf 134705544077493)) (node (node (lf 120407194837147) (lf 8855401020266358947884) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064422427) (lf 1098989370558283850) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973401673) (lf 13154222148) (lf 5973401673) (lf 5973401673)) (lf 1056893)) (node (node (lf 3490021413) (lf 1157502079175065608) (lf 3490021413) (lf 3490021413)) (node (lf 8523341871) (lf 9396207628) (lf 8523341871) (lf 8523341871)) (lf 14832803997) (lf 3375457))) (node (node (node (lf 112160656195725) (lf 6862900447727854010392) (lf 112160656195725) (lf 112160656195725)) (node (lf 11879702695) (lf 1157515274254319638) (lf 11879702695) (lf 11879702695)) (node (lf 44535388872717) (lf 6272640667264605274138) (lf 44535388872717) (lf 44535388872717)) (lf 68177238007884)) (node (node (lf 1237015) (lf 8043537107742221467678) (lf 1237015) (lf 1237015)) (node (lf 134702859460757) (lf 141298653560874) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995624981) (lf 7748434245155675324458) (lf 51132995624981) (lf 51132995624981)) (lf 113643749955258445950812216)) (node (node (lf 85837127663781805736230924) (lf 8043618184630142189620) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399648939) (lf 7231790284410349322248) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564270233) (lf 966764) (lf 14564270233) (lf 14564270233)) (lf 3490065)) (node (node (lf 12282306727) (lf 1157507577001721868) (lf 12282306727) (lf 12282306727)) (node (lf 466993) (lf 765690009897746446) (lf 466993) (lf 466993)) (lf 17114587355) (lf 3539313))) (node (node (node (lf 96217938927759) (lf 9371864807339775852568) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288670225) (lf 801729254693158938) (lf 3288670225) (lf 3288670225)) (node (lf 990906280989769868) (lf 134150754304026) (lf 990906280989769868) (lf 990906280989769868)) (lf 139653681889454)) (node (node (lf 14429708439) (lf 7822257243650597011486) (lf 14429708439) (lf 14429708439)) (node (lf 65424633258007) (lf 13154656324) (lf 65424633258007) (lf 65424633258007)) (node (lf 117112149942421) (lf 9002920928561263624234) (lf 117112149942421) (lf 117112149942421)) (lf 140204578660539)) (node (node (lf 34636696870927) (lf 8043699252721969889338) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150620029098) (lf 111059801817096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 121510733373595) (lf 3506473)) (node (node (lf 101716168319113) (lf 1098966829160628236) (lf 101716168319113) (lf 101716168319113)) (node (lf 2105505) (lf 82473304375316) (lf 2105505) (lf 2105505)) (lf 1827037) (lf 3383707)))) (node (node (node (node (lf 21991843299337) (lf 6346391609265000529936) (lf 21991843299337) (lf 21991843299337)) (node (lf 33538124898341) (lf 945833995731091470) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564270277) (lf 134150351650836) (lf 14564270277) (lf 14564270277)) (lf 1876165)) (node (node (lf 97316511015053) (lf 7527046286976412385308) (lf 97316511015053) (lf 97316511015053)) (node (lf 133603213631667) (lf 17248321572) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436416017) (lf 11006820388) (lf 5436416017) (lf 5436416017)) (lf 68177774944308)) (node (node (lf 7969822190145161576584) (lf 9371864816135868874792) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8120639513) (lf 16375881844) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 137450899849266) (lf 65427317907479) (lf 65427317907479)) (lf 1153060609606779068)) (node (node (lf 270367) (lf 9372026971011221946454) (lf 270367) (lf 270367)) (node (lf 16980091061) (lf 9002776796880513089548) (lf 16980091061) (lf 16980091061)) (lf 6241820749) (lf 3539273))) (node (node (node (lf 42333143965709) (lf 7600977371862391160848) (lf 42333143965709) (lf 42333143965709)) (node (lf 792728653582860428) (lf 1157522970701611028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128656686547147) (lf 97866601611286) (lf 128656686547147) (lf 128656686547147)) (lf 136355549610152)) (node (node (lf 46181367611413) (lf 9297996768450533867548) (lf 46181367611413) (lf 46181367611413)) (node (lf 101716973740197) (lf 141298385207334) (lf 101716973740197) (lf 101716973740197)) (node (lf 6040502355) (lf 115459861659686) (lf 6040502355) (lf 6040502355)) (lf 9150688575524852891828)) (node (node (lf 119857371906203) (lf 9372026947921477763116) (lf 119857371906203) (lf 119857371906203)) (node (lf 34638576115739) (lf 1098993768604794962) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973385241) (lf 945863681806843972) (lf 5973385241) (lf 5973385241)) (lf 2105597)) (node (node (lf 98967590600869) (lf 801729253485199368) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819325087) (lf 1125976880844734476) (lf 12819325087) (lf 12819325087)) (lf 6376087639) (lf 3490145))) (node (node (node (lf 1171471) (lf 7822176175558769311768) (lf 1171471) (lf 1171471)) (node (lf 105015105904783) (lf 17248206870) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 7748380193164053757978) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114734827)) (node (node (lf 47832447049751) (lf 8043555122140730982430) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 882803394304573490) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 882798992701292586) (lf 48933972254741) (lf 48933972254741)) (lf 1153058410180837560)) (node (node (lf 103914386186381) (lf 8043618185729653817398) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393259) (lf 82472499068936) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398278171) (lf 16778215542) (lf 51133398278171) (lf 51133398278171)) (lf 3473689)) (node (node (lf 22542605918217) (lf 1157515273583230988) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564849) (lf 107761669537806) (lf 1564849) (lf 1564849)) (lf 14967038111) (lf 3449251))) (node (node (node (lf 13892968591) (lf 6346391615862070296604) (lf 13892968591) (lf 13892968591)) (node (lf 11879702697) (lf 909815645750247450) (lf 11879702697) (lf 11879702697)) (node (lf 44535523139599) (lf 84670315069466) (lf 44535523139599) (lf 44535523139599)) (lf 1657395039200477232)) (node (node (lf 1253401) (lf 9297996769550045495326) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 107762944933956) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771093) (lf 9002956957358282653738) (lf 134704738771093) (lf 134704738771093)) (lf 9372081034554964132026)) (node (node (lf 52228882882575) (lf 8855419042361449857082) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227823600260169882) (lf 9127772168) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 138003676356811) (lf 3457325)) (node (node (lf 6789194545579406164104) (lf 1125988426924900364) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 46184589230149) (lf 7231871355800711905300) (lf 46184589230149) (lf 46184589230149)) (lf 1826977) (lf 3539327))))) (node (node (node (node (node (lf 1237129) (lf 7526956208386795044880) (lf 1237129) (lf 1237129)) (node (lf 3892690987) (lf 725164211931660302) (lf 3892690987) (lf 3892690987)) (node (lf 125908377247941) (lf 9002776801278559600660) (lf 125908377247941) (lf 125908377247941)) (lf 1777873)) (node (node (lf 26939175854093) (lf 7526983236581629083676) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879653521) (lf 141297579819034) (lf 11879653521) (lf 11879653521)) (node (lf 114912858300559) (lf 7748380198661611896868) (lf 114912858300559) (lf 114912858300559)) (lf 16443662547)) (node (node (lf 84628054252200188107194376) (lf 9371864810638310735902) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 855785096552530086) (lf 13556596769) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9003002018649834406084) (lf 1125993373519233066) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727732084797)) (node (node (lf 87421577519247) (lf 9371864833728054919240) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094074909) (lf 78074720927756) (lf 4094074909) (lf 4094074909)) (lf 138003407855771) (lf 3359035))) (node (node (node (lf 13490069641) (lf 6420241635954756255760) (lf 13490069641) (lf 13490069641)) (node (lf 59927477723149) (lf 88520216461326) (lf 59927477723149) (lf 59927477723149)) (node (lf 972891882211803272) (lf 945837293527777300) (lf 972891882211803272) (lf 972891882211803272)) (lf 974887)) (node (node (lf 6493974569610265067656) (lf 7527055294175667142684) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1482805) (lf 1157559255659610148) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 7748398214159633039398) (lf 14027432137) (lf 14027432137)) (lf 139104664576181)) (node (node (lf 50031738724379) (lf 9371729710346070769708) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622761) (lf 1056886) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962176150) (lf 945853786202193970) (lf 999917878962176150) (lf 999917878962176150)) (lf 17114816735)) (node (node (lf 1319069) (lf 9372081032898448162936) (lf 1319069) (lf 1319069)) (node (lf 4228341815) (lf 801717707405148172) (lf 4228341815) (lf 4228341815)) (lf 8389369885) (lf 3539279))) (node (node (node (lf 41784394776589) (lf 5829873772398985314328) (lf 41784394776589) (lf 41784394776589)) (node (lf 26941189349391) (lf 88520619032596) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162635) (lf 10067214358) (lf 59928820162635) (lf 59928820162635)) (lf 16846250187)) (node (node (lf 117110136316053) (lf 8043708243428550230044) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 11408850977) (lf 134702322573477) (lf 134702322573477)) (node (lf 119861130461395) (lf 7748542329347709157414) (lf 119861130461395) (lf 119861130461395)) (lf 8121147479)) (node (node (lf 15944730714125) (lf 9371864819434403758126) (lf 15944730714125) (lf 15944730714125)) (node (lf 67623924949035) (lf 17247944812) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384969) (lf 13556957258) (lf 14564384969) (lf 14564384969)) (lf 3482023)) (node (node (lf 1368103) (lf 141296371941384) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 6567734522651896659982) (lf 12819226783) (lf 12819226783)) (lf 8523604055) (lf 3457383))) (node (node (node (lf 25290780835855) (lf 6715425574329711493144) (lf 25290780835855) (lf 25290780835855)) (node (lf 7010555477762724118670) (lf 141297311465494) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 7231925402294775332890) (lf 112713566560397) (lf 112713566560397)) (lf 16174932143)) (node (node (lf 10671562903) (lf 7896017198347805163550) (lf 10671562903) (lf 10671562903)) (node (lf 31339772796967) (lf 945853789087875122) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530437) (lf 115460130095146) (lf 119311307530437) (lf 119311307530437)) (lf 69827243499579)) (node (node (lf 8117414157133615939732) (lf 8855401025763917086774) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001528610987) (lf 93467615510536) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626072694811) (lf 1098993765719113810) (lf 67626072694811) (lf 67626072694811)) (lf 3440925)) (node (node (lf 101716168335525) (lf 882794047046451212) (lf 101716168335525) (lf 101716168335525)) (node (lf 1548449) (lf 134149948997646) (lf 1548449) (lf 1548449)) (lf 778333) (lf 3391869)))) (node (node (node (node (lf 1368215) (lf 5829873768000938803216) (lf 1368215) (lf 1368215)) (node (lf 1053944579064430763) (lf 1157522970298957838) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 125358554284229) (lf 9002812830075578630164) (lf 125358554284229) (lf 125358554284229)) (lf 1712289)) (node (node (lf 44531361882121) (lf 8855148809891132719132) (lf 44531361882121) (lf 44531361882121)) (node (lf 31889461510195) (lf 1125988427864424474) (lf 31889461510195) (lf 31889461510195)) (node (lf 999913480378728590) (lf 93469494558756) (lf 999913480378728590) (lf 999913480378728590)) (lf 16309182643)) (node (node (lf 101715094462601) (lf 9150566932148176764958) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655833) (lf 14094180434) (lf 3825655833) (lf 3825655833)) (node (lf 9003002017000365523092) (lf 882803391418892338) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329366077)) (node (node (lf 122606218076303) (lf 9371927886321861476428) (lf 122606218076303) (lf 122606218076303)) (node (lf 8389107741) (lf 6125057699778824273932) (lf 8389107741) (lf 8389107741)) (lf 9224371956933029675162) (lf 3440961))) (node (node (node (lf 92919001391241) (lf 8043555114444149587984) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390292621) (lf 1157509776561881108) (lf 97318390292621) (lf 97318390292621)) (node (lf 6040420427) (lf 6272631657866327261206) (lf 6040420427) (lf 6040420427)) (lf 16712081577)) (node (node (lf 7674638256168252833928) (lf 6863008536317934354460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64324987412517) (lf 11140382753) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 97867675353126) (lf 14027399313) (lf 14027399313)) (lf 139104664461525)) (node (node (lf 49481915793435) (lf 8043618180232095678508) (lf 49481915793435) (lf 49481915793435)) (node (lf 16711622809) (lf 16778272890) (lf 16711622809) (lf 16711622809)) (node (lf 122060220809366) (lf 1125997771565744178) (lf 122060220809366) (lf 122060220809366)) (lf 1153061709118423230)) (node (node (lf 29140078370853) (lf 1319041) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 115458116829196) (lf 4228309039) (lf 4228309039)) (lf 14832853149) (lf 3359063))) (node (node (node (lf 112711552868493) (lf 8043483061248158040088) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524510375) (lf 88520619114516) (lf 97318524510375) (lf 97318524510375)) (node (lf 59929625469003) (lf 82471291813910) (lf 59929625469003) (lf 59929625469003)) (lf 68727060930605)) (node (node (lf 116560313385109) (lf 9371927859933582409756) (lf 116560313385109) (lf 116560313385109)) (node (lf 134702591025301) (lf 909820594022334506) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 9224317884044176670758) (lf 1744981) (lf 1744981)) (lf 7986667575)) (node (node (lf 51129237069837) (lf 7896026217641687826484) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665770) (lf 76974940848136) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885013) (lf 14093828178) (lf 16711885013) (lf 16711885013)) (lf 3408145)) (node (node (lf 29689901285415) (lf 725160913262510092) (lf 29689901285415) (lf 29689901285415)) (node (lf 516145) (lf 6567806580245934718990) (lf 516145) (lf 516145)) (lf 8523603999) (lf 3457393))) (node (node (node (lf 10671497359) (lf 8043618169236979400728) (lf 10671497359) (lf 10671497359)) (node (lf 3288703017) (lf 747686059164614682) (lf 3288703017) (lf 3288703017)) (node (lf 990906280989769924) (lf 111061009776666) (lf 990906280989769924) (lf 990906280989769924)) (lf 139654084772014)) (node (node (lf 14429659287) (lf 7379535385880762466334) (lf 14429659287) (lf 14429659287)) (node (lf 34638307680279) (lf 1125997774183022642) (lf 34638307680279) (lf 34638307680279)) (node (lf 134705007206611) (lf 137450362978346) (lf 134705007206611) (lf 134705007206611)) (lf 69277487677498)) (node (node (lf 17044242358287) (lf 9372062982216054931510) (lf 17044242358287) (lf 17044242358287)) (node (lf 138001260109979) (lf 801715508381892616) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139091) (lf 1126034055449460852) (lf 138003542139091) (lf 138003542139091)) (lf 3408159)) (node (node (lf 12416524455) (lf 1157540562351046668) (lf 12416524455) (lf 12416524455)) (node (lf 2105529) (lf 9002956941965119864846) (lf 2105529) (lf 2105529)) (lf 761937) (lf 3506557)))) (node (node (node (node (lf 40133852274697) (lf 7822122127965194256400) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 909815644944941070) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039078920) (lf 111060607123476) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1990891)) (node (node (lf 82209907429036952849072140) (lf 6862945485923151052828) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 102816619602099) (lf 11006148641) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965261) (lf 115459727441956) (lf 7583965261) (lf 7583965261)) (lf 68727597867061)) (node (node (lf 6789122479188201341064) (lf 9371765736944066543656) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120639541) (lf 1319020) (lf 8120639541) (lf 8120639541)) (node (lf 65426915254295) (lf 11946262578) (lf 65426915254295) (lf 65426915254295)) (lf 114852675792886373586534460)) (node (node (lf 8191210140627843104910) (lf 9372026966613175435342) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980091067) (lf 91268860657676) (lf 16980091067) (lf 16980091067)) (lf 6241869909) (lf 3547567))) (node (node (node (lf 900812294652559497) (lf 9371765723749927010320) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 97318390243469) (lf 765700457271476244) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314784459) (lf 91269531746326) (lf 129207314784459) (lf 129207314784459)) (lf 136355549839528)) (node (node (lf 46732801155093) (lf 8043618171436002656284) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 945847192018108454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 49483795300435) (lf 9002893904764476096550) (lf 49483795300435) (lf 49483795300435)) (lf 9298276040563618513108)) (node (node (lf 120409073885339) (lf 9150548925446248644652) (lf 120409073885339) (lf 120409073885339)) (node (lf 67624059232299) (lf 1157559258209747018) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901719) (lf 134153572876356) (lf 8120901719) (lf 8120901719)) (lf 1056889)) (node (node (lf 99517413531813) (lf 725160912994074632) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 137448349712396) (lf 8523341855) (lf 8523341855)) (lf 16980353229) (lf 3408225))) (node (node (node (lf 112161729937549) (lf 7600770210677578252312) (lf 112161729937549) (lf 112161729937549)) (node (lf 11879702671) (lf 1157518572789252118) (lf 11879702671) (lf 11879702671)) (node (lf 51132458639373) (lf 6567788572444494970906) (lf 51132458639373) (lf 51132458639373)) (lf 68177238007852)) (node (node (lf 30238650343447) (lf 6862963501421172195358) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322458773) (lf 1098971778372239402) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158341) (lf 801734199408476202) (lf 64327135158341) (lf 64327135158341)) (lf 13872528070710259286072)) (node (node (lf 86322065875085) (lf 9371864822732938641460) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399648923) (lf 81372987424776) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711884953) (lf 16778215532) (lf 16711884953) (lf 16711884953)) (lf 3522833)) (node (node (lf 12282355879) (lf 725164211797442572) (lf 12282355879) (lf 12282355879)) (node (lf 96718788214909369626001440) (lf 97866064740366) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 14967070879) (lf 3375481))) (node (node (node (lf 113811198713999) (lf 7896134288639582126104) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703081) (lf 1157522971104264218) (lf 7583703081) (lf 7583703081)) (node (lf 990904631520952460) (lf 10335731738) (lf 990904631520952460) (lf 990904631520952460)) (lf 1974385)) (node (node (lf 118209782210711) (lf 8043618172535514284062) (lf 118209782210711) (lf 118209782210711)) (node (lf 65425170161687) (lf 13154394180) (lf 65425170161687) (lf 65425170161687)) (node (lf 134704470319253) (lf 909820591136653354) (lf 134704470319253) (lf 134704470319253)) (lf 138005018534075)) (node (node (lf 52228882915343) (lf 9371864826031473524794) (lf 52228882915343) (lf 52228882915343)) (node (lf 9224227824150620029082) (lf 115457848393736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 138003542139035) (lf 3522857)) (node (node (lf 12416524453) (lf 1157559254048997388) (lf 12416524453) (lf 12416524453)) (node (lf 9445588753034933305504) (lf 84672327663636) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1827033) (lf 3441023)))) (node (node (node (node (lf 39584029343753) (lf 6862900443329807499280) (lf 39584029343753) (lf 39584029343753)) (node (lf 24741897609229) (lf 88520216379406) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 9933078548) (lf 119310502109321) (lf 119310502109321)) (lf 1876133)) (node (node (lf 114908697059469) (lf 7822194192156302082076) (lf 114908697059469) (lf 114908697059469)) (node (lf 102266796671155) (lf 909817295487451172) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965201) (lf 137449960325156) (lf 7583965201) (lf 7583965201)) (lf 65978550091828)) (node (node (lf 7969822190145161560200) (lf 9372026945722454507560) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416639157) (lf 16375619700) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856315822102) (lf 9002920932959310135346) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 1153060609204125884)) (node (node (lf 270365) (lf 9372081014206750490710) (lf 270365) (lf 270365)) (node (lf 12684992669) (lf 765688910386118668) (lf 12684992669) (lf 12684992669)) (lf 8389369941) (lf 3391821))) (node (node (node (lf 42334217707533) (lf 9298077826646756917264) (lf 42334217707533) (lf 42334217707533)) (node (lf 846773498580123788) (lf 882794047583322132) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 128657491853515) (lf 107762206408726) (lf 128657491853515) (lf 128657491853515)) (lf 1117024664285675688)) (node (node (lf 46182978224149) (lf 9371783744745506291740) (lf 46182978224149) (lf 46182978224149)) (node (lf 101716973740181) (lf 1125991177113255974) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410953392339) (lf 11140956198) (lf 120410953392339) (lf 120410953392339)) (lf 9298262528114529304756)) (node (node (lf 981886983952629915) (lf 9372080991117006307372) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 67624193450035) (lf 1157559258746617938) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901705) (lf 1098986069137719364) (lf 8120901705) (lf 8120901705)) (lf 2105593)) (node (node (lf 1026919682631073957) (lf 10805641224) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17114325179) (lf 1098955282812141580) (lf 17114325179) (lf 17114325179)) (lf 6376087631) (lf 3514795))) (node (node (node (lf 25840603766799) (lf 6862963498122637312024) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226795) (lf 909809593067249686) (lf 12819226795) (lf 12819226795)) (node (lf 100344827939109294114897932) (lf 9224119719063502241818) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16175161551)) (node (node (lf 29688827412503) (lf 6862972508620426952734) (lf 29688827412503) (lf 29688827412503)) (node (lf 9002839869819446395028) (lf 11945787425) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51132995510293) (lf 9002893906963499352106) (lf 51132995510293) (lf 51132995510293)) (lf 2056315)) (node (node (lf 121506572230797) (lf 9297996782744185028662) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001394393243) (lf 84671522357256) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909905995) (lf 945866979670638666) (lf 52232909905995) (lf 52232909905995)) (lf 3490073)) (node (node (lf 26940786647049) (lf 747686058225090572) (lf 26940786647049) (lf 26940786647049)) (node (lf 1564833) (lf 882783600209592334) (lf 1564833) (lf 1564833)) (lf 17114587343) (lf 3473785))) (node (node (node (lf 113811198828687) (lf 6420178592157042720796) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702673) (lf 1157536165243994138) (lf 11879702673) (lf 11879702673)) (node (lf 52232104534031) (lf 1125984577426210842) (lf 52232104534031) (lf 52232104534031)) (lf 13577380161132188794928)) (node (node (lf 13745439023113) (lf 9371783745845017919518) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841255) (lf 141300398391364) (lf 105015642841255) (lf 105015642841255)) (node (lf 134705007206597) (lf 945849388155682858) (lf 134705007206597) (lf 134705007206597)) (lf 9298289549712696230074)) (node (node (lf 52231030431767) (lf 9150566947541339553850) (lf 52231030431767) (lf 52231030431767)) (node (lf 4094124085) (lf 137448081276936) (lf 4094124085) (lf 4094124085)) (lf 122610245001371) (lf 3506477)) (node (node (lf 1400875) (lf 1157562552583929868) (lf 1400875) (lf 1400875)) (node (lf 5100863557) (lf 91269397528596) (lf 5100863557) (lf 5100863557)) (lf 1810649) (lf 5756068777307456864272))))) (node (node (node (node (node (lf 1368201) (lf 7600743184681767469072) (lf 1368201) (lf 1368201)) (node (lf 102816082665643) (lf 738678859104550926) (lf 102816082665643) (lf 102816082665643)) (node (lf 1026937276964864197) (lf 7231925398996240449556) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 2105561)) (node (node (lf 44531361898509) (lf 7600770212876601507868) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686353) (lf 1098966830100152346) (lf 16174686353) (lf 16174686353)) (node (lf 14966972619) (lf 747687705345048612) (lf 14966972619) (lf 14966972619)) (lf 16443662515)) (node (node (lf 84122774184073) (lf 8043708244528061857822) (lf 84122774184073) (lf 84122774184073)) (node (lf 855785096552530070) (lf 13557309514) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8117540287063797563540) (lf 107764085456946) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727732019261)) (node (node (lf 105014032031895) (lf 9372026963314640552008) (lf 105014032031895) (lf 105014032031895)) (node (lf 8389107765) (lf 81373255860236) (lf 8389107765) (lf 8389107765)) (lf 138003407790235) (lf 3391803))) (node (node (node (lf 11342651529) (lf 6862963493724590800912) (lf 11342651529) (lf 11342651529)) (node (lf 90671650296583557193433100) (lf 1125988427059118094) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 1098959680858652692) (lf 1663051) (lf 1663051)) (lf 24025940006)) (node (node (lf 7674566190327676371080) (lf 7600842270470639566876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339638579237) (lf 1125990077601628196) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 765703203366191142) (lf 16174948557) (lf 16174948557)) (lf 139104933028053)) (node (node (lf 50031738740763) (lf 7896026213243641315372) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622745) (lf 2105462) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962176150) (lf 1098976173398786098) (lf 999917878962176150) (lf 999917878962176150)) (lf 17114816703)) (node (node (lf 1319065) (lf 88520082333708) (lf 1319065) (lf 1319065)) (node (lf 4228341807) (lf 9224173754562449391628) (lf 4228341807) (lf 4228341807)) (lf 14832853205) (lf 3391829))) (node (node (node (lf 41784394874893) (lf 6346382606463792283672) (lf 41784394874893) (lf 41784394874893)) (node (lf 25841409253391) (lf 141297177165844) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688581) (lf 134150485868566) (lf 51132458688581) (lf 51132458688581)) (lf 16846250155)) (node (node (lf 117110136348821) (lf 8855419025868775440412) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322573461) (lf 11409825834) (lf 134702322573461) (lf 134702322573461)) (node (lf 133055269994707) (lf 9224281855247157641254) (lf 133055269994707) (lf 133055269994707)) (lf 8121147447)) (node (node (lf 33537051025429) (lf 9298140893534214635566) (lf 33537051025429) (lf 33537051025429)) (node (lf 67623924949019) (lf 137449758998636) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885015) (lf 137452510462026) (lf 16711885015) (lf 16711885015)) (lf 3514795)) (node (node (lf 3154452519) (lf 1125988426656464904) (lf 3154452519) (lf 3154452519)) (node (lf 17114325167) (lf 84671925010446) (lf 17114325167) (lf 17114325167)) (lf 6376054815) (lf 3375473))) (node (node (node (lf 42882966880271) (lf 7822230218754297856024) (lf 42882966880271) (lf 42882966880271)) (node (lf 3288719401) (lf 1125988427595989014) (lf 3288719401) (lf 3288719401)) (node (lf 121509793849485) (lf 97866870046746) (lf 121509793849485) (lf 121509793849485)) (lf 17114685615)) (node (node (lf 100615985504407) (lf 8043591150937750011934) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772796951) (lf 141299190431794) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771155) (lf 11409391658) (lf 134704738771155) (lf 134704738771155)) (lf 69277555056730)) (node (node (lf 8117414157133615939724) (lf 9298122883533751631926) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138001528610971) (lf 7748398197666958622728) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072629275) (lf 9224471030620763357266) (lf 67626072629275) (lf 67626072629275)) (lf 3490077)) (node (node (lf 92919941079177) (lf 10805673996) (lf 92919941079177) (lf 92919941079177)) (node (lf 2105533) (lf 9530425358) (lf 2105533) (lf 2105533)) (lf 778329) (lf 3416479)))) (node (node (node (node (lf 91269532598408) (lf 6420169578360718196752) (lf 91269532598408) (lf 91269532598408)) (node (lf 128654538801323) (lf 882794047180668942) (lf 128654538801323) (lf 128654538801323)) (node (lf 125358554316997) (lf 107762072190996) (lf 125358554316997) (lf 125358554316997)) (lf 9445732885817342951584)) (node (node (lf 44533509398537) (lf 9150296715071022415900) (lf 44533509398537) (lf 44533509398537)) (node (lf 3624304691) (lf 1157562553523453978) (lf 3624304691) (lf 3624304691)) (node (lf 5436465229) (lf 97867541135396) (lf 5436465229) (lf 5436465229)) (lf 1126034063570387122)) (node (node (lf 101715094446217) (lf 9298140884738121613342) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639543) (lf 14093918290) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834291348) (lf 9224254840246463135794) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 68727329235005)) (node (node (lf 7010483411371519295630) (lf 9372026965513663807564) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685107381) (lf 90169349013516) (lf 12685107381) (lf 12685107381)) (lf 9224371956933029609626) (lf 3473729))) (node (node (node (lf 110511187435657) (lf 9371720687753653223440) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460059301) (lf 738678859507204116) (lf 103915460059301) (lf 103915460059301)) (node (lf 6040436811) (lf 90170020102166) (lf 6040436811) (lf 6040436811)) (lf 16174882985)) (node (node (lf 1220629) (lf 9371765730346996776988) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 11141390374) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948497) (lf 801732000385220646) (lf 16174948497) (lf 16174948497)) (lf 139104664461493)) (node (node (lf 49481915809819) (lf 9371864818334892130348) (lf 49481915809819) (lf 49481915809819)) (node (lf 1531963) (lf 945866983227408458) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 111063828348996) (lf 1777753) (lf 1777753)) (lf 2105473)) (node (node (lf 2953117733) (lf 17247862817) (lf 2953117733) (lf 2953117733)) (node (lf 4228309023) (lf 9396125708) (lf 4228309023) (lf 4228309023)) (lf 14832804045) (lf 3359067))) (node (node (node (lf 112711552966797) (lf 6420178589958019465240) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318524510351) (lf 1125988427461771284) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551710733) (lf 90170288537626) (lf 59928551710733) (lf 59928551710733)) (lf 62129722466349)) (node (node (lf 116560313417877) (lf 9372026939125384740892) (lf 116560313417877) (lf 116560313417877)) (node (lf 103915996881045) (lf 945849391041364010) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610195) (lf 7231925411090868355114) (lf 64327403610195) (lf 64327403610195)) (lf 66528440393817)) (node (node (lf 85837127663781805736280084) (lf 9371765743541136310324) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665754) (lf 9002641686692668473352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 137453047332946) (lf 14564368537) (lf 14564368537)) (lf 3440913)) (node (node (lf 100617059377319) (lf 1157506477490077708) (lf 100617059377319) (lf 100617059377319)) (node (lf 499769) (lf 93468018163726) (lf 499769) (lf 499769)) (lf 14967070935) (lf 3482023))) (node (node (node (lf 11745239183) (lf 7822320290746845429784) (lf 11745239183) (lf 11745239183)) (node (lf 3288702993) (lf 765700457674129434) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 115459056353306) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 131957100495022)) (node (node (lf 118209782161559) (lf 7527109338470707314718) (lf 118209782161559) (lf 118209782161559)) (node (lf 30239992635415) (lf 1157562555134066738) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785941) (lf 7748542331546732412970) (lf 121510330785941) (lf 121510330785941)) (lf 140204713140459)) (node (node (lf 34636696870935) (lf 9372080996614564446262) (lf 34636696870935) (lf 34636696870935)) (node (lf 138001260044443) (lf 107761266884616) (lf 138001260044443) (lf 138001260044443)) (lf 121510733439131) (lf 3424553)) (node (node (lf 97318121808009) (lf 88520082161676) (lf 97318121808009) (lf 97318121808009)) (node (lf 1450145) (lf 78073245302798) (lf 1450145) (lf 1450145)) (lf 1056857) (lf 3539325)))) (node (node (node (node (lf 40134926016521) (lf 8043483056850111528976) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131685) (lf 945833992576573454) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 115458653700116) (lf 14027399365) (lf 14027399365)) (lf 16242262244)) (node (node (lf 82209907429036952849072136) (lf 8043537106642709839900) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133602945179827) (lf 11007172644) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448785) (lf 11006738468) (lf 5436448785) (lf 5436448785)) (lf 68727329169461)) (node (node (lf 7969714099905612644488) (lf 8043618178033072422952) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3825541145) (lf 1056876) (lf 3825541145) (lf 3825541145)) (node (lf 52232641470487) (lf 134152364916786) (lf 52232641470487) (lf 52232641470487)) (lf 1153060609606975708)) (node (node (lf 8191210140627843072142) (lf 9372026969911710318676) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12685058221) (lf 747674511205515276) (lf 12685058221) (lf 12685058221)) (lf 8389369947) (lf 3424585))) (node (node (node (lf 1155085) (lf 8043618164838932889616) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 1157518572655034388) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314800843) (lf 93468555034646) (lf 129207314800843) (lf 129207314800843)) (lf 131956697792680)) (node (node (lf 46732801187861) (lf 8855274910680699322396) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 141298385125414) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5772050515) (lf 9224254833649393369126) (lf 5772050515) (lf 5772050515)) (lf 9298276040563618513076)) (node (node (lf 120409073901723) (lf 9298122878036193493036) (lf 120409073901723) (lf 120409073901723)) (node (lf 67624059232283) (lf 111061479899210) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385289) (lf 13154304068) (lf 5973385289) (lf 5973385289)) (lf 1056881)) (node (node (lf 125905692598437) (lf 1157506477221642248) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325111) (lf 909804097791148044) (lf 12819325111) (lf 12819325111)) (lf 14832738461) (lf 3440993))) (node (node (node (lf 112161730035853) (lf 7895918115857467949080) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015105904807) (lf 882794047717539862) (lf 105015105904807) (lf 105015105904807)) (node (lf 59928551661581) (lf 91269800181786) (lf 59928551661581) (lf 59928551661581)) (lf 61579966644268)) (node (node (lf 47830836387863) (lf 7527046288075924013086) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 1125993376136511530) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 107763548586026) (lf 46734814781461) (lf 46734814781461)) (lf 13872528070710125068344)) (node (node (lf 103914386186389) (lf 9298113875234985246772) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393267) (lf 7748299118475156291592) (lf 138001394393267) (lf 138001394393267)) (node (lf 9150562459341049888920) (lf 16375529588) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3408153)) (node (node (lf 100067236446375) (lf 1157509776025010188) (lf 100067236446375) (lf 100067236446375)) (node (lf 1564861) (lf 801718806916775950) (lf 1564861) (lf 1564861)) (lf 14967038159) (lf 3408249))) (node (node (node (lf 11745353871) (lf 9372026936926361485336) (lf 11745353871) (lf 11745353871)) (node (lf 7583703057) (lf 882794047985975322) (lf 7583703057) (lf 7583703057)) (node (lf 990906280989720716) (lf 137449289236506) (lf 990906280989720716) (lf 990906280989720716)) (lf 1657395039200706640)) (node (node (lf 14429905047) (lf 8855274911780210950174) (lf 14429905047) (lf 14429905047)) (node (lf 65424633159703) (lf 17248583748) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 9224281857446180896810) (lf 134704738771141) (lf 134704738771141)) (lf 9372081034555501134042)) (node (node (lf 52231030431771) (lf 8043708259921224646714) (lf 52231030431771) (lf 52231030431771)) (node (lf 9224227824150619963546) (lf 9127690248) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 122610245066955) (lf 3375405)) (node (node (lf 11342749833) (lf 88520082243596) (lf 11342749833) (lf 11342749833)) (node (lf 1613893) (lf 90169885884436) (lf 1613893) (lf 1613893)) (lf 1827025) (lf 3473791)))) (node (node (node (node (lf 39585103151113) (lf 7526983229984559317008) (lf 39585103151113) (lf 39585103151113)) (node (lf 59926403964965) (lf 141296774512654) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490495625) (lf 137448886583316) (lf 13490495625) (lf 13490495625)) (lf 16443547845)) (node (node (lf 97316510998665) (lf 8043555121041219354652) (lf 97316510998665) (lf 97316510998665)) (node (lf 133053122248883) (lf 945846092506480676) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448525) (lf 6567806593440074252326) (lf 14027448525) (lf 14027448525)) (lf 68177573347380)) (node (node (lf 1269787) (lf 7527055302971760164908) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 17248977012) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748119) (lf 909824989183164466) (lf 119311441748119) (lf 119311441748119)) (lf 2089087)) (node (node (lf 270361) (lf 9372026973210245202010) (lf 270361) (lf 270361)) (node (lf 16980091053) (lf 9224137725765430362124) (lf 16980091053) (lf 16980091053)) (lf 6241820701) (lf 3490125))) (node (node (node (lf 42334217805837) (lf 9371864802941729341456) (lf 42334217805837) (lf 42334217805837)) (node (lf 846771849111306380) (lf 10805739540) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128657491869899) (lf 882787998256103446) (lf 128657491869899) (lf 128657491869899)) (lf 2056427)) (node (node (lf 46182978256917) (lf 8043681221830785957916) (lf 46182978256917) (lf 46182978256917)) (node (lf 103915996995749) (lf 801734202965245994) (lf 103915996995749) (lf 103915996995749)) (node (lf 133605092925651) (lf 134151559610406) (lf 133605092925651) (lf 133605092925651)) (lf 9298276040562678857908)) (node (node (lf 119859250954395) (lf 8043618181331607306286) (lf 119859250954395) (lf 119859250954395)) (node (lf 67624193450027) (lf 115459526410322) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973286937) (lf 115462277578826) (lf 5973286937) (lf 5973286937)) (lf 2105585)) (node (node (lf 125355869667493) (lf 141296371859464) (lf 125355869667493) (lf 125355869667493)) (node (lf 12819292335) (lf 1125976880844816396) (lf 12819292335) (lf 12819292335)) (lf 8523604059) (lf 3539297))) (node (node (node (lf 43432789811215) (lf 7527046284777389129752) (lf 43432789811215) (lf 43432789811215)) (node (lf 11745452175) (lf 1157536164975558678) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082885) (lf 7231889373497756303386) (lf 114912724082885) (lf 114912724082885)) (lf 16175161519)) (node (node (lf 47281013456919) (lf 8043564129339985739806) (lf 47281013456919) (lf 47281013456919)) (node (lf 9002857884217955877012) (lf 11946696754) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 882798993372381226) (lf 64327135043605) (lf 64327135043605)) (lf 69827377979483)) (node (node (lf 103914386137229) (lf 9371846809433940754486) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911276715) (lf 90169080578056) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905947) (lf 945866980341727306) (lf 52232909905947) (lf 52232909905947)) (lf 3522841)) (node (node (lf 10920724719606218145800) (lf 1157516373094875148) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 2105535) (lf 111060204470286) (lf 2105535) (lf 2105535)) (lf 14966972575) (lf 3506553))) (node (node (node (lf 927837191354318991) (lf 6641539521041959993372) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879686313) (lf 945844442769276954) (lf 11879686313) (lf 11879686313)) (node (lf 12322848423588720623630) (lf 6567788577942053109796) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 1974481)) (node (node (lf 31337759301653) (lf 8043681222930297585694) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015642841239) (lf 1098986072023400516) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510330671253) (lf 1098971775352274986) (lf 121510330671253) (lf 121510330671253)) (lf 9372076526007534436538)) (node (node (lf 86441664234464075638292494) (lf 9298140900131284402234) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4094124077) (lf 909801899438981128) (lf 4094124077) (lf 4094124077)) (lf 138003676356763) (lf 3457327)) (node (node (lf 32438747504683) (lf 725160913396727822) (lf 32438747504683) (lf 32438747504683)) (node (lf 5637734469) (lf 7231889370199221420052) (lf 5637734469) (lf 5637734469)) (lf 1810641) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 1237135) (lf 7822104113566684741648) (lf 1237135) (lf 1237135)) (node (lf 129205167038635) (lf 747686058359308302) (lf 129205167038635) (lf 129205167038635)) (node (lf 116561924391109) (lf 97866467393556) (lf 116561924391109) (lf 116561924391109)) (lf 1777825)) (node (node (lf 26939175854089) (lf 7822131141761518780444) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 1157559254988521498) (lf 1466419) (lf 1466419)) (node (lf 122609439694991) (lf 747687706016137252) (lf 122609439694991) (lf 122609439694991)) (lf 16846315731)) (node (node (lf 101715094462613) (lf 8043735266125826129950) (lf 101715094462613) (lf 101715094462613)) (node (lf 855785096552431766) (lf 13557047370) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9003002018649834406036) (lf 7748515314347014651954) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727731888189)) (node (node (lf 122606218076311) (lf 9371900864724097204300) (lf 122606218076311) (lf 122606218076311)) (node (lf 4094009373) (lf 82472767504396) (lf 4094009373) (lf 4094009373)) (lf 9224371956933029675210) (lf 3375425))) (node (node (node (lf 13490135177) (lf 7600833256674315042832) (lf 13490135177) (lf 13490135177)) (node (lf 90673421238059478307602444) (lf 1157507577538592788) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 50033081294923) (lf 84672461881366) (lf 50033081294923) (lf 50033081294923)) (lf 15369576617)) (node (node (lf 7674638256168252850316) (lf 8043564128240474112028) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538661834789) (lf 765703206922960934) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432081) (lf 9224137740059081523238) (lf 14027432081) (lf 14027432081)) (lf 139104933028021)) (node (node (lf 31887850700827) (lf 9371765739143089799212) (lf 31887850700827) (lf 31887850700827)) (node (lf 16711622837) (lf 16778215457) (lf 16711622837) (lf 16711622837)) (node (lf 118761685926038) (lf 97864454602802) (lf 118761685926038) (lf 118761685926038)) (lf 140204578693311)) (node (node (lf 1319057) (lf 88520216551438) (lf 1319057) (lf 1319057)) (node (lf 4228341791) (lf 107761535320076) (lf 4228341791) (lf 4228341791)) (lf 14832853197) (lf 3424597))) (node (node (node (lf 95118293082253) (lf 6862891440528599253016) (lf 95118293082253) (lf 95118293082253)) (node (lf 34637770743823) (lf 1098966829697499156) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928551710789) (lf 10067296278) (lf 59928551710789) (lf 59928551710789)) (lf 15772246187)) (node (node (lf 98966516727957) (lf 9150566931048665137180) (lf 98966516727957) (lf 98966516727957)) (node (lf 101716973625493) (lf 11409563690) (lf 101716973625493) (lf 101716973625493)) (node (lf 133055538430163) (lf 945847188461338662) (lf 133055538430163) (lf 133055538430163)) (lf 66528440148023)) (node (node (lf 51129237069845) (lf 9298239972726016966702) (lf 51129237069845) (lf 51129237069845)) (node (lf 67623924883483) (lf 141304022384748) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384921) (lf 14093746258) (lf 14564384921) (lf 14564384921)) (lf 3547567)) (node (node (lf 3691323431) (lf 725157614727577612) (lf 3691323431) (lf 3691323431)) (node (lf 17114325151) (lf 90169483231246) (lf 17114325151) (lf 17114325151)) (lf 8523604047) (lf 3408241))) (node (node (node (lf 42884040622095) (lf 7896017195049270280216) (lf 42884040622095) (lf 42884040622095)) (node (lf 3288719377) (lf 1157562553255018518) (lf 3288719377) (lf 3288719377)) (node (lf 114912724033677) (lf 107762474844186) (lf 114912724033677) (lf 114912724033677)) (lf 17114456239)) (node (node (lf 118208171548823) (lf 8043600158137004769310) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508503) (lf 1157559256599134258) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530389) (lf 134151828045866) (lf 119311307530389) (lf 119311307530389)) (lf 69277555056698)) (node (node (lf 8117414157133615890572) (lf 9298140897932261146678) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 102816351084699) (lf 9002776794681489833992) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 1126015363751788626) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522845)) (node (node (lf 11342766245) (lf 909815644810723340) (lf 11342766245) (lf 11342766245)) (node (lf 1515697) (lf 137448483930126) (lf 1515697) (lf 1515697)) (lf 778321) (lf 3441021)))) (node (node (node (node (lf 1122313) (lf 6862891436130552741904) (lf 1122313) (lf 1122313)) (node (lf 128655344107691) (lf 10805690382) (lf 128655344107691) (lf 128655344107691)) (node (lf 1646665) (lf 882786898073387028) (lf 1646665) (lf 1646665)) (lf 1925349)) (node (node (lf 82208726765350394861289480) (lf 9297870667660967264284) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3892740147) (lf 765702107411333156) (lf 3892740147) (lf 3892740147)) (node (lf 7583965263) (lf 107763145932836) (lf 7583965263) (lf 7583965263)) (lf 2007157)) (node (node (lf 119307280490633) (lf 9371927861033094037534) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825639465) (lf 17248698450) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 111062620389426) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700)) (node (node (lf 8191075032088930599054) (lf 9372062994310682837068) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12685107373) (lf 7453223273088327909388) (lf 12685107373) (lf 12685107373)) (lf 9224362949183415074970) (lf 3506497))) (node (node (node (lf 110512261177481) (lf 7527055287578597376016) (lf 110512261177481) (lf 110512261177481)) (node (lf 95119232770189) (lf 747686058761961492) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416455883) (lf 7453223278585886048278) (lf 120410416455883) (lf 120410416455883)) (lf 16711753897)) (node (node (lf 29139004497941) (lf 7600896313666168111132) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299813) (lf 11141128230) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728595) (lf 107763280150566) (lf 1728595) (lf 1728595)) (lf 139104664330421)) (node (node (lf 102815008792731) (lf 7896161321232462676012) (lf 102815008792731) (lf 102815008792731)) (node (lf 67624059232307) (lf 111061479817290) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401685) (lf 115461874925636) (lf 5973401685) (lf 5973401685)) (lf 1056895)) (node (node (lf 3489988645) (lf 137449759055994) (lf 3489988645) (lf 3489988645)) (node (lf 4228243487) (lf 134149814779916) (lf 4228243487) (lf 4228243487)) (lf 16980353237) (lf 3391835))) (node (node (node (lf 94568470151309) (lf 6641539518842936737816) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879702699) (lf 1157509776696098838) (lf 11879702699) (lf 11879702699)) (node (lf 59928820162629) (lf 738675009203240986) (lf 59928820162629) (lf 59928820162629)) (lf 68726792233005)) (node (node (lf 954862087519273109) (lf 6862945487022662680606) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 134702859460773) (lf 93469293772842) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972369429) (lf 97867943788586) (lf 48933972369429) (lf 48933972369429)) (lf 66528440393785)) (node (node (lf 85837127663781805736280076) (lf 7822257255745224917044) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550600218) (lf 78074452492296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885001) (lf 16375513196) (lf 16711885001) (lf 16711885001)) (lf 3457297)) (node (node (lf 11745435815) (lf 725162012774154252) (lf 11745435815) (lf 11745435815)) (node (lf 499761) (lf 7453250295785603809294) (lf 499761) (lf 499761)) (lf 14967070927) (lf 3506545))) (node (node (node (lf 13892722831) (lf 8043699234030272217112) (lf 13892722831) (lf 13892722831)) (node (lf 7583703085) (lf 1157518573057687578) (lf 7583703085) (lf 7583703085)) (node (lf 936861435992506508) (lf 10335649818) (lf 936861435992506508) (lf 936861435992506508)) (lf 139654084542638)) (node (node (lf 12282224791) (lf 7600896314765679738910) (lf 12282224791) (lf 12282224791)) (node (lf 65424633258023) (lf 13153894433) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 909820590465564714) (lf 134704470319301) (lf 134704470319301)) (lf 139105067032763)) (node (node (lf 52228882915351) (lf 8043681238323460374586) (lf 52228882915351) (lf 52228882915351)) (node (lf 7010609527555859234970) (lf 882780301674709000) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 138003542139083) (lf 3457321)) (node (node (lf 11879653541) (lf 141296640294924) (lf 11879653541) (lf 11879653541)) (node (lf 2105521) (lf 1098956382323769358) (lf 2105521) (lf 2105521)) (lf 106390194915959185433296928) (lf 3359103)))) (node (node (node (node (lf 40134926082057) (lf 9371648630159615164432) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131661) (lf 945844441963970574) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 9932996628) (lf 114912455598217) (lf 114912455598217)) (lf 2007269)) (node (node (lf 82209907429036952849055752) (lf 6862963500321660567580) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 133603213615283) (lf 11006910500) (lf 133603213615283) (lf 133603213615283)) (node (lf 7583965257) (lf 134151425392676) (lf 7583965257) (lf 7583965257)) (lf 68177774944340)) (node (node (lf 7969822190145161576596) (lf 7822320299542938452008) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8120639529) (lf 2105452) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 11946344498) (lf 65426781003799) (lf 65426781003799)) (lf 1153060609606975676)) (node (node (lf 1318945) (lf 9150666042126304673878) (lf 1318945) (lf 1318945)) (node (lf 12685058205) (lf 93467883945996) (lf 12685058205) (lf 12685058205)) (lf 6241869853) (lf 3457353))) (node (node (node (lf 24740957921293) (lf 7822320286348798918672) (lf 24740957921293) (lf 24740957921293)) (node (lf 846773498580123812) (lf 801729254290505748) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119860593524939) (lf 765694407944257558) (lf 119860593524939) (lf 119860593524939)) (lf 136354744303784)) (node (node (lf 28589181566997) (lf 9150422815860589019164) (lf 28589181566997) (lf 28589181566997)) (node (lf 93091568025198314593222676) (lf 1157559255793827878) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6040485971) (lf 111061815083046) (lf 6040485971) (lf 6040485971)) (lf 9298276040563618382004)) (node (node (lf 102265185861787) (lf 9371909854331165917228) (lf 102265185861787) (lf 102265185861787)) (node (lf 34638576115755) (lf 1126010968322555978) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 137452107808836) (lf 8120901717) (lf 8120901717)) (lf 2105599)) (node (node (lf 125906229502117) (lf 738678858701897736) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 945832895481266188) (lf 12819325103) (lf 12819325103)) (lf 16980353181) (lf 3473761))) (node (node (node (lf 918828892453732493) (lf 8043492068447412797464) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11745452199) (lf 10805755926) (lf 11745452199) (lf 11745452199)) (node (lf 100344237589254090412032012) (lf 7453232287984164061210) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68177036410924)) (node (node (lf 47832447000599) (lf 7895981169550786134046) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 1157562554597195818) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158293) (lf 7453367404769078444074) (lf 64327135158293) (lf 64327135158293)) (lf 16712114393)) (node (node (lf 121506572230805) (lf 9372026952319524274228) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399583387) (lf 7231799291609604079624) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 137455329034356) (lf 1794139) (lf 1794139)) (lf 3424537)) (node (node (lf 1384489) (lf 738678858970333196) (lf 1384489) (lf 1384489)) (node (lf 1564857) (lf 9224173755661961019406) (lf 1564857) (lf 1564857)) (lf 17114587351) (lf 3424633))) (node (node (node (lf 13892837519) (lf 6198817663272125448220) (lf 13892837519) (lf 13892837519)) (node (lf 11879702701) (lf 10805788698) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 945840592062660634) (lf 1695823) (lf 1695823)) (lf 13577380161132188794928)) (node (node (lf 963870386419859607) (lf 9150422816960100646942) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 101717107957927) (lf 909834887673495620) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307415701) (lf 945849387484594218) (lf 119311307415701) (lf 119311307415701)) (lf 9372081034555501002938)) (node (node (lf 34636696838159) (lf 8043735281518988918842) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224218816401005428890) (lf 134149546344456) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 122610245066907) (lf 3391789)) (node (node (lf 12416524425) (lf 141296640376844) (lf 12416524425) (lf 12416524425)) (node (lf 46734412161093) (lf 7748371182666264117268) (lf 46734412161093) (lf 46734412161093)) (lf 2105567) (lf 3506559)))) (node (node (node (node (lf 10268844169) (lf 8043492064049366286352) (lf 10268844169) (lf 10268844169)) (node (lf 59926403964941) (lf 1098966829294845966) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399305) (lf 9002920916466635718676) (lf 14027399305) (lf 14027399305)) (lf 16443547813)) (node (node (lf 114908697043081) (lf 9371720694350722990108) (lf 114908697043081) (lf 114908697043081)) (node (lf 133053390684339) (lf 90170758889508) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027448521) (lf 7231889380094826070054) (lf 14027448521) (lf 14027448521)) (lf 136905641320629)) (node (node (lf 32437673631771) (lf 8855220876281263800364) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639129) (lf 966689) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 945853785531105330) (lf 122609976631447) (lf 122609976631447)) (lf 14093889002893577273406)) (node (node (lf 270353) (lf 9372063014101892137072) (lf 270353) (lf 270353)) (node (lf 16980091037) (lf 97865930522636) (lf 16980091037) (lf 16980091037)) (lf 8389369933) (lf 3359055))) (node (node (node (lf 24191134990349) (lf 9372026932528314974224) (lf 24191134990349) (lf 24191134990349)) (node (lf 846773498580074636) (lf 909815645347594260) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679437) (lf 111060741341206) (lf 1679437) (lf 1679437)) (lf 1925323)) (node (node (lf 99516339658901) (lf 8043699236229295472668) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996995733) (lf 1157522972178006058) (lf 103915996995733) (lf 103915996995733)) (node (lf 133605361361107) (lf 11141038118) (lf 133605361361107) (lf 133605361361107)) (lf 8523817079)) (node (node (lf 119859250970779) (lf 9297996778346138517550) (lf 119859250970779) (lf 119859250970779)) (node (lf 67624193450011) (lf 1126015366369067090) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901657) (lf 13556875338) (lf 8120901657) (lf 8120901657)) (lf 3416479)) (node (node (lf 125356406538405) (lf 1098966828892192776) (lf 125356406538405) (lf 125356406538405)) (node (lf 12819292319) (lf 81373390077966) (lf 12819292319) (lf 12819292319)) (lf 6376087583) (lf 3359079))) (node (node (node (lf 43433863553039) (lf 7895981166252251250712) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819226791) (lf 141297311383574) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 93468823470106) (lf 114912724082829) (lf 114912724082829)) (lf 17114734799)) (node (node (lf 47282624069655) (lf 6715425577628246376478) (lf 47282624069655) (lf 47282624069655)) (node (lf 9002857885867424645268) (lf 11946434610) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 9224254835848416624682) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69827377979451)) (node (node (lf 121506572181645) (lf 9371864823832450269238) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015911276699) (lf 6567788562548890320904) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626072694859) (lf 1126010965705277514) (lf 67626072694859) (lf 67626072694859)) (lf 3375389)) (node (node (lf 10920724719606218129416) (lf 765700456734605324) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1548473) (lf 115458251046926) (lf 1548473) (lf 1548473)) (lf 17114587295) (lf 3539321))) (node (node (node (lf 1187857) (lf 6862900449926877265948) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1157540563290570778) (lf 11879686289) (lf 11879686289)) (node (lf 1504253957957607438) (lf 7231871364596804927524) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 1974449)) (node (node (lf 84628054252200188107210772) (lf 7600977379558972555294) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 100617327796375) (lf 1157559257807093828) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206549) (lf 93466408091690) (lf 134705007206549) (lf 134705007206549)) (lf 2072701)) (node (node (lf 86441664369572614550798350) (lf 9371927876426256826426) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094124061) (lf 945830695786921992) (lf 4094124061) (lf 4094124061)) (lf 138003407855819) (lf 3391797)) (node (node (lf 3087368235) (lf 1157506477624295438) (lf 3087368235) (lf 3087368235)) (node (lf 5637767237) (lf 93468420816916) (lf 5637767237) (lf 5637767237)) (lf 2105565) (lf 6346364587667236257808))))))
set_option maxRecDepth 524288 in
private def p33857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd472b8b410c96249c025804d106622b4729831706320c4c4898869129a009472d4e578e7a1cec728c6170c61392e32483f715f5124e39b873b12d61cf44b4873912da392c4af8649092625843488b410c2e397a249c7370e7a25a4725895f09261ce44b686490b3e1cec4b5872d0bfe0fc41f28e5707ea394441982750cf61f1c39f879b08b600d401c88ad02ce0314280894d0d262d02728c7370e7a39440078e618c120fc41f780a91cb301b4037866e9caf39440078e549c97394400786051c161cdc39e89690e7625ac7258913062e3944007873912da1cb4304860507e20fac4b086910a6e166c36a87d50e7e1e9472b864b124e3914419801110d2046c05684e107ea108a72bc7390e6e25b439d896b12c21a445a086171cc1392e7258e571682189c72c8e618e761ce472fc6bd0d660a8c342828d15c93966725843f081e132c20083f915f5395e728800f0e6e1cec4b5873912da18143488e0b12c1392e728800f0c121814725842291d31ce439b896d0716168c39e8969093609d40cf873b12d61cb41f888e89ca71ce439b896d0716168c39e8969093609d40cf873b12d61cb41f886910a6e23a636a87d50fae1cfc3a087610e9a1ed40a780930bde04740b980591c4223a2725c7370e7a25a439c896d0c96249c72c8e51001e1cec4b5872d0c0a17fc1f883eb07ca0fd420089610d2214dc2cd86d50faa1cfc3d284e1015a046c43480b11c9505ee06887390e6e25b439685f707e20f742d1838b0bde053c1e9817b023a06444744e518e6e1cec4b5873d12d21ce44b686090c0a17fc1f883eb162e192c324892712be396472b8e5308ea00d4025804d106622b40cf82750b460e2c727874b0e7e1d840a78151015a394429f88691caa397600181169cb31cdc39e89690e7225b432589270e7625ac30283eb062e0c641898e59122621a44a68e5b9c4a002c6dc4e578e6e1cec4b589610a6e1ce44b686910e7a25a458b864912be192c493872d07de0f9436a87d70e821d3472b8e45138220cc30b82750d7a393c11f81b30c65395e39b873b12d6258429b873912da1a4439686d50fae1d043a6873d12d22c5c324895f0c96249c30485ff1cae393c20e84749c9f00d40258833033e393a72cc3170632244c01888689caf09cc13a8913005e20ca72ac6090c0a108a729c7370e7a25a439c896d0802257c324841d1379394608e87370e7625ac39e89690e7225b439686090c0a17fc1f883e5015a14340b1868f115a1b5472481430fae192c3248741124e257c3a68475009620cc13a8e4f8936025a726c3850e25392e456804d02cd39261c585a30daa1c4c3ea8e478fca1f8a722c60907e20fbc02580aa9c871a4429b859b0daa137c3dc87d49c831cec39e86329c7f1a0c30a475d8e8e1d7271ec0071b7138ee2d1815095a32b444f7821b154138e634582a09c6f18141f883eb022e000c08d4e358d120dac1504e338c220a824a3c61f0d0a251a718c36b026d007607d801c9c5f0fbc1ee800b000e098a716c2b1036138ae2af84b69c5319043344e278e7a1cdc30786689c4b09f40d981f89c17128c7054e239bda05426fcc5f70e6e37e2710c3dd0bee064a70fc61b0379387630c840c9c3717bc39087ef0f6138663bf82b69c2f068c1c883b507e538566fe85889c2718840df4e118c3606fa707c6890539213602f805d1099383613b823a9c1710042114e098a92141a6ffc49f0b9e38146ff860d085e15242064e07839e07e2702c5a50b4e1032430c42f0915214e429805b10c1380e3c483d29c0308d40e04dff893e122a6fec4c3098a1a1c2c64de79bce0f4a6fdc1b300a537e6245863f0cd530463118c109bef0a4c1824df586860a426f9c7470f7937c60e683009bdf1d043eb4ded8bde1d843f287b29bd7185c2064de9834616d402681648f731f943d2479d8e8a1ee42f7477b8b3e193c113845b0ef61eec3ce4de78f0e1fbe3f887ee9bcb0d146664de38c32102a6f0c50105ad377e3228ddd86c608426edc621038127664ec89d707e537661c7829e9baf06946dc860507e537560a882b70ec61f643c04dd38d0236da6e8c1b31b9f0e5416b4dcd872a09f41f94dcb8c4211aa089c1a5022528c631e825f0e4a19c2517ca2f14620fca554caa715520fca6e4c24103a9371e1da836e9b8b0b1c0f181be9b83031c6e080cc9b870ca46e0c54d1b7136fe16080c6946b28cc51a83f29b7b1a2430a4dbb834a154408c4db9834a04620c6c1a1077206326dbc6450c2936d632386149b470e2c6d14db38c8218526d8c647087936be321843c9b4f1a246d34dad8fe21e0a6d5c63f087936a632083690421369e31e86149b4b10fc21547218e5e1c826d1c7310b460f4c0a887891b431f943b04d9f8e6a19e41e987cb0f9a1e326cec4f1098d366e3f287c69b3308bc0274d978c3e18526cac2d301991eae3f887aa9b271f143f8879e9b230b4c0e04d8f848a080a6c6c16b0259362e2b0842c9b13188c5924d878d0e18526c2c4630819360e0a1812a9b03050c05e4d7f81662922531c2ed14c535f617782909af70aac1474d7989e203326bbc73b0e7213cc35949478e761ce416186b4923f1cf439c8947123d35d6223842a928f1cf439c864d0c9e251a48fc9210c92247a6b9c221089a35c60a180449adf1cf439b82570cd535b624b82730cf1) (ReplayFast.packedGroup 6 0x178e0fc8ab503b2246224bcae507d60f740028003156a0c0452f82b385da05ea113c3ef0c120fc4055817d8002029a098c7470ea500be0178e1f026200bc39d873d10d104c6708802f8d8a00d40d487370e761ce44c8873d131a1cb40178983092e04c449681b50c6104c6137864b0712089c33d8d9b0eed00be362803503521cdc39c89910e7a26340be800f005e20f40cf82750936025c3a5873f0eee04c44a981b3125a192c1c4822682631cdc0be803110e200bc41e873b131e1ce44c88693026105f636287370e76263c39c89910e7a2634304860507e20fbc1f5817d0d261a444a98987036624b432589bd00aa031408d8a4510e203ec0298a5f000e02a20bec6c5006a06a439d8737131e1ce44c8860507e20fac159883d02fa230402a85a3071606cc4a983130bc602b405789128bc7066c6ea417d8c120fbc1f880a900b21b1401a81a90e6e1ce44c8873d131a1cb430285ff07d60f94023892d04de192c1c489ad168226f4113861f0eea1de40e087490e860b4c3b487e9023629140b1871310e203ec08e85e314be05f40c1890285671b1403f8dfb0e7a1cdc4c6849b04ea067c362803503521cec4c7873913221cb430283f107d6254c1c28313026221c408d80ad056e1dfc3c0873f0e821d2c3c4876301260f4c1598e3b11810ace02c873b0e721cdc1f881530182388433a890302e22a1a098c73b0e6e263c189873913220e1439e898d04ea067c03f86c503521cb42ff83f107ca14fc49380ad015e23040b18053045e257c39f877f0fc60acc09883d30f161d043eb86d482630a1c39b873913221cb44b08903025e04c44b9898b0676165438749618e6e0fac1ee83af075a250c0bd81cf1c5e0c024afc73b0e6e263c189895d8e5a25363ea86d4924f1cec39b898f0a7e0c4c39c8991070a1cf44c6849b04ea067c362803503521cb42fb83f107ba0adc3bf873f0e961d543c4809301fe0f4c02c80d102ee065448148e98c8235ba362c73b0e6e263c39c89910e7a26342ff83f107ca1b144a98927129a06cc474892d1182192c0b38b41018a1a444c3494d8c363902493c7370d8a254c30d873b0e7a17fc1f883e505a6059c46088e90c65244e08d887091d31cdc36289530e72264439e898d0c120fc41f781b303ea24b405586bd107922b630d873d0e76079c31946c58c361cec39b898f0e72264439e83eb07ba1a4c3628b41128e2b943198b4303ce23a455a46c58e761cdc4c783130e7226441c2861b0e7a263430483f107de0fac1ee88ad128e18cc0fa81e701560c0c41e817b033e09d424d86c515d22ae41748d9e915b0f941f787370e7a263439c89910c9624b411d873b131e1a4c45648e986060bbc0bd48ad93e6186c39e873b0e6e18241f883ef0c6607d405589c1107a0204510864104ba19aa434c1b70c6520ce39d8737131e1ce44c883eb07ca1a3c349869112a6261c16f80ad018a030c46088710336168c1c581510a7e0c6408187db8ec21f943aa47998e861f2a3cbc00901511af60a082130c9600dc02b89ee8d6f1f343cb46758d7a184435b44938a5226620bdc73d0e761ce439b872d0c0a17fc4b6896912d6124c4ae84970a76258472588e910d2067418c8675124e09bc325867b0f921d043ab879502f6040c722841282f705ec01a873711d221a4249895d0c120fc41f7800f002602ac419417b8e6e1cf44b4849312ba125c39d896b0e7225b433a89270c961cb4137867b0f961d0c3db878d0f921d043ab87c70e7e1ddc3b08e4b16821a4c4a6838911d221a418c819d12c214ec1f583e5044e06a416f80ad018a03fc0bd88ac8ceb1cdc47488691c96258439d896b0926257439c896d0c120fc41f783eb07ca1f6c349894d0f32257c31d82df047e031433a8051001e005c05489130012389231dc73d0e7606dc0d9863a8ceb1cdc39e89690e7225b4324873b12d6124c4ae859f11d221a418c8e4b12c214ec24b872d006a19d40ce86050bfe1f1c3e4873f0e821e6c3ab845b020639161fa8e19815a14323ccc7370e7625ac474886906320674249895d0a761cf44b484971c321e6401a804d009622b441982751c9e1d2c3a6874f0e7e1d043a187610eae1e343db817b02011e6670c87370e7625ac39c896d0fb61a4c4a688e910d20c6439e89690926257429d84970c1217fc1f783e508ea08fc1fa81a90366104c489879904e6077c3b9c7470ee51f6e39b873b12d623a443483191c961cf44b4849312ba14ec24b873912da1cb430485ff16821b5432487db12be1d0c3cb8e19082639241fa84749c331cdc47488690926257400780131c8a20ca474c9610e6e1cec4b5849312ba14ec39c896d0e5a0fbc1f28e5b1cc638dc05680c301822534456838506261b5447487d5047e1cfc0d48e189cc7258439b873b12d61ce44b68693129a397e0618e369cb7392c4b087370e7a25a439d896b0e7225b430285ff07e20fac1f289270c962d04349894d0186143416f811b0c32394e0fa81bc9c971cf439d84931ca1392601a87370e7a25a439d896b0926257429d84970e5a0c6436a87d70e8223a40ce874d115a011c4198275012d23a601a87370e7a25a439d896b0926257429d873912da1cb472488e90c9220cc025895e92c3124c6f187390e6e25b439d896b12c21a4439e89690926257430486050bfe0fac725895f08ea)) (q (ReplayFast.packedGroup 6 0x17dc2488499092a264c4c2802f0916118c211408d806a1ce439b873d13421cec4cf872d0c120fc41f787791c6e1e5c00180e901d6001c06080ad122205ec4cc80a9119a066418683ad0a661714363883f0b460e2c6d18e23011a270a48cc7390e6e1cf44d0873b133e1a4434989950186255a060c7390e6e1cf44d0873b133e38dc06080bf132a1a4448c477987de0fac1f283dd0ef2375a48cc7370e761cf44cf80e901d605ec4cc86c71691244e2c586db0e1d240e6f6814e918318242ff8761108200d423a487186321b4408187dd10d31eec3ad48418716054241ec6931c990ace5738ab707d60f745308301056520ce30483f107de01bc05347cb8eae1f643da47c98e861d3a3cbc6050bee0fc41f583dd01c636e43c1c00103291de639d873d004e009431c417f8ed205fa3bac02701c636e2326c1030fb605420bcc73d0e721cdc0bc864d13411ad639d87390d0a0b1435a47538abe12e23a5c6130d651c36055883e892f187c0df40bf8e761ce406080bf0ce90d2616a8753005e18142fb83eb07ba001400183490c221dd4180817b092e1d2c2948778892f125c39e873b0e6e1c34324899e8eeb0fac1ee82c50ee91c3600180050e7a1cdc30285f707d60f74180849702f619243a585290f050d260018005069200bc39e873b0e6e18142fb83eb07ba1c3434186850a420c1c24b817b0e961de4324899f0f071b1c4cc47798e761ce439b89a30d8e266a386c73b0e721ad406286b28693185c1a48e408c9b193449d434986921cf439d80291ca11af6169861f018e1ac601281be86931ac416a873d0e76182430286bd0c3e0d2235ec02f0e1a014435e470d8e6e1cf473046bd8e721cdc39e89a10c120fc41f783e5015608fc420893b007619344f746b185aa182430286b10192033416982c50d7a108c72b46bd805e0fbc1f2801f00a2125c11f81788d630b5401783ef07d60f941ee86b1018e1c343a98003004a007c02886bd0c22187c11f8179092e1dd6183829c82f31cf439b81788d7b1cf439d87390e6e0fbc1f286b5037e1a1435e47538e7a1cec304860508463942386c3ef07d60f941ee80050016375a358c2d50d6219ec39e873b0e1a18c23a5cae914c62ae23a3c73d0e7618e2386c73d0e7600a431946bd892e08fc0bcc6490c9e24e2017c73d0e7605e430b802f05aa18cc30486051cae00a4211467b8e7a1cec30486050693108c31842d58a0237aa017c2d502f21a3c017873b0e6e263c39e898d0e5a38dc438853f0daa1f5c3a087c906921c3441e8275093619e21a4c34902f10b5639b873b05aa263a0bcc7370e76263c0bc82d5862e19ec48c41798e7a1cdc4c68739132205e4325892d044e1d2c023883d093609d40cf86bd02a602b416a8287006a1cec4c7872d0bee0fc41ee8747130e14dc34882b50daa2a1c4a987d70fba02fc3a0874510e21d343ad80ff012603440b5819112051d2e01787370e7a263439c89910d7a02b411380350e76263c396860907e20fbc46080510336168c1c581510ec21c3439f89190c721e241398023015201b4035894312060ebc18b83d28d7b1af401787370e72264439d898f0c0a17fc1f583e505be38dc283895310e2261c3498d7e8d7b0b54143802f0e6e1cf44c68739132205e4325892d07ca0fbc11b873b131e1cb42ff83f107d61a2c35e8619081a13c471b82df10e2254c14f853f06320d9c15a8163015e230235ec7370e7a0b5414382270e76263c30486050bfe1d2c48c8639062e1af44c3850d0e8e014401184228e8f02b439d8737131e1ce44c8872d0e8d1d2e01787370e72264416a8287044e1cec4c7872d0c0a17fc33d86bd130e1434056870d00a21d1e06080c510e2254c29f82b48e1b18241f883ef07d600843cb81f8856b1a4c1c282b50d8b1b543bf87e50fa91af601787370e722644257873b131e1cb41f583e51c8602b471b82df10e202cc4a9467b8e761cdc4c7860507d60c64186887102f600940748db885ab1cec39b898f0e72264401783eb07ca0b5c4a9869305aa075c551873d131a05e432581ac85ab1cec39e86390c66186416a8737005e0fac1f282d712a61cec4c7873913221a4c4c486c316910b5630486050bee108c001852882f31cdc39d898f0e7226440bc89870d222d046f58e5715f6103c1fd4179899605e41ff8afa82f305e4572802f15421cec39b898f0e72264416a89530d260aa45a0850114890b561f583e51bc20b522f1c41d08110d2630b8e4082f30d242f1800b001205e22f1c9bd005e2a8439b83ef07d6178a0bcc73d0e6e263430483ef07e202a441e82750e5a126c33d87cb0e861edc3c687c90e821f5c50e89ad0e76263c39c89910bee0fac1f283dd14be375c0ca8871120614fc18c817902ee1b542f7870d07a50d261138035005e1cdc39d87390c0a17dc1f883dd001e000c000883314be28740ca8b411206185c342816b0d6a1acc54182c51c6e21c406980d502f626241498523097604fa113c02f0e6e1ce44c8873d131a1cb42ff85f707e20fbc1f283dd047e24b4137864b07122b444d681fb044e20f435e849b118219ec0b287c50f9e04743a487450f061d44362800f0006000424b809514be06541438367120625cc0bb83488d8b00bc39e8737131a1ce44c883e507de08fc496864b044e20f44f78aa107d626f40408a1d0012) (ReplayFast.packedGroup 6 0x17943aa859b10ea0c4c3c4876b0e7226841c5819b00521cb44e880e701da24440bd83ad07a606041388087123600c44d845eb8e6e1cec39e899f06261ce44d0869312b9167e4cc86c702f5166e189819b0a7e02bc07f43ab833a168c057884087131f343b74337833a193215ac7390e6e1cf44d085a30b362334062899482ef1cec39c84ef0d061aca097c7d90ead023e3c583d2811b1cf439b83ef07ba01641228263129100a639b873d0052396439d873d0c120fc41f780a90046008431c4029856a1cdc39e808d10ea1cec30285ff07d60f940978337011e00a40fa86310c2e18640bb417f8e7a1cdc3048df90cdd023e19b808f0e7a1cec39b83ef07d618c4307861b1c0e19aa047c337025e1cdc39e883f056a1cec4cf808d10ea0c6429f819d0e72268439685ff07e20fac1f2859f00b2001c004808f132612441d5894900ea24442e48389079609b449c8e2512ae1a4c05786d5119a1f4c0b18749023a05fa1c4c7370e7a023443a819d006a0fac1ee809307120eb42f543ab8e6e1cf40468875033a00d41f583dd04ce024c1c483ab0bd70c1c0bd408f8b3e002402c83370e6e1cf40468875107e04bc39d899f063214fc0ce80350e722684396860500ee01e44888949075e099c1c48093011e179c24a80fb005e06047058769132a1d2434887d30da90e2639b873b0e7a267c18c853f033a1ce44d0872d07d61d343a787410e861f5c3c686d507a61a4c1c489571c4a24e22cfc73d066e181430484230bee0fbc1f583dd0b3e122c6fc8463039e098c029822f03f1167e19b87370e7a19bc39e873707de0f740e78e2904c50cde39b873d107e023443a819d006a246c0088271066e0f3c3a0874d012e023c02c8778879f09c400887370e761cf44cf83190a7e06743ab876d020203440ee81c311810cde39b873d107e246c138808d10ea004409782b50e76267c18c853f033a00d40008003000a0cdc04b874d0e821d5c4608100866f1cdc39e808d10ea1cec30486050bfe17dc1f583e5092a124401789930916118c31986170c3605de16f850d12ae02cc4ca412f8e6e1cf441f82b5011a21d419b812f092a124424c802f132626141e7891b002226d4001800502ed0f3e39e8737056a1ce44d0873b133e181401487791c16189c03c89950d2219ac3a58a48866f0ad439b873d011a21d4133827104da252448d8939039e0f3c4da800302ef2304513412f8e6e1cf441f82b50e76267c0468875063214fc01a8739134218142ff83ef07d61d6c00780130022261448d859f03f20f3c49c8053009e04bc3478691132a1004286412f87ca17fc1f881630e721cdc39e89a1071206a439d899f011a21d418c853f033a00d43968a490daa251c3ea87d702ee28e439f874112221ddc3c5812f044a0f4c19b8980879f003c1f583ef0e6e1cf4008891b0b3e07e40d4873b133e0c6429f873913421cb41e78e2512ae1a4c36282b68b3f1cf439b85f707e20f74004800b039e27fc0ca894900b624421e7c7390e6e1cf44d085ff07e20fac1f2838b070a0e0446689571302058c712812f0012073c48889ff00b6252215ac7370e761cf44cf808d10ea0c6429f80350e7226841f280ad056a0f3c1c58385071223344ab893902a603146f48047005e20fc24a875b001e004c008898512363874313867a856b02b439b873b0e7a267c0468875063214fc01a873913421cb41f882b50bd6168c2cd859f119a26540178153018a01340248957127220fc349826d08ae388448881770da91d6e0ce8103012e124e3ab87d90e9905de0ce87d70fba1d043a2874d0f161d6c04983d302ee03fa22bc7390e6e1cf44d0873b133e03144ab869310ea18140008e0b130a395c00989c0856b1cdc39d873d133e023443a83190a7e1cb422b849300120ad436a868f118224b215ac0ad0e6e1cec39e899f011a21d418c853f033a00d439c89a10e5a18142fb83f107d60f743ea87dd0e7e1d143b0875b108203fc46681530322244406a80d3133205ec2918301095e0a1c72182b5124f2654062895691831cf439b86050bee0fac1ee8529060e266406b817a8927115c39b873d011a21d430285f707e20f740ca89111182249c06a8492928718242ff83491aee18742354927815a1cdc39d873d133e023443a83190a7e067401a873913421cb42ff85f714ba03fc49687550d1e1cfc3b087e310821c3c46686db02a6163452785651339230639b873d0bee115c1ee83f1032a2444056873b133e023443a83190a7e067439c89a10e5a249c231893b1332035450080ff0eaa1d5c39f874111821e2c4668153009a01245278939107e05c413683d2927717dc3028528924f1cdc39e85f707ba0fc40ca8911011a21d41a4892d01aa2664493863f087524b605687370e761cf44cf808d10ea0c6429f819d006a1ce44d08a6101fe1a443498755132a255c39f80c50ec2210446649278e6e1cf42fb83dd07e20654488873913421cec4cf86050a4612ec2c089950d222a1c510816b14c1115e05687370e761cf44cf808d10ea0c6429f819d006a1ce44d0872d0c1218142fb83f107de0fac068800b0006001c07f87550eae1cfc3a087610f361ed442088cd02a6388448887790bde16fc2e4899d1326122c2178425005e115c1fa84230e8e07e430d86308ef31cdc39e860907de0fc4054883f0c0a))) (q (q (ReplayFast.packedGroup 6 0x1d243d685670db61b844c0847506e6187435a40318056034439c87370e7a26841c585a3033600a430486050bfe0fc41f58031010e21d408b80ad12320534543876506921d143f5808508e9021e01887370e7a0f742fb802b01a20fc40c889110e72268439d899f0c0a0354069899902f6021c0738994810f1cec39c83eb07ba132c34880b1150e28ac33a82c5060900c639b873d07ba17dc01580d107e20644488811f1302021c01841778e6e1cf41ee85f7005603441f881911222181406a899901cf12ec292408787ca0f74323864306e900c639b873d07ba17dc01580d107e20644488816b00520fbc1f583e5010e00c40178439106620fc01c89c9000200246eb89b103f2039c43a4031884a1cf439b842f0062264a043c02b02d603440a080290c0a0fac04389c9028627fc0bb8db912321af451041778e7a1cdc015802902d627240a189ff023e050443a80c701a60a8c160828b1415021e068873d0e6e0fbc1f583e507ba00040048dd70107230443a40318e6e1cf41ee85f7005603441f881911222047c4c0816f02d600a430483ef07d60f9401887e10fce1d243a0879f0106000400480ab1bae07e441f8875079e246a041c7370e7a00a430483f107de029c41f849108f900c639b873d07ba17dc01580d107e2064448880290e72268439d899f0c1217fc1f783e5006208fc23a8939010a020c4ab8693154608844f9408387d60f9404182de810b0e2c2d1872d0bfe17dc347861d02ee244a041c0d10e6e1cf430283eb07ca0b5c149817b01a621d46dc80c3004e378a018c02b0e721cdc39e89a10716168c39d899f0e5a0fac1f2883d0e26255c34782d705be0a4c48c817b01a621d2015c08700561cfc3b080290e7a1cdc30485ff08ea00c44e88003010602144ca8401130900c615b87370e7a00a41f283ef006208fc49c860907e200dc110883f044a294215bc7370e7a00a41f283ef006208fc49c860907e2297c4f78037107e089600180aa810f00c4014873d0e6e0fbc1f2802f047e24e40bc803d13dd00c6043803100561cfc3d287390e6e1cf44d085a300521cec4cf86090c0a17fc1f883eb044a11d41fa8401132a1a4429b84e1015a02c472e8874844b00c4043802f0052079400189d083cb1cf439b8039004620fa0c0c6210819021e015873f0fc61ce439b873d13420e2c2d180290e76267c39686090bfe261404389950d221c4c0be8475005e0fdc0bc8aff0c7619d20bec621081502362388179005d021e39b873d010e02b43a3808d12ae02bc71b8874811b00c40d4802b0e7e1ddc39b873d0366079449c80010e721cdc39e89a1071600a430483f107de029c41f803704da277411289c903f60232043c031035200ac39f877f0ec21ce439b873d13420e2c2d1819b00521cec4cf860907e20fbc420808912ae021c076c17d107d021e39e873700fe00dc043893881131a4c18982b6810f06cc72f8032806300ac39f87610e721cdc39e89a10b46066c014873b133e18241f883ef015620fc043868f0d26255c0448841006e24e40d987470e6e1cf4015873f010600c44ca40898e7a1cdc04189950c120fbc1f88029015620fc3cd87610e7226842d186050bfe0fac05680890236143443a83f5080200bc01c849501da116a043c73d0e6e00ac39f8083132a1f8c3b0873913420e2c2d1872d0e1e021c018808881db05e44d881b301cf004448d40898e6e1cf41f883eb0c0a02b408d8875015e255c30483ef005202ac41f89850e8e02140d980371271021e36d87370e7a18241f783f1005202ac41f873913420e2c2d1819b0bfe17dc420814d00720474113847508022614043850109e2162c59d85631339021e39b873d0c120fbc1f88029015620fc30283eb023626d4009887481071cdc39e860907de0fc401480ab107e1e943b087391342168c0cd873b133e17fc348853701062104270803907ea11d411340838e7a1cdc30283f107d602b40588082810b1cdc39e860907de0fc401480ab107e1ce44d0838b0b46066c30283eb02a226c405680130107046c43a4031915a1cdc39e860907de0fc401480ab107e3954200802f007236244ee402b8e721cdc39e89a10716066c014873b133e1cb430486050bfe0fc41f787550faa00c44ab802b10ea14fc18c810101fe003c05680b10156265441f80110026246c4c28085035206cc49c8037010e020c286408784da0fd4200802f092a1dea042c72d07d60f9416f80838d1e1b52015c7370e7a00c44ab87d50e76267c30283f107de0fac1f283dd0056045c6eb80c3132a14dc0418317004a246a041c3f107d6181408b89190e6e1cec39e899f005b1cb436a402b80521cdc39d873d0c120fc41f78083107e02ac015802d0c71020e39b873b0e7a267c07589990a661ecc3b587391342168c0cd80290e5a020c1e4830d02f638dc0728105122217142f78181011202144d840838faa1cdc39e873b133e03ac4cc85330e5a38dc48c86d10d8e03a40bd40318f121dac3aa87390e6e1cf44d0838b033600a439d899f0e5a18241f883ef0626166c43a85eb0bca14cc29d8999130a020c07380ed122205ec1d683d303020164053883f0062021a041c3ef07d60f941ee80271bad00c639e87370c0a0fac1e582710106246c0c080311222039c6dc40878e6e1cf439d899f0bd614ec4c285331332) (ReplayFast.packedGroup 6 0x1ad6592862315611ace2c0843c8d571ce439b857f0de91a8655882f514b119ee2b2842c8cef19dc59246798e7a1cec4cb86c112c519de587851714b1193636e842c8c7724a444b8039104917ae4ee821f15691796417883900c220722f1c81f00c220c22e2c05d00be23722cfc2c1019901a60b580688b37066c05883150205162635086ab0c2914ee13f80a68a6f04340654119804a0462299c4ad050a02a2292c39f0e31148e24e88608a0b128c2d3860c89bf1cd433c447d84d219da236c739064e1a9c36c41678346059a22dc2051c19115e1c5871087e318642f143cf8be217d423843c98a86175424f860c869318042f883b90f050cde0cf80390b42054218bc2ab0562301a186c68309e6131a15bc3190a7e17bc3e580fe805718242ff83ef07ca08ec238802a856b0c5c0ef42b388c60142145c0b10b3a0cda113c7bb0ea1089613a849b012507962c0843a82f7084c02a41798a02102a0bbc6170c2903b630485f70915030630f8d90817f168c4208713011b1fac045c7bb0ec902263428614810f187430a40838106232c45d81251121020e04188fb024225fa042c40108e900be0178085068a0d1c55f408595ae0d04576402f94de2a341a18a72805700bc0bc802a8107048c08f890e80630d1c100402d8e7a1cdc334402b8e6e0fbc1f289ef047600ac40b803d105900ae01c803b113d00a639b873b0e7a267c1f280290bfe0fc401588cd02ce02b40188083017e21d40ce802d001e1cb429f88710c0a17dc1f583dd000a000c18385290b3d020e0188b1c805b00c4014802d010627ca016c02d00521cdc39e802b119a0f942ff83f102ce1ce439d8609010a19d42808474810b1cf439b83e5005217fc1f8802b119a059c0628995056a1cec4cf80bf10ea0c6429f802d006202b4396860908ea0fd4270808b0f49020e39b873d0c120fbc1f88029015620fc01889c10102288439b873d0c120fbc1f88029015620fc01889c10bfe0f9401588cd010621d4008891b005a059c1f5800908ae001c15981f90582032a041c7370e7a00ac466860507d603046dc402d805a00c61f280290bfe0fc439b873d005623340b3873913421cec4cf86910d26249a016c5ff00520f941f887370e7a00ac466816706922c72015c0290e721cdc39e89a10e76267c30483f107de0fac1f283dd0056034401680ab1bae20fc43a8031005e00e44d880fb0022273448d834913e61a4c4ab808302f227ba041c3ef07ca06cc11f40318c1200a401885ff08e100b601880290c1217fc043819b0e721cdc39e89a10b460e2c0078083132a0214016814f005218241f883ef007203b2016c031005218242ff802d010f11c4113402d8e721cdc39e89a10b460e2c0078083132a021404388750e76267c29f8319011202b430285ff005a1a3c057895707d60f9416f850d0c4200a421f8409011a07944f7408d8e6e1cf439c89a10b460e2c0078083132a021404388750e76267c29f8319011202b430285ff0d1e14341f580af12ae0f9416f8621087e102428382d9006200a41f7870102f202340f2823b13f619141b385830df100b63b0873f0faa1cdc39e800f0106265404388750e76267c29f83190059023653d844d13a902260cd8224810f0214018802b01a21ce439b873d13420e2c2d1819b00521cec4cf872d0c1218142ff83f107de0fac1f281171232030c0568957029a1d8c3b287410e8a1e043f580890e2606a411f808c810b00c401580d100521cf439b86090c0a17fc2fb83f107d60f7408e81911222047c0908981133a16342c486f302ee21d408b8919128613c44f98aff166611b4224802e810700c401580d10e721cdc39e89a10716168c39d899f0e5a18142ff85f707e20fac1ee86910a6e020c08e8191122204844ce858d0b121b6c257870f0fce1d043d384df015a02c404240838e6e1cec39e899f0a6e1ce44d08691006200ac068838b0b46066c014872d0c1218142ff83f107d60a2c43a8117015a05343b187650e821d143d387eb09c21c4c1fa846d005e0d2422a89f2806300ac06887390e6e1cf44d0838b0b461cec4cf860507e20fac018811d0106003c0438995051621d40bd8116851714dc0cd83190162089608187db029905ee39b873b0e7a267c04389950a6e1ce44d08691010600c408e838b0b46066c0a0872d015a05340648761004a1cfc48d87d5062e1b52043c08300621cf439b8087133a160401580290c1218142ff817b0a0a140c23a834882f7034439e87370c0a17dc1f883eb07ba00040ca85231222266406a8875022e24642808b1c81171cfc4a640838e6e1cf41f783dd07ca0fac01580d11bae21d40188087133a160430285f70a46020c4cc80d51221021e2ab8031028204e401580838bee03441ee83f1032a1cf439b87970012020a042c11710e900c6212802b01a200a439e87390e6e17dc1f883eb07ba06444888031133a04842df89d5010a21d4069817b010e02bc4ab808b151a190c6fb86f881171ce439b873d13420f941ee86db0dc226041498372810f1cdc39d873d133e0c6429f873913420e2c2d1819b00521cb430483f107de05343b0873f0eaa1ecc08185ef001e022c38640858e6e1cf41ee85f7005603441f88191122216fc090873913420e2c2d1819b0052182430285ff07d60f9408b80ad12320534543875f0692)) (q (ReplayFast.packedGroup 6 0x84c41949c98aae10b24e1c2b1035d27062af842a937b01e424549b58e7a1cdc1f783dd04c6122433446ab8d0e1aaa4d8c1d7035926b672387508fdf0db410847c5885e161a383c367042111f6134847d0f8a1f3c3e887ef0d8a1e74383871e87a3067c3ab87550f9204bc04a83d1020505860b08165072e032a4d1c5a50b1926863448992933f0e6c11d499d8d0e160c263499b930606f24ccc5170fcd265e28b84b4929b111c4a649958c5e1ae24c9c2c1053d264630d8614931f160c221498d872a09dc1f9498b93d627a41f9498994fe29f41f949878d021abc37d498589a61a72177c2ef0519260e109820085eb30e428b82f49303379c38f497f85860a72164c1f30592125a4b9c4cb12db155c25b496b894e14ea43ac51710e925a626e895e92c7087c021487585e21f9a213c969084e21d4005863d0d0e20b445d8c8f088e20942638963088525a621386870c7a185430c88bb043a1a1c4b584cb12be25a24b5c21d0d0e131c2ab8d7512d334cc3c0883f1a09258e31e86870976150429485f10e46258637e86f507261c6a4afc44707fd25761cc871a86430c8436c47b385e20a42213c875084e1ecc2138c928f67257431e821d0f6634ba4aec9270d12257468882ab00161f94620495d8c7a255e3cd8d4892730d046be48758c4621d42138c83127231fc4a9c4470d0e253621589498aae131c4a3c4cb07fd250e27684c6927318f42138c830d0e20b248dc61d09de103243ac91b088e21d248dc91b0c460874343892d0c7a06c445d8cb305561e04654492d8d0e249e31e882c9237109c489491983ee1b62489c623197124462a185288de713bc26244438d0e1322213c42708861bcc31e88bb0f1e325a487c099009d1e7e0a9878902720324066835b06ca06843cf48fb8c7a22ea379c6f3084e323a3e0c2a305191be61b587888de71f04002800b0012110c21386f9043e084c31e88410f06227c3798b8d189a1eb45fa815300aa013c23380a8913f0f641f3825103d2225e18281d48df31be421f889e8df3186420684cb088612d2379cc97099b18f43cd44438f82109c00587bc884f1f0437c88970012087431e88bb0f6608745798aef17b234cc37981ff040206b40d884b9096a0e94121830f06f6109c266844291d330341968788919b303426b8d32919700145b648c18272068c0ad860c91771a040bb4897843a225c44fc63d0de5225e22385171123002c61d46f98df221d631e821d0de521c617887a0906310746f146f98f821be421f861910621032430c40d10a7132c25b46f98c7a2104365879b0a2e002c61c87a118890bd617a80e08def1be430986f6906707640d647c18c461f044198c80909b01ac07181948f83188c640863d0f3621043e086cb19561e8465e48418d1220b23bbc47f0eee1d5a3e0c7c11067087431e87b3195d1f06419840f0f8218f4416821d0d121a046558cbd107f0aac0d8483d887e132c20648398a8a1b62419cde31063132c25a482f843a1e02416c6190c291f063e08cae904b155c2154817843a06c23f8c24503fd1f9e07d80de8fcb0bc414647e38f32137a3ebc35b0fad1f8616481e3092d1ade3ab86b708211f6e156828c8fb3129c05447d786ca0fca3eac5530195112e16681c0888710a4216844b0886156c36847d3865a08023e6c7d51c8e1c3a3e5c46908191f0e1df81948f83111c1fd47bf85460a3a3dec51718591eee22387b789aa0ffa3dac4b108551e0610081b1065a1e023d9c4470de707fc214865504821bca3d8c39d0e351ebe154828c8f5b135c25a47a7848207fa3d2c08100851e86155828c8f3f0c941f942ff85fe38d23cdc681010d1e5e1a08795851e0804151821303811e4e31e878a8f230e3c11d478f89a612d23b7c79d0fed0926124876f0e951e36344836b053d1e2e3408d968f13054c09e4787889a10a23c2c6730ca91e0e2b084b88f030a8c14f477f82a6033215bc19d056d02fe0cd80be851714e41454679909a214a2cdc5390b3511f639a847c82330ca408c40298cf200a222bc73108ad1df60cd88408ef70c8c6e64779863a37c236ac7330da91b4e39986d2829f066c0a7414d833605320a8c19b02a11c7e397871e8123067c0484097833e025a049c19f0125040e0ce810281ff067407f4101833a0402387c7310e1d1c4639887108ecf1e4c3b347618f9a1d823bbc7cd0f411dbe3e6877c8ebf1f643af476d8fb21e523b5c7e50f5d1da63f2879a8ecb1f943c246258fe21efc31247618f8618923afc7c10c4917be3de85ee8eaf1edc2f747558f6a17ba3a8c7b30bdd1d3e3d885ee87a71e3c1e9474b8f1a0f4a04ac19f0129148e2e785228a4b1ce4292453b834e14ea22dc38f08b508960cf82248e9315247054747864638923a2c3231ba102ae0d380aa814b069c05240a3834e028a054c1a70151058e0d18162814f069c0534161834605820b2c1a302c906560d08194832306840c847438e6a35b208dc1a5023504560d28114822f069408b471b8e721c6a36cc73b0db1063e0d0818e832706840c9472b8e6e1caa38cc7390e311c5e39c87168e2b1ce438a4533834e14ca3a0c39b1bd11cfe3608ac88e2707741e9878b0e1b1f643b646f38ce611dc33646d187a617bc6f98790869b0f4c1a68dad0f0d1b1e3c383d28d8b0f4c3c9879080cf020403346c191d2) (q (ReplayFast.packedGroup 6 0x122403e4da3865a04da6cdc70109ba0ac434e4d978b0229da6c8c1a70346013a6c4c1a7034601426bfc2a9051d35f61f483e307da0f6c4c584d513c535de097808e9adf0e2c3874d6d8d0a0a72659c4cb0546033a641c2c11c211a7e09b85ab02cd14ae31986350a9e0c9c11ec69f0db108e611c83e10479124e13a849b09bd040618c853f0202124c04a45278a5617cc2934b49888211143aa418d8bbe0652079c68b01e60a840c683b90326147c5a440f38d160efc07981931693174c2644b478ac612da5a1c5ab0b152d06119823505b92cee31f848908712cce26580c8814b079c0028533014a12ac31a4b2583ce00140de8533046618d425580a8963b08bc1074b178b521c62584c22916112c3e0f3861b064e06fa584c22d03ce186c10281d5076a06fc18d82dc88e7186c2394a99845e0834107879f15312b5e2d98ad695ff177409c4afb89a60ffa57ac22f08e92bce2e886f10e552bbe3238aed878a0eec1084ae98c8e0ef41da821095cf1bdc37e86810e352b963108647150607040de820f071a2a8a56bc8d70e322b461c9820e95930eec3954abf8c8e2ae621c8621030210ec20485490b9e169424f8376949f17345274a99845e27ac53d8a9903812ade380869c935b26b43874aa1841e08340de81c115060e345504a99871a2a6255ac64104192ac61b6813c9547191c510820d15430edc54cc27905b92a362da8166950f16c40b34a8383820c8c0de4a7f83e206fa53dc22f13d60c8c0e04a73800e110c2638a6f8a8214a2533c5ad06ed298e0de8395037d11ce0f381bc88df11cc2fe846e94c30e5c0e04a5f8abe10b252ec211071e083252cc24b05020832529c641041d29463208670949f150c2824a498c8a095c3f7435986b2083a522c31d143928e61088a1d041903ce1df80f3145717640ca4a278c82095c51389710772002c0ca49718c8225c2513c5dd0bbe19c2510c647041d287613e838f05b9284618e82dc940313741fe49f783ce18da4e4c1a103460d9c09b49b5834606946df487386e204da42ac1a3034a0322404c1a703420694439880900ba21524c6c68b098925c612b821092cb17640c749418a8224fe2ea8376926f1a2414f4933888e10a2498c3b90ba604d40c849258736058a491c27b04192486321843a81cf1504073491f8bae0f061e0872a91af0e7438c48c18aa60cac08d48bf8e3218f4456c8bb0e35217e0ae80c68d471a8c1cc86150c7a1c62414c4190c6d1f5e2bf843a8f3f08341db820e8ef717ec2f885288e7f169c2d684c68e7b0154028827f01511cee2768739819a03241928db8805300a44c6473780521e7a360c02911811ad601487d68a0b00a428243c980520f22306c0291bfd0fce014877a86f300a470b43778052183216ec02907e50b6e1bb83d506f100be16e83df05b500a601486b50c261b0439e87370cd626d439d802f14211cb64de890c8e0b048445c46b5805200bc350c63f0c2919de49f89410dba24f2326c46307e11826109820c8c0b1a2c26445ff843e07fa2fbc6871b6d17ae45f8901023e25c223ec58302710fbe500889887d721e446c812311a50f9626b895487bb19141b6820e839f168c0a840fd81fa1b420bfc68b053d03b6100864f0dd101e61a38202805300a439f402d85da0a32015c4f1081900a635a81fb07ca0fbc01488ad046d00a6017802b00521cf439d8633039e05fa015c1fb00520fbc1ee82630e7a1cdc076402988fa18142fb8009000e00ac2948b2507d60f7418380290e722c5c350864b12c900ae0158001005e1cf439d8631000e0024287867708fa1cdc335866f0c2601bc262874900a617ac3118b43043e27da015c0070a1e19dc30480010c0a00bc39e873b0c62108c0fd85ff07ca01e4036802d0c2613143a484f100a6059c01586c9164911f63d38a1d0002181439e83eb000e36e40048b090e6e1934335866f0c2618f423b807700de18142fb83eb07ba14a4183847d0cee2724264447d8e7a1cec39c87370e5a235c4148937126a24cc498885f124a06641d985cb093609d429f83191b3e034c23e870514cd1936584873712461ce4490873d0cd619bc31e84770852193448f8b4681db03b43374a1d83f600bc39e873b07de0f740bf82631423073c3194a0b8c8a1fba4dec97d023e2322017c60f0e7a1cdc3358669005e18242fb89bc9403048446a49f388ee10a24eac561096d274626983fc9277054c02a402f8d822744017873e925f10fc02a4521887e015a017c02f0a4219dc307873d0e6e19ac0fd8e2e8a4317dc302802f0a422c5c49d85ff0c32185c30d8af50a062c7454c84d3043a24ba4e8c3ef07ca186c11b493b805e2c3a355c563097118ee151877e805f1b04307873d0e6e19ac0178e270c1e24ec1f783e5136a186c11b84890c120fbc0298005015100be50085570c1e24ec0f289f30d560f941ee8a0b00b21b041ba817f136a18ec01781d31c6518ee1f783e50476182402c80a70bfe05944e88d8d1506275431d8a6e93a30fbc1f2823b14be294c4e8863b843e18ea505ce2709122842500c60f087624ee3088e27085e132449d89f38c1e27cc01649ff88c610e24f9c60f0e7a18244f9800b0d8226d46fc49fb88ea10ea4f9c60f0d821cf439b8009136a19aa4f7c70b0da127ae11781bc920700e448149dd83360e1c01e8902939b) (ReplayFast.packedGroup 6 0x77c4bc81a90936192c04b892b006a08fa1d1c09507a20e9c05783a287a3068447981a307660eb4041866512b10e9e0d180951166068447983e30c020e0c1c5895108da26f21d1c1a510d6068c45981a7106a065c1e983890c5e25ba1c4c869044e14f43e4411f8d1e1a944de85a30e1d02be0d3883504e209d448a862b12f1025604881a70342065c1e883a7023e0dfc40f80950bda17a429c853d0a7e241c47e890b015e0e241d186c504e209d4468862d12110e8e0d083150c5e23421c4c60707d206843f686d90d1e1a941fc434b8c0e17e41f483db025f38ec36c40af8342068c1d183a911ce1994041409583420e9c08f81a7103e0dfc1e8809107d2065c0d183e3025e23440088271062a0d2c041809512121cd424d86270746239c332890b07121d6c04b80ad015e1d344728def0e1a1b5415a868f03520b7a1c4c31504e200440d081a307c60fb401a803702860fac081823f0eb206a41c482b48c4f0c54138801107a61c241138626812b069c0d0881f032e197c330890500fa237424885c5074a269c04a434b87a20c540d381a1023e207c138801106fe065c39783a90e121b141e981430ff2089c04b85e70e3d04be0d083a7023e0f44048812f06160c6418888e712162394315834b121111b6353871a8697068408f81a7103e0dfc303846d064219dc486868f0e1e0d2c3f446658c0e17e41ed8e3b064104be1d3811f0342068c09783a507460ea446e88e7010607360e686af0cca17e41f483db0e560c0c34486fa8d5f0f8c30085eb8d7e1c6a2e3c6450df50d2e3cc8492825f0e9c08f85eb034e068440f8091032e068c1f18601025e099c13a88dd1212197431686630cc223f4482808315ce12642e387190e3e19dc3b7412f874e047c2f581a70342207c1bf83d1032e023c1e9812f044e1f2447e834b0c5e242a1fcc70f12190d2e1d3811f03420fe447283d1034e207c0cb85eb06fe023c09783d3044e1f2447e862d1212022c3638dad0d8a1ea43f683e30c020d2c38d868f0d5e241c2ce833687f3065c1d3811f0bd60dfc047812f07a202bc1fc8102866f02c419b83fb09c10d2e1d3837f023e02440d081a307c60fb433b890d08ae1c3c349864b0d1e23941f5874503660a1c11b81fb06951f2600984990f47040c313c143012d17ae0d087350e662424315890a87f306841d3811f07c618041fc8731117e24321fcc3a70342047c1e881a7103e004c47e80af05460dfc0488607032e068c305860107a6022c19b85eb0f46241c1fc8401160211ac31386430c2a22ec34385028f47068c0d284cb0e5b033c51e4709802209c46bb8102874f068c1d388c90dff18041f188be8d7f17e41ed8e3a874f06840d18889074e069c40a83d10dfe0e0439688c7063214fc38486f70d7e099c13a88a70cc2231235fc6ff0dee0c6439881a3034e20540d08889032e1b143d187d10d7e367c462865f1186172402e847e8e13068c0d080910bf20f6c5a2872b010606840d188890b961cc40d38815032e1f24462827509361b1436887df0e121b523e4c1a1034622242e58731034e20540cb871f0fe61fdc3fc8def0d8a1b541338709114e1e74331849111851cb637f83d10e5a1bdc04881a3034e20540d088890f9227140098011117a18bc44a47c98002000c512816b14c91d5e019801113891cb637f86070bf20fa41ed872b0db218f434086fa812317e41ed86db0e560242390c1a70342206c13a88f48e0b06840d188f7024222da371c1a103461c1236fc1a103460694423812110a11b76112814301fd1afe0d381a3102a124c24888c50cbe230a33bc11f0b4624321e8c1a10346069442b811f1095024630083e30db61c640d381a1032e068c0d280830e5e1b7c36e88f3106a25f4459886b0b96168c35f827504e2099c4bc89150cee18ac316866312f625bc4ba853f0026126402e875707a21f240a180908d7f068c459860107c61b6c38c897d0b460e2c0d088f30b960ecc0d2886b034e20d439781970dc61b143fc87210e5a25e435f897b0c5225bc24c853d0da11cb60cb86c50fa2069c24988348dc7068447985cb034a21ac0d388350e5e065c18a8319122a25ec3158979093618bc26f896f0f9e14f43ce4095812a1f243a546df8342068c37186df0e591b760d081a30dba1c1638288f89ca30c6c1834e4f84ee08fa726c5ab02c5392e2d589249c930d4c14f4e4586a20a7a721c21b0359046e19280c30a9a046a720c6410cd938ee47d872a9c6f191c21c4e33809a2a32717c27f015513ee2a6850289eb13d427d83769c5308741004e278c8209741084e258876127421e4e238b4e11c2710c44d085500ae310802a9c3f02f4091828e94230d9c160829b053e184c3088707041e06fc13b83bd045a284270bc4cb0199382e1b38a208bbf177c3954e078d66160412cc6130991093612c824d05b937fe14f831b054137ee23184369bf30aa40d8828f148b084c196820e92c3190c4b04941876a070452284968e7f1274343873f0d0e110c4a084c69bef138c6f14df389aa12da6f8c4e70a3a130a3f7c64504ba1fba6f6c1e70c6937a6305860108d636226f3c36d026d216611081ac9043208400988589bc30b0c24b4dd7865a0a3a6eac2570cd9374628b84b89b9b2c843118aac90e7068c0d083e307b621ca6cbcd97161536fe0d381a104ba))))) (q (q (q (ReplayFast.packedGroup 6 0x126c049809501060ea409740958126068c0478085024a069c0d081231016004c445849b0e6a065c1f18601012a124c3e7879d0b2a164c44788870e321c6c3768588812b068c0d081a5108614fc1a5888c8127068c0478085024604940d083e30c02024c1c0837b111e21f438d86ad0d45024e042808f024a048c0d081a30b7a020c2dd88850cce21ec1d281a510860d2c4468319034e202c009888b093609d40cb8d9e8027023c0428123024a06840d180130b7a16ec041865f1109004e0478085024a048c04a80930342068c37f888f0702165439881a71016069442180910c0e0fa40cb879d0bde1d543f587710eba1db4387868f012e2204009841307ea02bc36c888c815f1a3c0d081a50346210c303860106321a440818e19110d025e34780950342068c37f888f034e202c0d2884307d20f8c314862d111a21dc18c8693002209c415a887d020606a405682de812b06840d281a3108614f429f88810c522232049c0850342023c092812303461bfc44783810e62069c40581a5108602440cb85e70922126444288810cbe198c314808310f622341d4826706322602042c08f0122069c0d0819703460f8c30086df012a21fc40d80af012e1c1418c80850bce126c24888f511de197c33188bf0106236c37183b104ce0e2c4c04085811e1b7c04b87050a7e0c6405781a10346025443f8597034e206c0488197010a020c2de879d0bde1fdc098875d01621c7c1e587c9023e23ac008862d119d0216057808f0dbe025c382853f0342068c04a887f0b2e065c08085ef0eba04c43ce87dd0632069c40d80ff11de048433086ff11b61b54371826700be1a443e4809311e20214475412183420254057808f0dbe025c382853f034621fc2cb819702021e743e788f50e42137a08fc75d02621e8a080c0950342023c2dd88ef01ff197c058c0950e42068447a808f0dbe025c382853f0632068c43f8597034e206c04886ff09261b8c3e787c70716089c0458e47023e115c34786910d26192432588f111c223b408083ea812f02bc0d08095011e068c07f8097016216f41a58082815f068404a81a307c618043978731010617ac47c40978342025404786df0a7214f447888eb010a18a439081a111ea03fc0d3881b0c5e233c0088097044e02ba042c1a1034e206c0d1887f0c16180401a8039010a23b207fc1a1034e206c24d849911ea18a447540b1811e06840d1809510fe165c0d3881b0dbe065c3ce87510bde1fac3b88da10f7204c43ae80b111ea18ac31488cf11d609c418a87c88163023c0d081a3012a21fc2cb81a710361b7c04883e30c161804339827501fe1a3c38d86e308ae192432588ed07d602c4478810111c20c441d587c9006a021447541018342068c43f838b034e206c1f483e3020200d40e78097015a004416f81b3119d04061f1860b0c020fb411f84750c3606cc2008634816306840d3881b034621fc1f183ed01621a543be88e1006a08fc0d481b3119e004418a81de81ff06840d3881b034621fc1f186011ade23e438d86a50d4e23c4470831107061f2419b4095834e068c0478121101e040445a849b04ea068407f8083012a16fc048812f8e3e1f8c3fa41018342068c07f80830e5e02540d3808f0242203c2df86df0122069437f871f0dc61bdc3f987f70ff216545a28def02021c1431586290eae224a080c1a70346203c0cb83190a7e1b543ce870b09221b1445782670cc6228207fc095034e068c0478121101e16fc048860707d206840cb80ff116a198432f86590dfe2284457807d02021b8c133805b0922286c512873111f6288c36c8a1f0e0a1b3436789ee81ff023c30385f907d20f6c07f812f0e0903fe0d381a30242203c24d82750e6a16fc36f81970a7e03fc0d183e30c02165445c87190dda04060d183e30c0216542c988b91162162438d40ff8f3a02be3e784de812b069c0d1808f0242203c36f81a107960ecc0b8816d075e0eb404188a11156198433288b50e0a126c0808011039a224a047c1a10346025447980ff12f2023c1d983af0106198449e408f8346025445981a111e603fc4bc86ff137a0e2c2d181a510d6023c4bd853f063202bc0d388350122065c0a280830b961c7c3fb87f90f3a1b14248826712ea198c49e4145834e20d40d088f3032e198432f893d12ea099c2e484910da1047e3e686d481ff069404a886b011e25ec29f8319015e068c45981a7106a0684479819707c618041f682750936047c4de87190e361a040a380ff07060e1c0a2814912a224ac3ad86ad002224540d98db7046d051e0d088f303460ecc35f808281ff05cc24d82750da20f4c0a3814b044e21a4112816b01fd05ce13a8172823f09d429f83190716047c0b9c17502e605bc1e9822710d21b7208fc38b0b46126c13a853f06321b442f7817102da04c41128143056d023e0578095034a21ac0d181a7106a068447980910c0e0fa41d3808f062a0c2c188891512b22544315866512f2020c24d85cb0db2069443581a31166068447981970d1e1aa43538977137a167429c89ac815f02540d088f30122068c1f186010e5e1cc44d78083137a1bb4456408f812a0f441d380af034a21ac0d188b3034e20d40d088f30122065c1f1860107da0f4c701808f044e21a41c48e470e1a25bc1d189150022166c4bb811f0e3626f431485a308ae) (ReplayFast.packedGroup 6 0x239c674892b1aaa0d041c38c99051e079c48a48e7824a24ac06888e71aaa185c6e98d590012158c1a288f091cf0474269896f11cd25e632188ba92ef0a4419689cd144124ae4bb898112f2145c35588fb125526064bb89810a2e1aac31186171ba633024c0c977197e23ec4bfc2ed1ab20d14148497b8c3621ea4bbc977024a25e665f884f19d125de4bb84d3023a25e409288e692f325bc4bbcd550c4632f24bac61b0d4125be323895989a6126a4a8c2411115252e6dc85fb02c9250615180cc927f12146d5493d83ea3842495cceb109e3302492c4d3168d24561518e10921b0a8c0d8490b8c8a21ea40ac64310291e6632187989213374c6aa49078c46350a0cec19b033a02e2482c1bf0382078c5a048fd9916191c64841998332067406d46e78e5e1cc437348f78abe35d247ac6cb052123ce3118d1691e3311c6c68be491df158c2b08d4491db158c6a248eb8c46306a473cc7313aa350a472c4d5114d238e2c58174914f0ffc21f88a7096d238616181c091bf0a0c05448dd8abe37ca46dc62319f5235e1a28842824b145c17884b901c204943d948d1887a155c6f948cf8c861e2a464c3430f65231e1a188428b7b02b4068800f01f616f206cc0d909712316541862705b11eae224842a8a371eac28d48c383920a4245fc3431b1d22f62b08cc491730d143d948b78c7a361a45ac50b051d22ce0b580e0915f1b2437548ad8ac60d146c648ab8b5a16c439e444b845a112a453c55702e922861968144913b056c39e487d8426195a43bc87710f922563118d1c9127188c679488f89a61f22446c22f0381222e322821091131594215488789ba2ada440c6431b7921fe322878a90fb190454c487b953221de1178d9090d7190c6c3486988ee10fc71b47f58c361fd2433c2ad192d219630d8c3090c70cb41484857871a0b62427c34110870bb414848358bea11aa415c4dd1b011ea610e81fe8edb13743b3c0fb01751d8e3b6876282a305443b387a89053185c6a742d185a219d240fc3d9046d206e10987a6902b161421d480f8282033a04bc5a1012d036609680d905211fe61a28cea8fef185c6a047f58c2e325a3f9c61719cd1fb622a87eb84421e923f4c4dd07fd1f8e2f981948fbf066c0ce80b68fbb0ab414747d9843e08023ebc21d1c591f4610d81b08f9f08840d847cd88aa0884022471384ca1c4a3e4c45507fd1f1e1108e2c8ee70e6c107474388aa0fea24dc49b07fd07763a181dd0ee61f423dcc2ab0552300a3d1c2ad09bd09be1378d9e8f3b10fc4a347998b0a10f2378c4891c4e097421e86f10ce11df61dd83728ef7337c63483411a191de6154881683e307c416381b88ee31c044c2476f868608023b4c2ad01751d7670f84b68eb70da4107475989a627523abc4d7096d1d3628b86aa8e6b134c26a8c188967158425947218c22391238fc04f00a616d40b1470f8456083a386c5cf13451c2e0a980c88e1307640d747058a06215237fc5fd0b5a1cf2379c281050a014a376c3bb0ce112b625686388dc71844307835d05420ef410846df86a20e5410746dd809e1f6402a46d5872a08da366c2d7072e0322362c3250a8e36e2357c1410255189e1cb83950c4e1aba35fc2f703a91abe1f08397072a02a402746ad8a821432353c43b0872173c2c546a583d60752351c25703a91a4e253846a8d231c043744677877a00a2332c341040119860ae8231009d197e22383ae8cb3134c5f7464b868238a2324c6030c5711ac39e462780aa129c02745ef876a0b721c0c45f070117b649280528bd710f4712893e8bd317c42f9850c8bcf17f4301850c8bbf252c46f80d510c5172e2e9818e8b7f16fc47180d310cd172618f81168b7f036406b884e8b2b13142ca84c88b7b045443245a9878606522cdc1a50346031a2cbc27b015116562d2850c8b27075c17081d48b2319f425186388b1f16a438a458984ae297229fc5f50b1914e610981b08a4b0d0c6bd450b84260cb45104509856202ea26fc341051d126e21f896d08751266236850289271534063446d8b4a16b421d44598d861a6a22bc5750a51104e15582ee87f32f241f5c62317c90f4607c80ca8797120422f8438878f147426243b386d205fa112c57f044a1cfc21e43af8ac210aa1d6c2ab00590eae1b3829e8753142c2fd8508874f1c7437543a3868638a21c4c439087e0ffa1c3c3411af50e0e107879f06e5047e118811e870311941bb4359868a0a3a1a5c5f30b150cde269896d08790c66115824f0419025e0cf8096811f067c04743118b422772185c61f1281029659280a4817f0e2c05f42b78d061bca15ac619105109d6005877a84e3168c6b741798c3a05e2134c6411ba9099e20c8df681cf173407342278c3627da112c6430fad077e12b8a50839f0d9c09f41cd8d16264a08cc1a5023106361de877882eb191c21d4173873638ca0b8c3c70bbd052e1e3818c82930eec57941478b66235a0a2c647042104ee3108408826316dc292412f8aae143c26441218d0a25fa08fc64506b1040e1a8824c820316442f8858e81ff09dc13140b184d2137a057c25d00f9025e24a80390ea21da422c40958cce1bda049c1a7034620ac01c889c812312246d5408f862a1c22042c6450f35020e109820e802706840d1813b14ee069c0d081a30122023c04281250246202c009888b04ea)) (q (ReplayFast.packedGroup 6 0x166c303860107ea14341f483e305ae2ab454a8b19147a002c18b84dd0b7a295a749c83315293a461f183db11f602241b94acd891236c2559c72b0cd5273e4ef89e1139e274c1a08d8c945f0b4c2cd4807802e201a50bcda706dd03d607a83e307da08ea25fc1370b1508f61b789b51cce1e2c28640f59d3208f41fa8de91d26084c21f86070342068c1f1860107b6285c25f8a2f087a004c559868708fa0dbc73386050a1a0b0c14e80f50b5d2ace00986070bf206841f1860b07b63a42517c3f51bd2084c1f183db0b0215fc1ba8a2f0d1605fc0db8614945f0fd46f4857f0b022b1451786650ede2a2a517ca7100622baa25fc43f04263a641fa8de91d2608f450b81a3034a26d42cd80c91d2a06dc25f8614942f0fd474f8e9b159a28bc55987f1142d28be3db83e907c60fb41ed89fd0fe228ba566c3e907c60fb41ed8acd0f6e28d274fc3f51bd2069c0d0848900fa3a7612081ff15893a6e30381a30c0206942cd80c905a6140a11ece9907ea37a474980050c0e182c21181e70c3606fc30a860707d208f41134e938c0e17e40d083e30c160f6c21986431d253a661f183ed046d3a5e2ab832d00253a5630385f903420f8c30583db00261b041b74e9380263a4636083749d1f042427c80c89d1b13dc27e83769d170eec1ba45078b5a141a744c1e305723a1674281be9d0f186431b471b8c361c6a742c61105393a0e22483fe9cb71a2c1dc8e5a8e371c6c7084e819c261c6e50e81c08b5f181473385410baa14a22b5c7170e3615ac2d78e668b2b14a42ca4e7f83a206e2275c717162e13ac38c4e7d864a395a73dc5470a9a131262cc54d18b106d60d981b50d75394e30d8e5283270644003819286ab0d5449b48ed9cf231ac4768d3c9cf31dac6a6856518d91dae2b0855f18e9159e3a8876b0acd39de1da83069ceb18840de40478736011c73a85fd02c939d6023853a9ce7000c0ca45b78b6e1c6a738c22f041139be1148e6d83da06f24cfc27d133d39ae1498e67018a04f2734c39702cd13ae2758df68bdf0c6c2f74da983ce125a3adc4d71b0119de18d875b0cee36a2390c60f0dbe1c82665c61709e637dc34184c50b9a1f542944cc3818e032c2d8816498b71a1414f45df8d161f9c170829d05461d9a2dfc5bf0bbd07a612881e903a93166061811698af191437e49ad84b626b23dec7bd19310956323835d04aa0842356c6ad1ccd22f645e8ccb18b2159466148bd917a158c2af8c56917b22f462d4e678d16131a6d6c46d1b593996323820c9cc7046c07b4e519c7239440bf4e618a2e03823b9c773026d0d2e2d2834b0a0d397e0bf89371cbe162c2d38e369cbf05fc49b81009cbb04dc72dc3bf0541396611682bd041e183c0e04e3383c238ca722c37b1c89395e345829c9cab16c40b14e33845238cc30781bc9c8b0c3c3634e3b86ba0da43954e338452092c1064e1f8d0a0b0c14e830b053d386634184c50c3a35ba6fbc683098d37560f38e109b7b079c32e81d480df0144250806f0e7936b62a085ea9adf35bc20547d58faa1ae26d0c55f0dc9361e1b883b9027135de5278461079210f26b7c40d149e131a533c40b081215045334d0d88c6102266fc5631b19022630b8088998b0b143bf4c6984361fc2618c1f5190529ce1a1828e8feb186c43b453785a6125a0ddc63f12b229cc29b82ed01b200b442182a3068606a43fa86230c2a06ec5f284891ab21e643408c70837709143f881cb0426075c0dd4c0384261fc25f7c077027d29ce3118a7319d12a66244838894e7188c4b78537035203641fa87f518e629cc6df825d09122a847208db11c6e12942b88af494e714dc06881c3005a0a8c70881f5001929760a986dc92ef0bb454c4537838614da295c6110a5523f63438a72844b190c11240a58c36029205fc731017d162632085888eb719143ad40b1891e02c21e5c63f079514de4bb88fd0a6e003c52e80d10019297606c8c4d09121e644638c9a91fb25dc29b800f11f9124e0a984930efd23f621280d901a2313464588fd001a122412e8e271b6238dc7208a5d041a04d4140823f009601f24bbc537001e0344006863f05da25dc244843d0aae2bcc5924b45899631cc60d877f17612c966e88ce895e707644eec2ed108620cc0fe81ca8a6f14dc4ee8ca10c7e126c2698cbd1176299665f88c9198127763238cbf0a2e0bc424d84cb09aa0f445fd45378a6e271431f89dd0002122421e85571ba22de24eec2ed14ca277428b8ce9153300b412281cb03561fc2532cbe50a2e27724e2c623193126160b481368a6f26144e285170a6d23960a981450f1204dc12d857b032914de068800d01b231cc47288a7005a210c26582a3065a051412d824f1642306c066853702aa0b72528c153026d271606c86471389288e19282d693ef188c5d84985800226145bc49ef8aae04fa1e8c0df07a20a324eec0d9138b126c26584d505da00b442184b901be0a8c196855701f203840658169027e2fca4dec5850f1126be0028b70935b093c16e49a784fa0e7411d499384ae05124c2c4891b62155c6e84941828225024c0c5571b1925c612b888a925725e464b4915851e23c6196897091cf12a42a1842281070cb404181b087a30a8c1e841258c2e374a06cc12511ce33a41a088f11a86158406c48f191e2239c674834101b2158c4bc8d5891e3) (q (ReplayFast.packedGroup 6 0x2834216842b025611dc01e807d040a024a454cdbf1419229e0d381a104060904216847700f921e62af8dd09033069c0d081a311aa21e401c881890e70184101485b9616211e72f8a768493085c124859b8402087c58944bf939626d44eb4249842e069c0d189e51306015a10bc0cf065a034c0bf82a30342068c09b82171b1226d412484bf108e166c3e889d2908f277c0d88221159d1c0e31f84388b370d1c3e889f8897f2a3c552834714d1092606789b50bf2180400981a10346034c09b858d02fe0a8c510821303622a5210bc5f90c020cb400981a10346033c06981370b1a2b341ed82171ca205140e98e38842f068c0d38051065a033c0d081a3026e085c1248a77065a034c009817f0546155c52b84bf068e29344fc81430252002451244bf87d20f8c1f683db146a12fc4ef412982d604a225fcacd0c0e17e4294898d09963602124caa714d60d1c55d4217865a034c56683db03863942069c0130bf206840d18601097d033e0d081a3042e368c10b8249019e397c52b8ae10f662cd2067c0d3042e2bc444285570b36033c3818df3146d1c0e2d781a3034a2ccc45340cf8e06068c0d280cf096d1c0e52b8dd11be6292a2cdca5715c61ecc59e42498492166c6c4829113c1166e6c48a5713c20bc44fa4249842e2bc42248e950855085e56e83db07c60dcc06985f90c02004c2c68e3707b60f8c1b985f90c02004c2c6814514ee295c120847700d2085c1a28dbf1449085e52b88431b7e095c50340d38c0e0fa40d183e30c020fb41ed837101a62b7412482d90a1a21cc2cd8703042e2b545368a3515a60d1442d4217834606947538217150a291c0a188b1108e02cc45442179d4e085c4698a28842f068c10b8a4d10b7050c26e88b08e07068c57e8ac114ea28ec1568ea7028622a22cdc59b1b12278a2cdc87301a6181c30082490a1a0f8c1f482d915ba0f6c1b887031b12166c4f84703834e068c51489cb149a28cc49480568b3727e44a789de84930f8c1ed83710342068c09b8add14ae0f8c1ed83710026155c1f483ed10b63a9c2cd828e842f295c00988430aae1ba40188d8d0e621c0c10b86eb14ae065c1018df507620b94124494f8686234e26e82ad129d034e1f183db06e206840d18137034e068c06988d3152201444ef4a919d4e2a444e98e9314e92a460d381a3152201444fc4a9194ae069c0d180310426015c517c7b313e9234e56c8e9313c1034e1f183db06e2004c2ab80d315d62af453883471b0628dc0188a2f04362a42069c0130aae295c1f483e307da0f6c069885b95aa29b41a28d8d108628240048aa881a73a9c0698a75006a0f8c1f6823b10b62a02069cea711a62c040698929842600c2469cea70026155c01a83e307da08ec42d866504362a7c6c180c11485216e22a821f1251034e52b81a1034a2be410f829111a6034c42d4ea786820d0c5454ea58c3a1a8252bcacd14ad3a8e12b8ab49d43086c0ff4e939d26362274fc8250271238630f88e09d3b068c0d28b329d371c0441d4e9989ae25b244dc03b11353a562ab88849d2703d46c84e918342068c09b4e5f8b0222126f4c40f02f929564b68138941b2b3453a8a0d1b1a29526f0c68906d20a826e6c3691c71365e0048dcc968b1904416491d8436080247fc61b1b4d228e53b8a3d028627922f2c63f105901760d381a1034601742f288ff123a00dc45148ff80b6017c47f4af5856620246c84acd801637324dcc80900ad22160d081a30271209e0d181a509e20322411c2ab0e111c1630386010e09005e00b80ba902311243f4480d966228fc3f48af680bb069c0d0881100ba203401e881900c2208a406c1a70342068c4068061101501760d081a30076017401c88789023204401c88849023069c0d18827007a2042452c5f90342068c30089b09013229400488089363161c09c4809914a002c52b8e99159a26d4452800b1362181c2fc85290c16122c00289bb141e2c8451e8b0b01f6145c40449b18c0e2294566800b0bf214a474c89b5042618044c68af50a1a18845628da7137226c257ac8a51d32378416181d11cad2b36452800b04263a741ed83e9060a3a6445289bf83ce0752468c48b0cd922964528007155a295c4df89b10c7a2b3434488d0959b29dc562884f15b926fe5628213137306840d187d3026d22965628a0f04261fc455648858342068c452805b110926c62fc83e30c020f6c4d849b7887e20924d8c3750b1a004a468ce9907c60fb430a823b0c4237a22d7c5f90342068c3008139026e0db42c340f58b5e084c21f80f50b7b069c0d283fb081e26c401940f587ea182c30080f515ea2a522d7c0f507ea182c3008af507c60fb42d7823e819f132c3df80ce8b5f26fc2d7842f01ea0fd4305860115ea10fc01a8e910b7a084c0d081a314ee04dc4e4832d11a116f61098e93023a084c4db85bd137224342fc8e5f040a2b322dec1b105460aa42de48d18aae191c54a8d9715ba12e446883ff11ea06c41518b449d232ab412b8acc8b370a8c2cd4acd8c8e05140a48670937f0fd4305860108d516be0d081a301ea004c09c820707ea182c3008af5042616bc4db8e91137e06c415182b10b7b166c4d945af8342068c09c8acd1b62004c7498e910b7a0f6c1f1801306e60cb45568a77141e2ca40058a570b5e337c58545bd80260fa41f1836905ae) (ReplayFast.packedGroup 6 0x10ac21f80df1012015c4f2844d1625037e594801314ae27247488add065a1bac421871d03be2ab204bc09700b6209c06f8a57147a03ec00089ba81bf004c748832d14ae2c140048aad114e037c1768ac513922b7204bc5f90c02161c442801394ae2b3430385f907c618041ed8529012e048c2c6801306e6181459088ed1ba22c2a091cb2100b6068c0d382b3012e295c53b8b290c462ab4004823d104e1d3458540979b2e025c02d81a3034e0acc5908a57047a209c58585171d3a12d204bc2171b1210fc6cb8a0f1642295c53b80970bf2181c5668529160a0ebc2158b0b0aae048c302828a84db0a8c6ed421780b6085c4138d970479085e10b84cb14ae2c845858a77160a145c259421784da004c19682170d120cc210bc21704da004c1f183db1b6e285a198ca5716420a2e3d98adc84db181c56685f90a52180470a423d94ee228c04b8a0e84470ebc41e89d4842f186402d419788562c120b6c05b104e16ba07ac2ad0b7d016e02d8af101ea182c3008d9108e902de07d80b6815f1a2c27982c50d7500f610d87a4807700e401e87fe806f069c0d181a5006e211401d87fa80b7016c5784097847a295a049c44d0f49016e52b83e307da025c01a80af02da016c0b5823b00b9016e049805b102a29da0b6c05b1676283a057c09300b620540ba8e371b2e155c2bf8477141e295c03483db07c60fa41f689891be628a44bc8704812f024c02d881514ae3a4c4e9809702ea38dc6cb855708ee01a44e3409791aa205456683e907c60fb41ed89210aae15fc04b89cf131637cc25f409793a6277c52b816b134a109456683e907c60fb41ed85570afe02bc4e781291b1a262c344832d066224dc15082a305c2205c0d781b11166036c18a81fd0a2214541458063012e0ffa057c9d313be295c0b58acd0aae273c6c68689065a24dc15082a305c206bc0d880db03fa004403140699b1a01a4196895080b702bc02d88a5012603f40b6805b07d2069c0d081a307c60fb41ed880900ae272c0cb898b1afa29520cbc1a30126068423e416d80b6024c07e88091152069c0d1805701260fa40d083e307da0f6c23e81370e0a0cb406089d91c5227b202dc05b11a6065a02dc8d300b503f60d081a308fa16ba02dcd9700b501760b68818806f068c0d280371091016e057809301fa016c5148217147e202402e8a3280b7024c05780fd044609b440483ef15962cbc10f81ff12c6016c40c43ef90120fbc567805d885210ac23b855700ba004c120832d04050fbe4af87bb09962674585426d901229b453c842908ee2a0402e8249843e1e9a111ca57012602bc10b822300260cb41b48a710f662a22111c82514f1085e0d081a31bcd03f60d081a31406379c50980fd141100de0d381a510ba00dc40140fd8856155c50d8013043e1f4a057c093015e03f46cb821704921124111826d13fa1fa443f8a1e84db112452b81a1034605ac44181431486197c4a98a408493295c51f8a13028608f60b581271d2e04a2111c223140a27f45098d731435088e52b81a1034605ac0b688830f4a050c4d985bd1459065e74e83fe82df1d14019416d834e06840d1816d110600dc40e416d834e06840d1803d0076202a07ec0af0342068c404823d01fa03040b68acb159e2a3c224822107de10aa0b6c0c10342068c0b684490f56155c2b083ef061a086c54e416d834606945978a9b0f9232cc3e840fd9012068c07e816d147e2cbc0a18455043e22620b6c11d0342068c1f183db08921eac2ab83ef0026086c10f836f11c22a7a07ec80914ae06840cb81a3034a26a45658a33159e11240a187c91132220c020884909b2136c214826d044605bc0b6849101f908f640480af0c0e180410b850d047a181c300850d034e068c51f8b31101a050c26e889b102508f608e83e307b611243d585570ac2004c1b78e6714821fa459c421790aa02bc26587c907fe112459740af87d2069c0d183e307da0f6c0578217101222a402b89e7040208f44ec821d13d908f61018241034e068c02b8093034208f44e3807d08ee24cc4f6423d823a295c30383e30c020f6c6c685570ac218f4009823d13d1085e0498d97015e295c74989c71b1a155c0098369145e2782057c093015e085c6c489db0c4627d210bc8a9019f0cb44b840af865a004c2ab81a7034607ec404805713ce10ac22389ec8127085c124809310de033c42388a91d26295c0d381a113f2279c2b28d8d138e19ec23b80ae91ab2cec4e340cf90de092406788d5139236244ef48d590de229404948a9834e068c4dc89de914b3a4c4e9486f8bf2180442388a50b1a024c067886f14f22a2c224842b0abe22a453e486f908e22940678093034217e4300858d14ae069446988d51152222459f856110dd23560678093108e22942fc86010b1a234c59b88d5165a399c26587c9165d235652b81a1034a158c437c4b91202035443748d38892115459748b18aca3632452c0cf0492211c45289c91596024c22488a90aae092442380cf13922b2c3d580929153251c73348478492033c42389c91589211e59d88a90bf218041248a6d02ea211c2c548a98492085c52b83e307b622a41ba8a091302004a454ca57042e05d42ab8d8d141d024e1248217019e2b044e48d8913c6024c0ba8557139222a2049ca75160217e40d381a10c022bdc2c685650026)))) (q (q (ReplayFast.packedGroup 6 0x170c3978e1a900f0efc02b40118022201c41b4011802a00444364a139812302c2698c0494232fdc61082ab18110fb65da821d171d069e0d385cd08ce0fb2507c61b116d283622e805a9243190c4ff8d0d1b0a127c49049a193420b044948e0e9413186428a4a0782a6031a502c621058224a414e4a038e0223e24fec0511c96014a377c17d094611c225dc6830dde12ea4fcc3d707be0aec1b848ab8bfa22aa4fac483087101ee2ee807b0b5127c6343851493db176438649e98816279e30884c493cb160404849e388ba0fa24f0c8450871277e2d6805a80e7128403949db858a35b24ecca630475275e3a281d493a7189c16b49bb9b8a26ea47cc16b11f1273e6e581bc939717342c649c9876a0efc09b49c78c160f0c09b49bb85ba0b3402b49b9847a39fa4dac2c11ba926ce1178472935b157c01d49ab83de06f2182c30507aa0b624d4cce119c6317c673875919a9269617b8e8893170ae4014498985e239824b8c08100c92406344890092070be415d829a86ef0e341bb4495892a240a4a9c5cf093a016a4a8c22915da015a4a7c54f0db1250e1608e8492530ed40e081bf063a048a491c6430f352486321828b080215e421d491b87aa0f84131490588aa087c32b490186d2238614f88e10541007631081c1037a0a8c0eb8767003a132c6f4431189e23674309861108760c4420543c789ce0f1a35cc5d90bba381a188c401098e130c309831086571a1430e86b902f2032c14e832b01d2009a039c0730b2d238618d814514422ba4014430386360c0c1ea82d691b30bf41ae829a91ab112c0df81c104fa015a469ca8307de2ad2454c081089a258a453c08100311b3636680ca914b04e4386813c9147054c3bf80050d890f161e28668913703c409f485d841e08341b0835710b922661f083e705ad221621f881491071614558487399260aac6a448498c22160442484c890df026c028485d8496015a42dc467127521562b6894290a713cc4ce484b82c20322362c6c501912126308860f0b02211e1f184c68a8f151c064484582a601ba41ec57f098d209e2e78523080e103424f8611091613142b480a6903b18141f18e6680bb0a8414d861300ba083a40cc29f1bfe00a2409c6891c6a0e041d5480d81ca0652405c4ab004602a2404c0ef0f8507e619481f888ff001c2a940b1891e02c46c9847e90071c5c1ce8ad0878b0f1439547ff89d2103427487fb8c22131a3e9c21f03611e9e7278a0b04711dce1c7805706c608ea3b4c68309e6131239fc4191bc51cb6001814a8e3b34dc1a18cd4880b1864202471b8c7e07922a9c32b0aa636e2386c3b90329009e0138dba8e0b038c0a546bb8b5a128c02d4039894e00e235ac55306561b6233bc6770c1a33941108b968cef32545c6821f1915183610e821b1759182e1c683b700ad181e14784b70d2a1ba204ac799141616141b680948c0310e404b843a8bf318fc2f7c46301a917ae27185511cf6184420543c989de0f222dfc62316d512ee25d86ba8b7b303460a8bf1180e03645f9414d87d2102a046c08d029916be66982ab19f90f4e60f82a91a35022e1e9808b0299166e196813c8adf0cb437d453b87c20f9c16c4113864a044a28ac4f107e514161b382a089eb0d5c3b944db893a136620a8408897f131438684c889670f7c1918cc287e70fcc2624491879615bc02d40138026387a1f9c0131add0fbe00989ac87db004c53343e980263a321f1c0131b590f6e00985ea8793004c70c4381802619da1bbc0130bdd0cc60098e808623004c6bb430b80261c6a16ec013120908960098224856f004c1c0428b802613d2081c013020509360098a10847b004c5a04217802609320d3c013149d0696009830a8347004c58441a180261cfa0cbc013147105b60098aa28247004c50e40fd80262a8207ac01315c9035e0098abe81ab004c55c4029802600a2069c0130d6902ce0098504814f004c1e440978026183202ec01307e5016e009837680af004c16e403b89a612da01cc04b1c5d00de053853b1245004e00981a1034604e42ab801300b6069c0d081a301662b744e48ac5006e0acc4f28137065a166a01bc097160a295c01d85150a2201744d58013023a069c0d181a5032e2024216843f00ae12344f28037062200e43ff403b812e01742878013023a016c0d381a3034a2c2c42d8827160a28f4215843f01662b744e4898d1012132c02b80b900762792059c05b012e03540698a3d0a1e035c58584d716321874059805d002617e40d18601034a03d415180b50552212c54a8587038203f440440f580260a3c1968e9081af28f4143805b14ae2b341f481a107c60f6c0d282b716320b6418280f481ab025c0698a3d00ba143c02d8769096e2c6415b8b0a81a7016c0d181a5104e2c2c42980c88167025c52b8013023a216c28b8b2080bb025c009811d14ae068c0d280d700ba272456e80d310b60a3415184b7099602cc39640d3812e295c02e801313922b7406b8b0502da28f43ed8b191b4a016c30e840d1236132c25b8b0a80bb016c0d381a315ea025c5628a5701aa0f8c1f689e500ba08ec0098e5f03422c4c10f820111b20cb42c280d280bb295c04b80d510122c146d2805c812f004c08e80970972216a04bc097002606840d184b908fa2c2a06fc8730859025e2fc81a70346182c04b8b050916) (ReplayFast.packedGroup 6 0x3174632476b80162d02277cc5b09de31cc6358b410016309c28b876b097113be62d8785168213bc6268c6d171e132c278800b000a31c45ad8c2717e6313e158876689df316c3c28b4118da13bc5c74785989e31ac63387850ed635d46374cd38016309a3c2cb4118b631ac637844708523a8c23b82130f0a09a262dcc7318d6316c62f4cb384261e925c7c00b171d317661387f90f65316e2138c6e989f31b46338c4f189a2d046398c6b18ba31bc0058c5b18c71a0c4a64c5d98d6002c5c784cb12be31ba62dcc6518e221c46134c598d0605da627cc6d18ce1a1c635894d18dd30862af8e2b0996369470e4c1f8632015a1d3c32d074d302e6d283f08e430c6439086e300ad30261558bf7835e071c146436986d237825dbc21d10652ed63118c4e971f399c515898c84170cb4109820a8b7719542dd80b087032f140008b5a86d31a241b48381053d2dae22383ff0856132c2ab8e6696930a8c3844b4198e6188c62a4b3f888e2bea59ec4cb07a12ce610e87f091b30b1406548d58582236446a4b3787be370259ac7c11ba92cce1608a7e91cf079c31988e7044d2cc64d289bf0ffa11ca20fc41f0cfa18e253fce57125205fa4efc61f10f5106e1638a7e882f106c20b46eb893a277a2e1c2a914e50ec61a1855f0ea623d4101842b0dd60ec424685c2965f0f641f08370965b0e341b84b2998e635642b18d4a822b39ec08a4b21810200fa039c0731c6d096612c81e48b6f12042db40a793ce13c40538406890f0e5416f83e7047d120e241848693cf13c44f3840c8a8715242a1898c96330ab453947ff8ad21ffa589ce37012e05d2585c63f087210ec2408a6a9613184c3364b058c1e1022580c62113d527a627889e895fb169c2d684c295f3016c2a2854b1bf9064603e80071cb6064238cc68b11c1165e25385968733138c5354147828e1c641cc8dda95ef305c60e870118311fe657b8ccf0ff2317a57bcaf715ca0d1c68c4af798ca0d0c63a4af58a762bc61ca823a95db184c21e4aeb89e2130a42bcddb1506215a572c345068233aa571c2810c711e4613e879095c3029c68641238d16238418e835106ba048c0b64add80b6186456e47fb89d21fec56ec4e90f951abe35780cc882f105c02d4a0d98722f4c0b58c649243187449045c988c2283208bc5c91cfa045a56cc34719bd2b560de8a6315752b4e150838d05392b463088636959f188c6914a6b8aea29aa3bdc77b159e0d1c1a18c62959f379462e4acd81f6036a565c43f0f6d2b163118c22958314cc3364abf8c462eea55ec2a90fa12aee706823b050219b20f0c1e103c6015a16ec1e103c6187c16e82cf859e015a55cc4470cad23d61a188f50ea52ac662284d318812ab61628c5a8a0f102c283840895530d7402b4aa7837a084c3b747518c7e0222395c60f0cd639042ed872a8e230a0433546fb93ee2e4a369c623176d04be30888b3025e363234dc54b131915ae0628a86879b1a2431e86fa86ab15ac1cc835486570b141954385857e3922189c73308822d243a88def1c8e0e1436983cd06261c4434e43858d361a5c1c287108e671cc43998696954b086c41948198c22183c3718818954718444a64aa18a2e1e3a54fc3230c152a761188a5292d7012c4b54a9b873a393a54ac32500512a4600f8a8f863e36e218ec31d0646395a545c09116761224713825d12622ad4544c03900f92a16308831f064a0a72540c61f1c7d29f66d2805094f3186c64a4981828a36c41968980890f121c02d4a7782d603ec06e4a7588c62cea2dbc48500b50e7e1cf85b694e3118c40a424b9876266469a4083810635ea08dc24b0db9044e310811b02260b1c6dd840a94db0f9c1ef823f07051b1636280cc94d715a402d4a698cfe18ca533c27704f61c7a52bc6370952108a51bc4f11bc5271e1ec89c68fab13e43ea434d869a395a4a8c68f146d1f162c187c4860b0c6c18247bd845a25421c5c0d10f7902361c5808c8657140419544918af2124252ac35f1cb90cc631083308e5f1cbc4a94a4f8b020c42406c3bf101920f6343883c89b7186426d41a585a60692526c3511cb1254e2d389528d77152435d43198c820c62513c009144d292e02b823d03de39d21a6c003000e26340798e6284cb08740d681b1040207fc187826505560abc1d2834c948f191c4ff4a43844220ca520c44d138128fe00085228093012423a4a3d8c4633a22eac5d50bae19c251dc3e102c528e61a082028a8f15042a34a379426135c26e8d06862f200468a83171919219e24487988b4708746a8427187aa207a046c2710b460232402cc33197e145c65c480190020aa41558c189003219c5fa436f876e246c1b7451b8a361d3a3fec3b7005119e613d805680c319e440287fd00c2200251ac21f0f4928ce278868b07e528be2bb805a945b1074418893d03ea030c0194a2b8b9a14a42fd858c9453190418d82930dbe0fbc10843b39b9a0e041d9481986ce1c1c40c820e944b05541a981368d8b1b1426249878b0626743c6836b0c7a261a50fc033064a31620f6c057047a07b40dc4a1d88922bea15ac46900b60ad42a5873e94370d9c14d485d87be08c442e4a1782a6013a2a7c4a30a9e108a436c20f0dee16cc3d847c586da282c09f80750f8920de02283ff0282385a049c22101251f161e18a2a8e5f17cc2fd87c48b87)) (q (ReplayFast.packedGroup 6 0x1a1c5048b710c462e044a68b6e987b1adc3d081a1187a31e4343863d11f620b4400870919a32db44a68b7498f3304c5b881d9138623ec6a04c3d8f4224b40d087a10d6e30f463c81a10f421adc6c48c3d98262dc468781d91b4e270c3fb46b78f422fbc66886b70c461a1c0018c3d129a1a1c5048d34987b1a1c5048c3d0d0e17dc41483ad189530f654c8ce48d6f33445f787a10d6e19140018c3c989730ec4a68c42987b1a1c3118c3d075a22ec6aa4c3d905a312c4a68c3c8d6f000c6c783ad11f61ada6c7cc3517e21de46214cd197de1e840d08003187e0eb43fb88b6980330046838cf280d3155c0344bef8f4224b43d081a117de33446c4c687076634146b1c94d1a2533465f78c798d0e35dc4a68b3919a92fbe5f783b31a1d2fbe67082450f5234fa5dbc74101912ed61f78ddd00ad2dfe3118b7896fb188c5be4861887e21825a7c22b00ad1e863d08b4f17bd1e865a787a116fe191445d86230c8a348c0418d6296ff338c54c8d108f430da43d088da872708741c94b4f83422d3c30c8223120d2d3e48386231aa2197c69a4a998682363a545c6191b4d251e3118d5c9283158471048e980062dfa433c2210f9b1f243e681b109962502208c70908211bc61548bf68d5f11243db41a1844a068219bc6190832343217ac0010df9068619b8c930de2219c112833717be0cdc17a81a118da1abc3d0cb391a8d1abe44188da83430cdc3788799102a16140d08bdf066e1bc42c28799102a068436983370de22a6c63485850f3220540d085db0d5d1bc619b82f5044a31b219bc9c5066e219c3788337102a118c2c285db128e1e845458d0518760bb414887af11d12a2e44185db176e06ec5e08b3918851e863788337110620542318cd5128e0cdc2ed86f111061e824a3c6f1128e0cda2aac3fb07fe103c2658554928f220c40a8463087e16144a38a8b17b22ce46984a8b8c8622ec57d86b6928f33543db8bff02a604e407189470e15220e40a8883009a0f7219bc33719a22ed219bc6f115160cda04bc0971a192a2e53a89398c8635f219bccd118ce24e4668864309120cdc6db493999a224e45e282450c461ea463c49399b8a319a378c6f113891bf60038a8a8de31bc443386fc908316143cc836b17dd1e8661a81bb199d1bc637e8cd10f42334437e86f118bd1e860008dcc8bb716143cc86431b46176a37ec6fd19a22a6454d87a10cee2e5c3f88b828f43205454d843f0cee2104001893918d22f0417687a111f62f8a49ccc3505da1e846f34841908231a442cc833169d21065e687a516c51bf632186fd0f32161442085db153619dc49c48419b462a6c0018dad199d1bf637e8cd10c86210463246fd90b237946c445db8d120dac6f485db0df937a671a836b0f8604fa6f2c8150f3212742c28de5114a16d423a4de5893a17c423a4d8999a22a663118c7290b3334442c8c6715362e9c40a8cd5043610fc5ec87a51b11216642c800315322d2c30688329533086c419864312b223ec5bb485990b2379454d8003050e190c5b18a991bcf23ec6734de599a237140018dcd97122a945ad4dc598be36fe4b78db791f631c26cbcd6d17e521660018cd11b2e21646d18dad96d22a945cf485997122d6c0ec885918dd365e6688d971b46333c54dca0b15360f726d1c5851c6a0dac077813e9b2f317c4808c6495372a6c04a4d93991e03646164d91829219aa668c2f513891abe47d8cd08963132c25886ae94771cf451d80a89adb135424d4c2591f63092683c2a905dd2f463118bd09737188c5cd49618bae25822acc559036133466688cfb082633e262ec4cb1ccd1566151883685eb317417a85590de2190c6838d7d12b235ca683c643117635ba54cc7090556256468246b79a9e339c10e8d908ab30bd432188bb18ba156435b86431b262a646cb8d6d055619343848d069b2f29d46824a998c862a646c9c959176e35b46bec46313fe10ec30c809708112ede6898ccf043a24e22accc5d0c8622ec4208559000215746be8489066e33543e7c21d1a6115766a78ce7176e2dda2accd6f12b23354698821d0ab90bd62ac89010c8622ec62e82f50de3190c37842f59aee35bc17a82ab0f9e27da17ac11d173e08844198b6900060bd26c8cce70fe22f8a2acc6431176317433b85591afa1adc54c88331b2200046834d919a0a333c6898b69167602443eb883108ba15e41f48c069533134c54c4d7d8c8622ec42088331afa00045b64d7d906625646be45598c8622ec2ac86b7107e24e666787f117a51ade49c8d148ab3190c45d88411ade15642aeccd50fe22f622acc83303861bec269878f096e0ffc4e887330aba156422884550a622c4435b49399aaa24e46734d8980062db26bec00116ed35de3118d509ae7188c69a4d6f8c4635526b6cd310c963352683cb750c962d8a67ec2ed18750bd668b8a0d05e9334e15587ce98bb08945a0c6231a9529661c38d12926f097455a478584360e4e10081b1065a0a8c49b40af815e0c345568393162d1dae10d878089df1dac2778b4118e6002c12b864104220cb43d98c268e572964395476b98ca2d043b58c6b0f0a31cc73c8c6d1ba2334a3c2c78509de1a2c5a243218db20c84193829c98b719144164b8f91e235ea3b5cc4d0f0a13bc3b586450f3631c4041c2ab01051dae1b48c6489df31cc62d84ef0ed6) (q (ReplayFast.packedGroup 6 0x15ae1cb856a8ec709e454f40bd835202f224ac64510d9067e0cf84948117066c04542b588ce0ad239dc2f10f5d1b1e16f839514a5196640c86148c771a2c417453d8ada14f473345bf81be04b22d8c6250d8d157610d883e8ab3055c39d453d8b622292220c3471161104e2fa862a83b317c40ad856d1149071e1658026817b071c20987ef017905ee509895109aa348205ec413038e05ec05e8441000e214c0008a3d0a7a2bcc0ec453d96ee0aac016800716b111060bd841306aa02f4429811d0db6333c68a8adb15be099468940bd82f624b405e41d99046311205ec441147a06840e3841302f60d540ec8001017a30346838d34817b104c4ce84cb023a1d8c1548e83017911060bd841306aa34140e3841303420d540ec899d0996257c68941d9800214f444a417b838e05ec51e800700022dfc0ec862313ba311a0bdc17b0c32369c479417b8826196422085590aba35cc0bd8ce3106608746a3417b882605ec33b88328abb2db45b98b63038a2fdc155817b11f62d322acc6590aba104c5b685591a091576220865916821574209855911e515762ae84130b7e1e341628b77167e2dd22aec1a116f9110632c84410aba18ec54c81d9050e06bc47d8a108c771bc45aa455d888219642098b7319c607640d78833054608743c68d1e88831964220855d0c762a64606463b838e2d44154802d000e2d5a2aec6590882104c5b681d90aba15644e188fb1a1115765fe8c050d1220bc60744418cb211042ae863b0de21d8e5a98833043a305a31dc4130c761d8c3dd8d128ec7135408e878d0f0a0a8c05e463b96a61564603455d8aba1bc45ff455d8cb2104c5b18ccf0ab32d243c644418cb20684220853d96e22a64609444188260684687878d05461c245b8417b97ee0a8c0bd44118afa062c09c414f899618ea05ec1b107fe0864222844107fa02ec05e853d029e1d8c20844138ab224b420945598cb206842778559038e104c2ae83690c8a097447d820d042620cc5b4883f16ed15762ae8cd511d234141c388fb1a6523a634387b48abb22dc47d88e912922a8c52c855c92932a8c67248e996d635da209c4131681230e4178d468c1311244a487aa8ab3156432c81a109de071c46186450c11230e67083411c5234fa2acc1a10ab20da46874559834233844748d0e882715640d084ef11f6230c2098ce90c8a24260418d6e8827104c6b748c38682230c51c460996e2097430488328ab324240d08559130f07ec4c38d0e92131564484863d0d1220b43da4909834213bc4748689105e1d644148da691d31a243dcc82f1a7d1ed64178d308cb300040e34559834213bc2ac87b50ac21ee432c48bb8eb234523dcc7b506d215845928c348f6b22541b488928cb330e46e88d168ab3001c0e3c3eb0cb215640e345af9a9627c460d43ed9a8e282460b43d38d0e28221e6cc4700062de20e3c1c70cb2188c30c8ce90c8a020c48441c59d42071472141c7838e0faa177c36d1432282a0e3c7b5034216bc27782ef0cb2071c1e983cd1a5e0f74505836d0c8a22ec6fc8c1087a733540e3c2ef0cb206842d784ef07a6071c0d085af09de0f7410983cd05de282c1b686450cb2020c0d8883305460aa431183ed18461dfc3c48a51099615f44af88e90b510fb60d882a905460fb461241c7838e2fdc15587b919c6214c67341c797ee0a8c3dc817b82a60fb43bf832d09960a441ff81c7087e05ec0d647b991f61ee2387c1530b06263c23e878901e227b21e9c1a10b5e13bc1778659112619141b68a0b07ba047c387853905460f4c3c48a51140e15f41e185a9020e015a1e9c2ab050e04941e948bb8f1229441f68557078612dc54a880f89961c2a1f6c77f12e61e22177c6590ab2196417782a9034216bc27783ed11762e6a1f6c1a10b5e13bc177865905520fb44078b6693df05a44f74b6799aa2d963228df8901f11240d883ff0426088426584d507ba267467b43ed8cb20bbc15481a10b5e13bc4078c6907da06c245dc53907b9203e15480ad0362084c1ee8c0085df19642ac82ee8f6b19642acc2450fe2080c5fb81ab0512072a177c2ef13ed0f361b68583079a263a177c8eb0cb206842d784ef0db6241c04682ef07ba084c3118d3507a311242ac42ef85de3362046c44d0442195c0d8804505560232177c1a1120e11241ff84cb05de076404087090032010415180f9101d0bbe0d085af09de11241ff84cb133a0bbc5b2863d09a622ec5b342ef834216bc277844907fe132c4ce86590ab2088467b83ff09960bbc17687b507a10bbe17781af0546032c0828c3485df06ac00182ef186d2e0634f813e94331e2450c8a5096df0db4505878914a215f41e18e72943315f42d44a1594a215f43e149879a26333c44dc4271a2d0c4e22283128cb3196447947c5842607fa32ccb810d1218f444d81a10b5e13bc1aa86db0f8a196450c8a1517d205dc1328bea8cb31a2431e882d0c462fb45ed844702ee19641ff489b8f8a09143d48d768f8b06842d784ef102628f21e6c89b0f890d562c1898706d60d541e645af8b5e0faa54cc2a90e111e865df8a0917b112ee18687690c2e2ab416284ba8d6f188c5ea45af97de30f435b87a10d0e06845048b6f0c462e0454c85af0c8a17dc0bb8709055620a44a68d3a8b5f0a1c34388fb0e120aac2d7894d19b52e060d0890696df) (ReplayFast.packedGroup 6 0x10c66780850086333c54d8d15001630e45068d170a2e265c6e887ad01ba132c2ab8c0701f203240ba85b508c60582034cbaf16ee1fac6a740438086322c1758c8f069e32440348c9306ff1a1c1bec8b7129a29e21a7c2251536324c6078c4c85d701a4649820b8d0e316a034c0691922002c6168257141631342b081519ba23262034cbc7044a2a6c6498c4d001630b40b589891931010e021806917fe002c61a873b19d1033e0418bae80d301a402186450f360c5c48a408d89ae1d72034c645008601a406782250c8a02346b68083041502361128a9b011901a6021864500d2033e6fc8c0c80d3010c5b28c1300d2363c047c11d011b002c2de40698d0e253460b404380d2023402183d319c62e5c04784cd19cd023e0058c35011e24e4670408f85562b1c56186db051a35ec0d881af05d60b941be826b1c0618643b28223069d01a6046804307a6002c047806917be2e0c5f182ef0c3a24845e2822317b901a60678a9b00d202145d740699242291c2318c71188a11dc0348174824b14d45d540cf8c8a0fd40568125019e14d417784ef13aa1e0c2b0852f07a204a46c6859d06fe054229acb87164a2ec2092c64512ad023e3228082811b02341e98124811b191402183d3011e001404680830a6a02145f145358c8a020c00580cf153602146388b77188a353c0b587eb10d225c2067cc3f164a350a046c04307a6023c32280ad0db6020c067808d17c1033e00584251b1e19141e88561019e36321e8c79b1889023e5ef800516e6023c69e8d4704421e940d8843f10e6187444a408f8126351a021c3d30086023c092c12519c50a9e2c28799027217744524125801630d45928ce8811f0494153800b011e30ea153c2a701b2363c54d8dbe854f0a9c4b7800b12f23112153c00b187e2e1c1778c270cbe310a092c645010604946a4404380860f4c66a8bcd19c600145b182a719c2190c4bc895919cd0a9e0498ce480870f4c02182a68083132c06680cb028203e402083f700350a9e15383d117b234b454d800518ce2db40b5808112e2018c23b824113010f4600283d117be2f7406c8a9b17890f4632283d11536020c10580d912f231c21e8cd3d16e2036404084ef14160f741b682410426018c4c2803e854f19141538d2d010625e469942a7854e2f7c5ee896f067325e45f142a7800a3a8c109800b16b21e9422a8c42841725e46a4404387a622440218d2f011f2c9469a4043884a010c5ef80d91b1d010e22484250c8a02b402184ef07ba084c1e8404387f60ffc29a80d902d62c346a582f10fca1ecc12b820b01b60a9c19c81ab011e010a448c891084a36246c7ca4909dd36266c48bdf0cbe2f826c4c00b0892310c3f5888b800a2d623fbc00b17810f4e1e9888b044a19140418d410fee374a56ec00b187d26be69f822108aa1e944d7488b844a33821e9c68707a628240058c35187618f46c488b687a70f4c45b863d0d0e2b7412b888b065a36243d98d349b132a8c041882895bb33544a68ce49283099c56e408d9282023269dc0990e3d347e61f8c47084e310a684c21d0cad13862138d46890715e4241415182a213821c8c3911b81341e1a1891c99ef00145b14cdb8316161a66cc371071a2cda63ccd410abe355a50cca190c69315e66a8c3d9a6e0e8c6984c379a223534612cce30746351a1bcc13f06f204e2611ce551ccd27be28b80e113de37424c2c1411309303e0058d929257190c4ac892a97b72054231867680cf05d46d8843f08c611dc5c687a517b6019a602c00b1859300634583670a0a0eac7358a510aee2022363c367075637fc36349d389e2274c6bc4bfd93fa05d25f7c06d142d27d622f89f489b3119c26c489d89e21ffc18888270aea291c44e4bed887e186444a4beb8e0e393c70546598d0a196224ac4950d02315a5f4c5fb0be6161a5edc2410426399254dc88315352f5671b8db10af61722537ce6714de18125bec3e309912d9e2c081531be204e435c80f1056e09622ecc5f31149039e07385290bb204e25abca1700d629424e9c70b064a274a5aac3430fb1120e2418dae96a71874341851496a328dc13384150ffe016c535851f15d5284650882a0960b118c0a9884505661cf44ff84ab16092d363458e7b09ce0aec065489d9c6e212c2f585c88977180420440af897602ba234c46911392d2621f803c88b3135c22c87ac967b119c1f44b2585e2145c59e84b49627157c3d54af389aa2d1a569c6231acd25264d282fb12912ae62b28e20953f08740184a9984260072548c4dd189d15ae2b5899e94cf1a5c36185de94b30b1c02b4a398b022072105c1ad04160a4250cc94f0c65284e1db866e94230a7456982df07ae0dd24f8c61b166527b625089fc93bb24ec3498a16933f06fc4cf81c0938f0b1c708496389e61dfa4a8c701157125267198057057a0d440bf469f86ce09340e78a4d0d3d23a6345860880bf1e1c22685ff00be258a473c621116d1946380844d0ca109b61a18201051e084c136485786861e5230bc00511cd16863108856833f16840cf453d8be214f22acc5fb0ab105ee1fa817a815f185c057489596261022139c3e114cd077613981dc8b670f5c4e344b3865212ca0a3c5b3028d01262da804884b3160412c47ff88c21ffa436c647103921060748a908eeb15443ba47858c3637b22edc8410bb5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b40208043005e14d404782e501be33940498b9700160ec466a844712be10ac26585571146130a172c04301da010418481c316c6002c17240df808600bc0768041061214d43fc84ef0aca22c409680df0677002c61a4309811e33ac0058d53043a06c415182ab1996355a047c08f0a4a070c154800b036206bc146826b061235fc3ef8343065e0cec5638c350e961cec3b043e58d0613cc36243b182a60f244e940ed800a0f940208c2507ca010c017804109a214d42af842d097238ac215852f0b32164c1a183b101da2c422c9ce2b0abe10ac2cc84b90a5e10b423d847903862b0c5638bff0eaa002c61a8b250ebd0f96021802f008213441f24535838635145818b0719c20d0c1008203042a0864123828f054a1d2c0058761119230fa268c5350b2613442e18ce289a30aa42af828d036206bc216830904d611e423d8d7f1c561f7c1a1832f0676133c2688ac70da1164e6a68b7b0016312443a8d588a6b35142e18ce08083190412b8ea30b260842017c02f00820f4e31f8c58819f1604034c68316fa37da020c00500d200bc0208043019e0f4c1f28525184a070c005853505cb0d0c1008203043a086410a82470dce37d45888c4305ca0bc42d84535986a22b462f81530a6a0a8c6e083e707be08dc52e45358fca33a2292cbff0746305a1f2cd4d183a002c6248b251ab10f4e61b8c570733135431f849a819f18742318d0d0c7e1802047cd5319d61de460e4069800a010c020826500d20e64067826507a6191c00583e502a6046c29c82a3140e1dfc6e08111011d0f9600582571d4616240a2832d06e60a3c1eb8aef0546077c6e084850e82057c47143d3801630ec69a88f10f65033e0678c15144e3a8c0058bf1024a155c6e88c1a824b04940ba43998552095c450828e819f191c6338d9718d9023e2658389108a1bac3978afe80d301a429a808f068a002c25882a308b2310445c8d4a80d3353469b80d900163122017c043008201a41cc802f019e0f941e9852518ae16042d18b6702a616f609c86b91149168e6bd834319ca366c5ff43e587ca09662318581109209643fd8ae11bf500be002802e8a4b149462f43378e6a126a017c043008201a41cc8337019e0f4c1f28043005e054c005849914ba141e11b86d5166d12661f388991b8100be1558c57186e00bc1d484d31af60cb41a18ce517fe1c043ab89550aae04c6098813c866f001406783e5160a0cdc30c85071b0a10542348e0887cb317c1d18c6e87a7353c1d18ce6873301a40218ae5010a192c6bd8ce680d3010c02080cf00d20e6419c8b8f18e10ce632383388733191c041800b188a22e46aa40698086010413280cf00d2001402182650c8e200c1cc8d4918da21cc6a3870107ca34bc6a48c15005e0ea426e89548733010c132864710060e64155896f18ce34c438083d307cb054c29c811a87a700bc1d483e518190e663238c711a6635b460c8153023614e41518a070efe153424c411b82363992034c3450c8e0f4c04184b11a92126c1518069100109963238463148e099421d81e5104e22744f6839884cb191c2318a47000a099421d806f0266264a132c64708c6291c002843b00de173c5a140cf9aae168c0678ceb16562c9c1328d528b47033c5728d7a867307942c08a271d4604960268138819f0aac2584041800a01040678d0700162e1c4648bb0819f0ce45cb8647019e31643238df9170a002c09240cf8c8e033a2cec6470b0238940f28475144e16d409c43398b3a2d8c19c8cd50fda339219cc33919ce339433b87eb036210fc15482d517fd167612b8ea3028a164e109832d0522164c0d64041800a010c5d98b7b008233ac10d87a5087e1f4455e82ab183a355c16a8d3708aa354a020c64716f62ecc0418d5718b2353404084b11bf20a8c60e859d008234da2cec2d5087e1fac6a94535855212c645a81b08083010424d4459968e01a625886aa808701a4646804300d211646828d130a6a16744bc8d150c8625622cec2251a211166034804308b2261a29ac89b1a1d1166034800516d218645e986431afa2e7c68983d18fd60bae21f84ba80d323ec17583d119261a1c0348c91192a24b44a68c8e87a30bac64c83d1164a30121e8cc9717ea200422c42eb91f6010c03483d10016347c17582ab10e2168c0d843d39af634ca1e8cd41001630fc4388d42869f11246984339855619dc0d842eb9aaa109c6a74069808601a45e383390c8615745c1822517be0bac4ac8bd885d7118c5f088150c962f12034c04300d225e43218c97044a324c1758959191d0bae49c82eb044a324a175c2eb1256323a175cb8d03f600145ae834f05d631321a7cb8d06821f6464a42eb902a2f6c1a7406992f201a4021822510e6205c6a3406992f20014021864300d20bac1e883d3055625643e781b087a7190c6998c710936161426587350efe226439b43d18c860f4415587d112b22e9a1e8cb7718e22ebc5a48814869f10fc3d242eb86820e1c6aa87b30417002c62240698c8635f4306820b107e31c444280688417192c41f8d4e810b35ec6a740438086333c0428d05041634441128d0f0d0e358a105cd050416343c175865f1a25082e682864512f2256468a40858086333c042820b1a2105860028b68810b010c667808502c20bae5248c6482c3343c2b080dd9a2e37440058c38810b) (ReplayFast.packedGroup 6 0x32c39f8a8f0535049600b8bdf15162f9c5f282570c82002c3838bc10e9a2f12076c19703fe34bc6a6801701da338c6a3821d006231b40928d49055f1a144174125802e03b46718d47043a002c0028b730e0238b460a81251a7a024c5d58153048e0bec17b8dc1052629443c482698ba60652123c01703d2297411b838f072a0a6a092c6190c7e04920ffc197002e07fc69b800b1a6a30ec28b800516da09a466a824718ce37442ab855f1a5a18fc21d843d011210fc2428d33007a22943d68ba702a63032134c2570c821c1c1088c67065a337a0ffc00b03fd099611184ee83ff186400b81ff01da09a41578265188e310c61f821d0abe12e43c086c90d0a36843808c4484cb18640e1826516462c7c6a186250abe297c3a98e2b085611ec23c85110b321d3a132c5171ba2265c3a984cb1a7e099420642af9ab2312428b84b50996103421f8d53043a20bc68481b10d0a1a546ab426984d233aa076c2570c822d142c4821106ba0a640f480ec83ff186400280170c7e35f43508089055e19dc17282eb03fe31146218701024907fe0e1824703620804151832d067a0ccc0ff81ad0536090c18782e103320c244f78b230b610c266378b5b07a22e22175cb7b17660f446a942e59afa18646748c3516c633945cb85170fd612d421f84cb0c021012157c2570b123a8c0a2823f053207a2134cce919c221e461a4265843a080421f86e11a11091e2b18dd115b233a20f5c3470ac622bc25c4197802e1a240cb8369124e34b469a8cd5084e34c20edc2e113dd065e00b86891202249c34487b519a90236156808c82ef190c248843b087a121415b4161929e18d20a8c73f0b9104961758d0882371a345a240ed8d4a015a06fc1d71b91033e0a0859a817f212435040b58506285a047c5390db9022e2bd893e80cf28ec2f6873c808718fc0bb402f8c1e184c28a4017800a005c021802f1916002c6168c8d1936232464c402f802e00bc6498c8d178e2d74033808b0c82095c751821104260cb41b08291051e0b8415181d5032e0ca450380c7171a0504590408b8c82095c108832d051e3164400402f802e010c0178c91024a326a033c0170086326c0178c91191a2f1c62683450aca002c6c68c2c805f005c5ae8bc7191a191c0178c9300ce079419c8c99087e2e340058c2d0f4a142c3d94067802e010c64d8c8d189a002c61688b9193100be00b8b5d191a002c616802f191e019c5928c9880cf191c6b68bf4805f30b45e380670aae054200bc043005e346404580bf1a1e033c00b808f000a054c00583b11a0a03b468a849914ba084c4a88d12811f00bc05f8d0f016a2f4c0218d1918ca15940474017805e02fc687808b180e00145b480df1a0a03b468a83171402137400b89c281db1a0c6b140df805e022c60380b5199e0f2468a80df1c59033e01780b5199e2e7c10d80bf1a1e2f4c0028b690f4a113468940bf805e02d40458043019e02fc005863f01da16040a986b301bb121445240cf805e02d4667808b00863464603863f01be00c47168c65019e345205fc02f008602d4667808b17a62e7c10d863f017e079421f87a502c102fe6678b9f0ff2247205ac08b005e2f4c05f8d0f016a0374002811b173e0ec46898d05129a257c309868309962174095c70b14461dfa08dc00516d2024c68940dd805e02fc687804301b902d6017808b180e190475182131c5a02d206ecd1918ca159421684770c82095c2c481df0efa084205fc08b005e010c0028b6901ba02fc19c859c817f34140028b690c8e2b6c68c8c591a2a344c38082571d4616240a2821306e606c432b81ad0ca60e8418782af089e076c6cf40b598b23452045c043005e344468c808b1a1e157c715842b099610fc70e8d05088e344a047cccf18ca1fe42df408b816a023c0178043000a2f4c66780ad1a222b7c68c8b690236341405f811d007e2e7c31f849b09961dfc68982a3102d00fe040821b1d4224743e88e430f4a00fc121824706660c3c229808a817f333c68c8c650ff2158c5a38031123a04ac37484d3043a02fa08dcbd3199e071c5cf821b0f4a18fc21f8619097502d60178043016a343c68881251a3102d6047802f1a220014021802f0c8e2f4c5b480b518ca03746828265173e054c42e800b02362394102822b06c2015c0f581d506ee0c7c50342658fda344a06ecbd304ca344c5cf8bed0fd502d601780431a32158c06e408f808600bc6888d19180e023c05a8d0f0abe38ac6f987570856132c6828d15087e37aa05acccf02c2344405a83991a0902d65e98d11038e02d45cf41c78c7e35f205acadb15be070c0408ea1123a1f4410d8e430016090c1238e45007e30e431280b5132d023e01780431a2234640478d0f024b157c21684770c82095c0ef83a70421023e002802f16d23444047855701b9023e017808f17a605d421f81c7173e289c0928ea2838f1fac689408f805e301c021808f01db333c3fc820101bf0874689408f98ca344468c808f1a1e0404002856317a6362c23b8a2704ae09a42e285330bc5023e6888c6502c2191c68c856317a62d1c26a8d0504ca2e7c04081431b06291401f40418c3a088a017c043005e2f9c0208bcd0686002c5e087b317c9021628081790efe071c385402f800a037c02180ed00820c24047802f0686080414782a3043a02144b1860c805f)) (q (ReplayFast.packedGroup 6 0x186413383210c6500fe34585e48037002c345836904ae19041728c4900ca03b430a8c27187e1c842b28b87168a1eac61d4019802e005400c8063007e006400b8015003601fe5b58d50807f005c00a8019007e018e31d8d50807f1a2c69a8b4519d1006e00d86db1a860194674401b807e08946ac4019802e0054005801b084a01fc06d88e916d6018c22084ef175a07640028b7516d62c5458883f5084a1a2c3c082130032277460b40198d161e0410c821501f604a426583ff0176177c05c81ab0a32144c0cf80188253399c4c685570aee143c216842b0a521f9c23c847b088a14b417382f30da1018e5b580631aa5036e212806316d6354c06d84ef05ca339206dc16b0aca22c433d8129065a0cd419f847908f6066c4448e3902fe111417082a31166036c0d881af0a261b2418a826b0dca1cc4368407f802a005c03f868b095e34c4002861907da2dd407d83c907e6353c265850880ff005c00a801b0c7601fa0e7c1ff1c71053e17d82f703a229a402b412f8c4e392206fc68b0fa611343c382a3085611dc0bf8e571c92155c1af82f70c0a015c48f82510cfe19ba03fc42500c601fc27782e519aa1a2c67b83c919ce186450483f317fe132c627407f884a047403f8d530cf622c423b832d1c720b84459850f131a18142d2858d0ba2077c672407f8d1601fc2b288b111120cb471c817f05c20a8c45981b10d92193c372407f9a6e2d14675401b802e0054031868b00fe037c00d868b04ae190430a80ed0e4226bc5d440ed863a1afa06fc68b017e037c637863b01d9037e06f80ed80ca33ac672868b017e317c350800b0fe6366c5ff80050c7e1a2c5b187ed172e0f2c40e855714d604a427381410d8901fe00b80150d1601fc05f82e501d901fe00b801500c61a2c03f8d2d1a7e2d144178ce080ff1a2c350807f0c32319a03fc07f01bf18fc345882f1aa60d1c6c68557103901fe032868b0d42186466a406582460194351406386aa22dc1b4822509de053c03f8aa300c6339203fc355044a13bc0a788b70d16073c031c68b105e1dac3c08bad00c60b8472b8e3905460cb40d780df0405018e109816b116604bc28781fd0c0a018c2ab807f025210ac0a08520839f0da44938cd4829f08941b480ed8d16006e3dc8ce0802b005400d8bde8127027450b40158036352c00d8309039e006c00a801703b6091c67180930d0a230a049c01b002e03b400a81cf03b635341238ce3088231b40028b731a922a4460a8d47043a024c4af81b1029e2eaa123cd4d04ae190417284ef11620cb410841db8036005469e41cf8036005400b81cf09c20da467141cf86d233b4344882f1ab5006e0e7801b0fed073e00d8be5002a006c0e78bdd10f22f9a0e7c01b17ca073c00b801503b6038427741db8ac237420e7c01b002a2f7200dc01701da005400d81cf03b6091c1758d590abe2b6471587ab1be613bc26584d31762306c3bf82c51aa9091e00b801b074e076e0e7801b01da005400b8ce905ca13bc32f8d50839f006c00a8d42807f357c1b48cf28037006c0768015002e00fc0e78add0016312447b8c42839f145c0e78dd1048e12d44768685099613543b581db0abe30746628bb283b7304c6628ba8839f338443c8cea807f006c00a800b007e347c61a403f802e00fc070ce3506d6076a01fc017001603b400d868901c220bc0e78da6803703b400a8017144e095c1b4800b05ca13bc080803f187e23b44458d8b13aa0ebc2e284cb156213541fb801b17e203e446c403f807e37446f088ee848f2a8463c8dd0807f145c17088b309de0d9c4f74015807e2f7c01f800b1882001401f801701da005412a8d4d073200fc5b9801501da005c31f80891a922a4460a81fb1a8e08743808031053231b41238baa87332dcc31f82551a9a02246a48a91182a034417b8d47043a1c040188c6d05322eac0a9890d1b810a6622a8d0884ab1a244614015802e03b401f801480cb095c0a2858904aa18fc17b829900ae1cac35040158c7e338c12b800b05ca3a8c0a28005188231b4109832d16e605ac6c685571b5610ec0d68477087e019400a83fa8613002c620420b8d0a36d201fc0ed007e005c31f875112b22f8a01fc3b101da0c2400b803f0c7e256431f80890415037631f8958807f0e6431f808912b22b640688d5518e237444cb8557007e03746d5403f89aa2c6c39a800502a62ddc01f8bae873318fc4ac8d53055e355a184c3b101da005c184833b0c7e002c1728c49184e2d1c0448ab08613005c31f830919d23564172839918e50c2631f830907a22a840448ce687a318fc1728aa1011231c21d8c0ed002e0da434483b1179a20bc5f043b18bb6002c1d8836901c21a244178c428763176c1b4800b01c2369c344882f039e176c1b4800b01c20e9e344882f1aa10e864ac8d54839f2a8441440e199d2317c61a816b0a2e2a8425a80e119ce135417089db17fd01ee3238707039e01ec6d84399968e337c4ac84d5065a35545568c1a8673191c32c43098a2e22cc25c8aa1096a0b842b184d51aae276c60e42eb8016311a172c2570c821c1a0f4c1e900ad07fe1968e28832f1a14752412585c22662076c0ed17b2005c5ef8125179a2a2c5f3819717ba157c5f28dd10fed065e31f8be5011235f45f18b830fee086c00280d10a2e38b43e884b5123a2efc15184cb065a) (ReplayFast.packedGroup 6 0xcd44e2835506b2354c69f81291a8d0d660008b3917a60e8c5f34335865628f430c833506aa10741f88831079e13dc27e80bf094a18d448c863086ab0cd44e286230cee0cfe4198b78866b271431183351a960cfc6a981291a7d0cfe000833f16722f7219fc0010f5209140948be6866b188c30c89c506aa0cfc6a38d4d043a0cd219fc61906b234fc111833f09dd0d661ac8d42866b0804196834706690d6630c8e2904460cb419ac33509dd0d563118d51138a087442c8b3913890cfe0a98335065a0804109893b142e10fc0358e9e866b1e245288e0519b50c8614e8e77053d0c7615183588603036c09d8181082a0fa2135c61304c21ca4335421985820c720c6c6231a05046e2af86068157046c4e28219060209ac10c830107d608640d5800700020c841aa833f066a06ac003800106420cfc10c86210e020df461a82ed012229d431f8b3b0912163c56a845d01b607bc055857b0ba601f416d87f9031a256a1bec0070686231c3ec8a75170d0cfe667809114ea2cec19f8b9e86ab33ac0488a7516762ecc19fc0db0fb215ec3fc433599ce0d0c3ec8a75175d0c8631082c11b82267c23180d50c260c76502829e86130704709899f0f2204f2180c301063a0d5400383211a220cfc6204301866a188418e844b0e2e06ac184831506aa085c1be810111da0e2c6a0870106010e2e180870110ee29045d74301838625140e4896706020ed4713437d835618841b5c44b05cd0d5618a81c3048e0032184c335063a0c246248be71a320cfe17688631c4d0cd618e83218c42112c16081c104520934709888d0966015c1ae829b077a0a7c3098210863b0c5418e832115a6338c1368d10864306ac31082c1186207046e08213133e054c5698ce3006231b218ec315066a0d5418e8bcd19ce333c6708c350e02157c17683210ff21ba2190c33f06410c7618a833506aa0c741b588ed0ff20df40fe869118e10df63488d1486d706ac000836b1a1e30fc1a182ed0fb20cfc5d4436b84da29045cf81531b82044c4078e2a863b091c18e4355862a0cd40d5862118922f9c6758d1905da07f463a8001067e00b4151899f1b810cfe00081ab02a61f046e04335835618841608c3103823704109899f02a608543118a3d006231ca190ca41172d0c7631081c317ba2f345e9855f03fa12dc5208bc509962a9c5c1815303fe1d1c0664315800e0faa185c2c106be071a184c00717cd0c0e1f7866e84ab09545bd41df829a04ec20684fd082d0536230845d082e053208dc059002e070c10c81df0236188412381ab11aa00320efc1df14790bce5d787a516ed0bae4f5888d045e07bc06286dc85cf0fbc32088d304220b96114829986c2015a135c1ab0c42112c1f7864101ae03d406d87bd090a19c212ac7a51765091e1f88e5312d628b211cc62110ed086628081790a6e0b5416981478c5e051c33a41df842a22fc0ef88f2842b188c6ac41ff837a07bc52e41fd8c421e5a0efc2450c420b043e281c083b7186c30b41d98bfa11a20e7c19f0605071e0d5830a835f29d40e34049894e01220d5c1f3138d02960528014833f002400a40878c82021a0cdc5f10825065e30c822282631904044412f8abe2184215412d86d638d450a86f88253157c60540ed86ae2a72070c5f3090a2f5206fc89513c6102a06dc45d08c202fe1f4873f00b5021e341808680cb2254133845d0b9229ac031c4851b6100fe3228bb48037139c4254017802a27146404015802a2f1c00d803f002a005c031800b002a30b400b801b00ca1a2c00a8c950bca32646488427192231340b58c9b068e1594096406580160054616801b002e00543458c950792326464b8a0906aa326c3808bf50d16186400283f316ba132c533401b802a2f1c00a8c05002a01946498015002e006c031c0631915006e00a8017191e034405f8c4d01b6324431f822519360d1c00d40db8d16323c06d837d1935036e2208c4c817f1a2c05f80bb1921006e03c8d8d0482155c00d40bb929a3252032c015178e005464c84af01b6005403280db002a005c05d800b06d203846178c2b084e21946d340bb802e036c01f8015000a002c61684ef0a2e02ec64740db802a00fc00b8c8f0c7e25640448c9681772d7455088b314ee325c17089db17e900fe00a8c93002a326401f8015002e2a2c032cc9b1922157c6e88c04807f005c00a803f038e019400a8c0480cb0b94545819701a20e2c29382391916325464b8c9b171a19dc38087d9126a0cb42c78130807f005460280170c32369c00a8c4d0e9a326a00cc68b017d0056032803f0032005c00a8bd917ba2dac5f04065802e005403280190c762f82032c0170032109405d8014807f005c00a868b007e0fd400c8be1043a0f245f18e2d0f41018e1b482e500ca018a01fc019002e00fc1728bcc807f00fc2128019002e00540318bcc807f006400b80150d1600fc05f82e5179d00fe00b8015003200fc5e7806386d2018a05dcbdd179a0894032403f802e00fc00a406380161a2c12b8641003628ac4c684bf134617440ef401b8c0a175453740198032005c00a800b003630d40318c3b017630fc5b58c428177002c34580bf044a309c6248a9f1885018e00b801500160064623801b186a1a2c621821d007e30fc2138c49006213bc06f8b870792001409781cf05f60bdc0e880570cfe))) (q (q (ReplayFast.packedGroup 6 0x7b600080070c3606ac0e08dc107362cec244804d1575046e5a0811b01a207b400081f7199e2f4c6018e5283ef00040dd81f7038e000c18541f7800630d20f6c62301a207b468b81bb147a03041098623188e001c1aa41ed8c46345c06881c703ee07b2185cbc1117e31220fbc61b0f2a0d0c06e8d5683db03440e381ed19ce134c675861b0c7e2d1c20a838918be2114397843c83db01740fb40d181a2004c18586231a4601740e380d10616188c69c841303da187c20a8d5d1ac21e5c2238c77088a10aa209c8db061703440f686230616071c02e84131a56349c68588f71a39104e0e38623080b06646ac430b85a601746798cdd19fe111c1ff83af09961dfc63041ed83da188c67d8d23038e06646b341ed83da034402e830b0c4610142af81991a161eac5d144058c460b4c0608213038e2ef422784048617104c0f6c89301a2188c0608213038e357c3b78d1c81a3186c068418d8582184414e829f076a054c1c28a0701d22a140f68dc081a3034408d818d1682071c483830b0c4635ac47b8d68861726b431181c700761d642ab8c7b06161e220c6c451159e034408d818d08a2114c20a81c70f2e31b421e85571aea351a229c94708a311440c6811b08a626b40cc88f71a49114e6a08d0f0236134c0c6845101a210540e38343168e31ac21e85570c0d114622881c715a51146068811b038e355c20a81c70076155c21e88ed0075063608d818d11b6224c4d68ce6888b155c21ec1531b0e1e2220ac2cd1c01034630d80d1023610f422284150da5113e2248836888b251c21ec11b038e241c21e8445135a2afa222c623177910f6483811b01a2105616081c10426112416088368827046c5cd8b13031b071c0c6411b80ba35ca068c1c7023603442098d291a42346c5898ba08827034408d8d11038e134c6878a1d1c562e92068c11b038e104c06884150332359220acd41175e071c22489c11aad034608d841301a2071c6a68199868637d40e4820281a3071c26980d1143a38ac5d940d19752134c1ff80d108a2114c3cb86230f1e12dc4e887330b7214c420a82ed1bea06642b3441594b6146a068c0d109a60ffc22884530c461e3c25b89d10e6616e42988b030a35104e0e3841319c6071c6708a1d135a2e72209cd0119f233c45898b9882370174682805d1a66104c02e8d2f080a0d0c08d805d1a59104e02e8cd4880b01740e38d3687ef252c6e041c78c3622dc0e343ed89e636521e8c05701a60f3e0c48a5086fb08f40de4363889639bc20d805683ef339c6728cd5111e2e5a0e3c8fb1682188c0e3805d0c7a0e846b941c7968201746b986231a86355459f8d5081df06ac30d83b7038e1d8c3fe81bc81630a8c49e405d80ba02c405e89c4816302c402e81f711e502c602e8621035602c4322887b089603841be805701de0d8c322872504b619ac089867d091617c40ffc5cf15cd02c602e80b1060217c41e78939147a070c3118d770df62f9410f87f0816301740ff8a3d01620e9c31181fd18e502c651e80590c42017405681c30c4635dc48386fb0b5e113410f84290caa17fc215855b016107fe123805d038628f43118d77120e2f945bc81fd115231cc0ff86fa879f17cc24143b18c8617ba1d3c00702a610441cc800107d20e2a1ccc46710dd0df622581ab01c2085c6ef805683ff18840d5824703fe00341acc233047a034c135c18514a1099e34086210a0205e429b82d31329077e31081de83ef1a2410c411387de19c2077c621089619140d580d708c203d40fb82290f7a15e43b98ae680bb017427880ef0c4200ac0be851509460d64133800700020e2c1be82c7059a044c0648741037a05f44a08a4b0c5a09aa1c5c70b02261dfa133c05d01de00ac1ac84f102fa128c21f81c31282099c28f8aeb0aae10ac02e80ef00560d64231890686fb00ac31081c10e8235e21acc05d01de0d64195c4f102fa00ac003800106fa0cac1e7891086b3017427880ef02fa00ac251835906fa070c195847104ce16d407580c886fb13c43ff8a4f109605945a88dba86b3091c07743358ffe00bc19a40ef81de097402e40ef81de2712195c9e913ce128c19540ef81de188c51e8d771ab20e8c68b433588c6029c4ff416587be212c0b2832501990cae4f38e2315d5099e2788831001903be02e80ef04bb186451940ef80ba03bc0038a37082a13c470e8267005e09741328afd15d602fc4a982d18ba219c2132c5d50a5103be02e801709e220c45a9862316f235544118d16815714a457e405d81560172070c22913550176077833500ba0bd40fb864705aa2b5c30e85011b0a0cac0bc848501c236c453685d10ce219a41f7862905a10176077805d0d1a17920fbc61901b6225206fc64717d5017619a80ef0386099400180010c8e186420e83f1035e037c22e8485006e36c42e8867104b60d640fb830707de0d4402e43598c6e1ad4019426581de27140d781c316fe35dc52186fa849f0d84503810d00ad03be5a0890701de0b5421f89c1042903be5a08335168a03bc346412983860032077c6231a8603bc31181c31ab204a430c8641001a0974383826481df186432086231a86088c277870706ce096c127820f120600a402b8a1b01de13d219ac335015706a40558d76866b28f46bb89c5066a087431181af17622a945bc800106ab1fc45f24335947a) (ReplayFast.packedGroup 6 0xebc6248c75000e000c0fb8be711a6084c12a426f968208e605881a90c463554483826f047235cc43b896914f108e611c80b084df241c3118d5505c609bc48342e383861bec4088d7284df188c0e186fb1aaa02c4310807b0c46345c15685f7051a0a3c17482e30fbe35dc10a844d0f0e1c04328832f0cae123c13743fd8c42223453d80ed05b10726309861110f502c651e80b10c7e0ff40e486230742352a0e4c0d111d6188c05881c90bf234d20e4c5350c46070c6bb86fb039235521fec5350162034430d88eb10d6188c10a8b191aa902c651e890701621624290419d89aa1b6c3dd87b7096e156c0ce83fd096a14c41898d688a43034447585210c4634d42c5c7bb1aed148669785211a91162629a8a0f0c36188c2b3c8571ab102c62b380b10c4612fc3108be500f603443f88213118a07022b3c0d111d614d43118d55055a001c0168c468ac30084027444388861a1c31e852901ce175c1cf86f48a57071c67540b1816228f20e4c2ad0bfe072414640b1920e034447589f70a6a35dc29585ff03920a3415680b116ed14d6311807b1a2d0c264fb862300f603446bb852b06122de2295c44d0a33087c2ff8787146a16ec215434f889a0d3a25eca3d00f6188c0e18d171ab235dc5aa86fa87ef215c60e43bd90ae2eca03dc8ff00f5058630d81ef14d219fc0b0407b802601ec28c41f587de0ef203dc1f50c8e186c43d807b0c460fdc5a08b290a5501ee25e807a8a570c54292c7571aa912f61b38e2680f72934323869f1c161c1c11483c300ae262c50d82f90f8615ec03d43bd949a39940a28229155109ce1178a4d077a183c40c86e3041a104c13984bc877b2934117887b14f627ac30984bb0e3e0a0c02b835d1ce20ef4150450586ce14146ff88068a270d9c09e41f5947a07d418ac0d111d507d628985250c7e35b429281f50bf235ca0fac013062a149430d893d0d4214ac0fa44d1860e0a6a18ac61b09a2070410987f1037e09f40e1823b0f220f541ef829b062a0c1a297c4091c121032268c61b01a223ac06884d10a6a0a5c15c82bd0546070c29580570a5e070c31186fb1a6a31cc4158d548a7f18fc0488b3b091209842d386710e52162a297cb8103120614006452b8cfe07bc29544d18a4a144c15185350386034415e84d1052e14bc31186fb18e61d6c6aa452f827a25cc29745358d421492297c61b0a12103439f85c90af604e40c581870019149600985198a4a146448380d10a5e14d460c89ad183914d646e87bb1aa514be0688c111a66135c296ce2b1a6d14961fb8519128e0fdc0688ac507ee35241fb8d2f0a4313744af8d468a3720445d541f38c360ae40f981be8a33241c28986231ab2145e310812e8a270fdc5a0451195320802175c00300020baa287c5630ead1426310899f072e1342270ce050b0d13465438a8d0819130615e8e48897f000c17544bd8572015a25dc81906ce293453d85051ce208241de80568967295c31944a98d1625d2248ce4d1845122e73385e914dd120e356860488d308f469d805688a7015c11e8e6c87ef186c45b86230c3629fc1fb868b07e6132c15180131aee356455b8d5487ef186c34586150c7e0fda225c35f05410fde30d88b701a2004c30d8a7f0546188c69a868b1aee25346a28c13110e35020fac1f513b2394a1b5c4dd0f910c260fa8e53127a10744188af515e21aa457142eb83ea394c49e841d07e220c44b58a1e83db1ffc2c0830915ea39a42d0813c838f157c3ab41b599d6338c5208ce082db18fc540415f88aa1eda068c0d113e201743118d350c36188c68b81b5038e034408c805d03da057c175816d1ca6084c2348ce119d6339c4a88ce485d7105402e81c701a206d40af82eb0ff20fdc51e41ed836a106c0f6816d06d6188c0e38c7312fe311a1fbc9831ca507b60da80d103ea298c20d81191ca607d411d8281143105b600181b48233187c1fb8118825307dc094415f845e07c41b1844b13d6223443d816d004207b43098d9900a6057c062846b0a7e131a00dc10f0bf6006a08cc4f305a614dc34187d50232032a0dac6231a2e06d424180070c46389c1968452880b101451e4483836a071c0038a3d08d3188c23444539086311a175c581087906d630d81ab08a6071c068836b0906038417583eb0906114c06881c7089613ac0da862300ba03840518d3500ba11bc31181c70386241c37d8d771ab235545bc844901023a6a241c45306d6112c06881c70386191c1c1800d04521ef4241805685d708bc43d82eb0dba184c26384c50b56272a241cae90c8e0fbc30a8113028a120424283b908f6130425e80eb176e05d223dc0f702122c2c57e805a87db129433741b589e6030429b830d07da1a0c0da839b162d114e47981c708a628f2234cc47118e3562229c62317ca114631188bf1ab10fde27982d30ed203ac06540f18b6a03c409c40d181a230c41fb40d187ee034430d827887ef0fdc5a0444f8d1a36ca222c455106d09e61608413049a112c17288d50615082611481bd04f20822209c61b11190fde06881c70c46356468b861b0356112c173838998e60d561a287bf08b10c2e1fb8cc285cb0b1c25981be83ef08b41ab8a5283db0d840a985b31ce104a61f7821105ca083208dc4a90c65034608d80d1186218fc51e82c103da04a431182c1000e2f9430d8c030381)) (q (ReplayFast.packedGroup 6 0x9ce209827281e71c641a8835d0c8e207451c868b00060f2c18c86fd14d6015c0798e7b05cd104e1608412897b320465c863f105a0b3c345883f195512ee1698836828f186c0a342678e0225f20a3c267028d06360a982c1031a06fc50381c1065208f41af89c9053509a609e8269026d00fe08f8319007d12d61478d04892b244c664440d82c2015a0a3c53705a61404206814702f1123e0a9877f140e153428185f10bfa15c436080e3114900ae01584f10ab21bba1fcc6730f09053e10e866500fd04861fc868b002a269409081e71322186c50c848f1baa36f415e814e891f20e434d86d88243005424789490241123e22e8bc9050e01fc5e8445d8026005222dc3e508b62f9c5e2834500ca2f240f387bf092d116e0328bc907ca1a0c30f8bd7178611cc10980311b662f2a0ccc19900fd096612f89be83db0f24527825903d9114620a843c880b18840e48a7b111a145425d82d887cb0f945078014848b187c12243e597920e8603280bd002d0dae1a087b2869f22dc6a2432f84aa328218accb915f632f2189c325065206fa008c0111042245a181c6fd07960c6423180a917f90b760f089a512860b044dc830a84af187c3f082dd06f9068e1a882bf02fd048e0cf8ea304ae068c1084117860a06fa085c19f1d46095c0d18144806f20742ba871906a2048c01b860309022c2c05984a7094a00cc0858117021a0c0a085c35102160c0e71d8302806f207401b82e914d50c261f781448227015c577811285d31a2c09185431cf600ca173c51d05f203da171cd7f0a1606c20abc6b30b02079424088a502ae11d2081ce6502062882167ccbb04422e4a0d0c06503410ad615582b485930a1c03f42b59bae389a157c45b1cea1d8c6ed428b8f6225746ed426f80ca323c05e8d3684ab019464580bd19d509162bf8687099220f42a085290be2258211cc21d197507de0d4819e810f08846b8407f91e6021c03f81f70ea2188c31f83a083ef07dc03d42238912094c33641f796821a2c4178d7680ff241c043807b00fe08e411180bd03f609144ed82c5155a0ed40fb84cb017a38ac10a424584461a1405e882f182e13547158d5283ef1dfc0fb80cc8473088c15781c5175901fe03f80868447241c31180bd00fe088c6ab89c1088e353a111c78f13a2134c2988e2b096e0ffc4af8b270ab60c4a03fc6231a96188c03f890683ef05741ba40bb80ca02ea0e5c15316ce16042de419d82a6000400383e482db054c49d8051013a05b2097c06b013628bc09c4087825e344c0328087002e2ce409780870d6d04be6b9812f00ca021c00b83eb048a188c75081af176104be6b98087033a241c02e88eb00ca005c0e58623017a1fc410e8d4b042a04bc0e388288397019400b80bd17ba2f9c6108bde833b0fac0ce8065002e1a2c4178065002e02f46a980650792091402e87f10406084c19683471c7205fc27782e10636072c16f81d702b2015409e81370ba60ad20cec3eb00ca005c345882f18d22eb2043c0871ae505b611b86d51bb102c65428056810f02c403d8087168229d405e862300ba35646a18c1b0abe04bc3ab861d1aa902c605883c91ae502c66b9807b00ba188c4758d550fae3542043c1c3038a1bea03dc9c500cb019403d80b103de28f403280870a6a188c5f288fb08a1021e032807b12f205b40ce83f500ca02c404381f700f505b6032816d00f507de31f84891676098429f867103120eec03e8049026d07be32389de81630c54032861f03de374c058819d00f607bc32380650c4631cc6ac8af31502352a058c1ef016201920cec19d1ae507be03d8065119e12f20cec1ef00ca01ec07a822d01ae118422e864705921ef40ce41ef8a6a01ec032861f0c4628f4491856682a311741458150833b191c08984850b6e0a2c39f407b80f60c52043c2c90c3e08f41be81c103de0b3a03dc08700f6019430f8877033906d630f8856833b06d429a407980f23192043c8fb00c901ee483808700f627dc1a782231ae501ee03d80650c3e22da03dc19d00f607dc22482238c461edc6a541f7975a1eec5d5407b810e01ec032861f0d0636ca03dc07b036b188c202419d810e35ca03dc07b173e3414689819d0f7634420cec06501a31a0c30440b18c820b2409440879aee241c05880650c3e021c11180d100ca0b2430f8b8903ee0b9a068ca410c4623ec6ac4087816201940438b408163188c058806517620344184890681a323ec0da40b18792019204ac64712f5019606888eb01620674323897b0c463554032807b09ae025412a82ad13ee09bc03d819d0162019430d8db5095e08e43464255973e344c3e48d04812b02c40ce80650c4612bc0e180d701ea10fc10986fb1ae231cc058819d01ea035c23087b100f6025412a426f9b02319c3e48c6e80cb188c6a58623016206740e18d550df601946a8836b1ae5095630d868d0d41019617a861b00c908e640a87990b0a0db450586670929018e2ba8062833b241c05887f504aa188c11c84d5033a3a0c5dd419d84aa08e426a8e8304de188c0ce426f84aa08e44b489ad177108e612a82390a36352212ac2550fea02c212acd6f0a6a0ab413782550162188c0e18d770df6113401683af188e31cc003800307ba2f946598b7884ab14d413784d70a5a09540e38d5284ab188415684d7016238ac5d9844d005a) (q (ReplayFast.packedGroup 6 0x129c09c85770ada016c2f5846a831b1dfc385832501ca06340d38009033a001c23f8747036e009c31b41a78efe1c2c1928153034e00540d9823d139207562d981d4834f06344ce80e50efe0e5421e856d0aee155c385832502a6003407180eb021229443b4805b06e21ff41dd812b00ca32dc0d1ca7d0a661284337418d933a03943bf8395087a15b42bb870b02a60004001801f021e014402d8523094a03a42d9812d14a20eec337412d8e0a19ba074c37104d10396143856701d203940d1812d02db32dc03f8892825b03942c0855b1ccd03960a980e506ce144c2828a510ba6382c0a2822b046201d42d483c31206015a072c56701ca04b41ea83df057e28941a9885f01c61342072c0e90ace03942ce8cb681cb0a1c2c985db01ca159c0c68153034e29445128139065a0d7c2bd8285002e05b4162848f197a0a8c15d80570b3e10fc1c2831f19622bec663431f843a1a4465342c582a60b143bf858f09f20adc028428582a604e42b885db0002001c1428a071b8209f418f89da850b29441af81530272289415d80570b3e243c04c872f0ffa01f213ec77f09f6281a0d3c15304fa1dfc503854d034e123c281806b08ca01420d3c1530d0a2ab42c78135034e013a13ec2bb057e0b14142870b04fa285c49d806b08ca140c2f9854b0a9220242a8805714ba112c0108ad08aa309f450b82850e160b1449d84650a0615242a585b684fb0a1438582c5057e063411b81a70b3e09f414085710ba615fc2814285831a0afc15d815301c61dd41418237034e0f6413e8281126209a4000847f0c710a0e0718153142e14fc03586dd1b720f643f140e582a6155c3c4813906a60d7c09680e5142e24ec2a8846500d605b42c782bb058a015c04e8283050a16ac38580e30bb236e22d5c5030a96152431c458f8efe281c14e854d108115fe35d854b0c7115460728a171276129c2ab878906a604b41af8153027211ac2f885fb0b5a1c2c2d585a281cb155c3c48353025a054c09c86f901d2159c1438551196e163c03f80e519de33d466b8ced05460b143b88cf08aa3155c1438593034f02443c48353042604b4196815302721be42b3816d034e0a8c1628cbd070b08046518ca7194a1dc464f41a7940e0a74045880c82db1a1414b848e825b03a42b3818d02a6017465b84630b8503a60c680e9084a069c282816d0b1e04b43c6858906a6281c1af805706521a1435a877f046e24ec2008e86869308dc027416d81d204b45038153070a29540b6829c834f03a40968a0702a61a2c72b838514aa05b618f805681d304b43bf8a070a9a10940a980e90d16068c2788e5701ca210409c855714f903a6212812d01d2163c3428a070d6a167c3bf840102a605b4027827d1d0d05b62cf877f07ce281c2a68153003e09ec1428dc101c604e44a98b0881d304b414e859f087e0f9c3bf8a070a9a054c42080e9009e370413b828114fa10a42ab847702720004396866e825b10940a982bb057e05b40d38a5500ae04b42cf41a78d120a5c2c4412d87b205b409680c3084a054c0d385fb0c0617cc0848551069206544878a95050211ac20580770c1e19b21a4c5f30bf638c44d841a7825a030c0a989b70272069c00081830e71069e15d812d018610944db81530272069c071815302721e2439c88a5069220d20d3c7751bc505b609680c3057e0aec0a9868b1cce29542ab80571b4a167a096c2bf0576054c096868b14aa015c2cf870b09da13c426585670afe0a8c212818d08d602840278213036231fc4af8c84825b1c2c15f82bb084a06340a985050b8a069c0008003025a162414b835f02da015c2de809d0802013c13e80328b8b141415f818d0b5a16fc49d41a78e1610940d385bd057e0aec0a984f70732016c208818b0b1204e41af85cf00ae0264487827700f916f616282bf0576054c2c7850314aa180c02b85b988d6167a0d3c4250a0a1c2c16282bf031a054c2dc85030b7a069c2e1c0550b7f167c11b41a78e16054c201846700b6061c52881390526069c07b45bd8ace00322ddce2b194d16e6212870b02a6180c27b862a8b6f0a0c14286388b6317ec2f985af8b0e22922bfc57f084a16722d5c15301c604e22d1c19500021ce22cfc15300a209fc49d459d8a0a166e143859380fe28f2072c29d140e0c7c3bf854d053e06340728db900020d240b688351019163e0a986890d0a162414b835f0efe281c2a685030be217f42d285ad0d822134028458982a61e2452885d30b0e17ec2d285a70e160144071801f0e7114160a9881306ce144c52885d30b0e16942d3870b0efe24ec19282bf0456141402b86130b661c1a2bfc05d050e01fc0d18cd516d6068c143807f19c9068e345815314aa068c6004567831a067a2adc4e702a616045b380e70c0915664af8cb6833b1dfc3858325033a04ac6e7838d16ad114630d84508a87256465e453f803e285a29ac8671975083e3208ab5041e0d5c1f741b981d20a6a0aec15d07be0f5411e82cd0ac206e2082c12b02a61dfc38583d5071a189c08282688a631de465d452d9976109c65f4289865a04f409f814102d202dc1448acc8a431884160899f0b3d068e1c283ab06ce0aec5a78b568207068c436864713ea29ac5a680570456040a28dc6891321142e1898db888270bf422542098c420d9c34f82090a090b9e3d282f51791) (ReplayFast.packedGroup 6 0x4241c540eb88ce0144255813a8187188420a841b08a60d943c485730afa105c2058b3d0811024e310841500e2039421e8093160a15ec0ef4093848e0394310841500e2027c21e84e10bea155c03281530e7a10fc049838b001601d2049c0e50c421054038809f0b120dc41ec8a5d02a610f427085f50e7a10fc2ab80650a0201d4005818c80eb10ac65b4071813e054c059807100ea024c27e80eb14a204e41b683610b0e17d4076807101d6054c09c855700ba02cc0cf8cb71b4a054c0758139016601c404984fd013e29441b685870ba2173c2fa807500aa1cf400180c281d701c4049850100ea03940a980eb0006002c0718187140e0fa442d8467045e08ac3a38dcf00a2202c19384ac81db36643108b0106c6237a075c0750166027c17785890e1a17740a580c3012601c449d84030a02027c072844e818701d404f80b305de162410380c2812701c4072870b0efe0c9404980e30eea0a0c042817d046204aa049c70b0efe0c94528835706c2307a03ac0710166027c0a98001000e01d4075813901262fa427e873881d702cc04f807100ea16241ab8007010a054c1cc80e5031601ac1f48d990255024e049809f00ea02cc2c481530272161c2e785d1126e081c33840938166027c03a8589040a2fba03aca0b06da01d452840718166027c0a980eb021a1c2c503809305de282c08f836d042e1e2452882cb0ae601c428180510c0611aa049c10d140e1c2c05980e502a6024c07681a706ae0d840b785fb0b5a169427f893b0b3e04e43a28057064e05c20b7c0b313ba02cc086870b01da069c1b08357140e027c0a9822b00ae0b2c281860317d211ac09c813580d60142076c093021a1c2c07580b3013e054c37f819b0b5d024e0868a070e1603ac059809f02a60004076858906c204b42d885030596015c1158092825b17c42d288a4821b02cc04f812d000214fc0868b6f01da0a142c4412d81d602cc04f8153025a0bbc0cd88a50b0e2fa437f8738825b04d4118822b0166027c3f7812d0222068a096c7ef02de03ac0968135045607e42a980b3013e054c39c81a7040e08140b881390b4a161c2e782d082e303ac0a98739031605c20d3c09f0f1229442d28cda83472fa402b83610f1105c60358051025e1d2402d84a50c7104d607580b302a624ec0ce813482df03ac0598153045e24ec0ce853f026b11ac097c5fb0b5a1ce2096c153033e0024719822f0a7e1b72075c12d01d6000c059809f02a61c2c503812f045608c402b82cb000e1bfc3248502825f1c2c059893b033a16b4235412d81d6041c0968357183d04b60718a5081d70d8413540b3813e054c32380b301d61e2409c81751b6238941dc835708c611942ee805b1ce60654747827d05460c6436e8185042606c400b40eb8166220c323857b01d604d45108211163a084c2d48017053204a64868a0681d715ec2b880b30c8e027c072815309ea03ac00189e1160a0adc7478547021209f407b831b02520b5a075c0b301d639941178015001a294432384f501d6399411580b3045e005c109890d049d04164b586bb006503ae5288361065a191c27a857b016603940a98205142e24ec13d843f08c60adc2cb80570a8e043c12782a3064e155425a40b39106191c04f81530002001c4f080b30e5e03ac528810500da0814027410595123992075c07512620512059c0b30271027e0728153013e08942c081cb16ce1e2409c800107723364059c0771b61027e072815301d613b4273809f025e013c059818b020a1e241c7812d11fa10f2096c15301d613b4273809f025e0144059818b00b6129403a80771c8104160a980eb09da139c04f812f00a202cc0c5805b094a062403a804f000e000427985831262389c072815301ce08f41638a070626183c55940e78932141a059c15301d613b4273809f025e0144027800700020394528847d0272254c03e8205076e336204fc0eb09ce13b407281530e1e041407380b300a2007c04f8a0700b60e542bb8789027210f40b882070bba030e10286708167039c096810500061c3c07584ed09e225ac0d180b30e5a11ac24e83ec816713cc27380e502a6294409c838f0aee02cc0d3822b049e030c0b741a381ca068c528838f076e08141b841a3906a16a2073c12d020a000c07584f309ce13b40728153142e14fc0ce85610046281c02d85770f12039c1c684c905ae18440aec3270c6d04b608280eb09da054c096893b033a15844e7412d820a0574001870f01d613cc27384ed01ca054c117845101d215dc02d809f00a228fc05984a5034629442d4812d02de281a0d1c3bb14250416082870f01d6139c27684f101ca054c006819b00b6067415f8065196e08cc117823508a2155c0c28a5106e20edc1dd81a2830b038c0c28a59140d0afe07584e709da13c40a981050336016c0ce800d0e1e13cc0728299140e22646e783270e8a164433e8051101618e214cc0e5020e038c528838f034e0a161158298834f0e3c40f8370820b002c00280150e1e03ac27984e709da13c407281530336016c0ce822f0209067650b84a71275063600a89b301ca054c082c23501d20f5c4e4825f13ae3702075c0e5031a0674082870b0ed203ac18686831cf61734294418d831a1dfc0a9822f1b32030416681c91276101442a8692831b1dfc385832502a6063450b893b0506))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc03a80a8809703940358039003e24ec049819d0b4e016c03885d314a200844fc838d05ae1c2c2bd850108d5007e03580391276008404f80e50bf617cc249809317d2118c042801f14a201f438584f91132012c7398a5c80fb007c528803900fa124a00fc08500d600e42498a17004201c407289f9071a2cb416b83d909f2297400f870a810b124c042809380d601c40728789071a10f2042c493013e039401c806b1276285c038872f17d210cc5ab806d0dda2cb2035c039033a24ec03585a70b0a11ac049806b0afa00e40ce802101ca001c1f48b57010a0d6c0954093807224ec21f8021033e01ac2c283a1104a32da035c153027201dc3c4835b007201ac0498021007224ec03b80e50a02100c20082d70646057203bc039033a24ec50b877f140e124c2d6853f00b6062c0c380a907ce36e2035c153027200e4035807701271c2c03ec325050501de3c4836506b6054c09c8039033a24ec01080e50b5a01dc16b84f900b611ac2ee879880ef00e449d85ad013e0f9c1658a5d0a0617cc739406b82a604e401c806b142d01d60008e3c809f241c65b404b87ae0f54010809f01ca0b5c13e4039804201c4138807101ca054c01c804f04d20e3c1b882a700ea012c21f80390042067c0728153009e09a41c7807106e20e8407f8cb70856155c09c88a50bba0d24140809280eb01d401c802102a6005c10980510e7a007c0944075807200840cf80e502a6013c134838f00e20dc41d085f5114a155c2c28cb7085610fc2df404f8072000c02780750c4e01f203ac02100e201d4010819f0132013c038803901fe03940a982d700ae3a3c2cf8281030e0adc001815300ee016c37f80e30e1501de2fe849d012601c404f80e500ed0266027807d81c6281a03bc5870879013e528838f00e20084027807587ce08da027c0390042067c0728a51071e01c41b883a102a604e42c28cb70aae015c13f8a7c8073001c01c83950002008403880e502a6013c5288cd9082201d41cc808507d204aa03ac153009e04e4038800101ca294466c8573013e00e403a80010c06026c39c80510a061274165802900f901d60a9804f027201c400080e514a233642b9858500ea00e2027c00102a6013c0978134809f062c04f803902a6013c03b85a300b60e6404d850300a20b2c24e84a50052024e31e866c80ef013c03b80010072180c03ac02100e203940a980e70daa02142dc404f8316027c01080e500720e540388153087a161c035805108661b54140822280730004010807102a6001c6e083e707be08da010c071013e03940a98021000200e43c481390312060c66c83a7009e08cc11e8737058e281c2498dc3092e140c03585ad00a1013e01c878902a6008409c818900e20004072818319b20d6c1d3809f1276243c060812f00ae0b1c13e4039812600840328557007224ec21f800900e900e601c85d314a20cb42be85f301260084000806500e2027c0a982130012001c65b8739099608042dd8ca2807300840008153007217ec2d280070e7100e601c893b0042027404c804f0126027c2c3805b09260b1c06983cf047900e6010809d0132013c0498001013e169c6e580390b0e105454183d0813b013c04980210002054c02885a701d611aa027c0210002027c0a985fd0c060e6404d8051000e127439c804f0a06281c6e18536812700840a9809d0af6024c22f886e812702742b8809300b60b34249409d804201c407281530272114403bc0770f31024e010857100b62cec01084930b0a027c163872f0866013c04c806d00d6015c3768a50809f054c0278021058e08f40c485b300f90086038809f01ca054c0498021013a013c0288235087a169c061846b016a15ec35e82b704fa043c0d981050e15030e2d385f508be161a05ac153013a014403880e50042013c11a843d0b4e08cc049846b0af60adc2a380b5021206145038a5106ee03da05ac153013a013c03880e5004208d400680e907ae27246e081b303a9027605a809d0042039403884510b4e129c049846a816b02744b580c1094e00840498071013e03940a9848f059a02d4005800501d20f6405440b5813a01c4072802112d60304049809f091e0b3421e84330e5e02d40018597158102d604e896b1ca6003204ec02100e2027c072893b0b3e08d421e809d015217f42fa83cb0b0d027603880e5004224ec11a843d0126027c0a980030d7a007c3858a07025a140c0db8be90d1a1c0c21a86148043054c05a809d00a20084061409d816a000c0a9809d0be2169c452409d813a08cc05a81530d7a024c04f827d058e08f406985b30f1229444de8a3f0e5a0fb423540c3813a02d400181530d7a024c04f801f00461c2c503812d0a06152c0db8636813b02d40018153142e24ec0ce853f03e2008404e870b037a034c09689bd1b9502d60498153016a030c2fd86030e7a03b4452858508d503b60a980c30c061cf42fd806501ca04240768a0706b20a8c50b88df037a002c6e589bd065a0a3c65540c3816a054c06180ed06b224ec0ce805b0b5a169c3858283027103b608382c7140d030e049809f02a61ce445285a50a060b4c29b8a070652370205ac09302a615f409c85dd0f32066a049c1530c42105404980c303b203ac2f9857d0f1204e41b281870a16281c163823d00ae02d41be40eb82a603ac1f4805b0e16) (ReplayFast.packedGroup 6 0x2cec036c6fd0042042c036804d08ca117c118822b044a025400f8647001a01cc341807d0d1605141b983b907ae2ba4031811305ae11ec21783e3019901f6010810b001a01b4026823100c60fbc15b810709ce0322039c3c714d60f6c264406d803e0894323820d0f3e01b433080530706117c436868b14d6040c1e3800c80db01b42cb8072807f17c42fa857b13f50086010810b0929008608580208047078c03e40218042191c0448cbd12de0084657803f095e008c04b80a706ce3152053c3690c8e238451081450c2209dc053823f003e04a204bc02306d200fc2578647023a18640948097065a28840a28e4f014f0f541ef83950736031c14d81b9060d025e1b486470c3233040118db508b20a5c36f82bb061101ae30e820a8047008c5fd8b93007e04443238089197a1f1c65d402386d212bc32389ff08c605d417a80970c3a206418189fd0696008c203403f807e32bc0108647011203da010c021195500fe07a822d007e07cc0fa403f85d603d4109864701aa10fc310887b00422e441738b5e8043191c01f861b10f601ac5c98021195e03d410982eb05ce2d82010c647007e01ac65d80210f6e25645fd8cbd0f1602c2035c647007e186c43d843f01ae32bc5c98455197500fe088806b007e32bc3238182807f044401f8647003e05dc25880a7054a084c0d682f517922e4c65d874308aa1fb40ee865482ef0444657806b8c8e01aa088c2f5002d00fe323803f00d7020c0358cbc807f32bc17a8bc90c8e0fd40c28c5501b230cc0018b610962126c15184cb007e2e4c3f68cba807f032c1aa8cc102ee044401f41858c8e060c6fc8bf880d706a40cf83c9092a01ac0c2811705a9061632381a9033e37e45fd406b850e06a40cf818517f601ac17141858352067c3238185010632f20c2cc550f360d5466040a7926e06a465d80a7030735b45fd40a7802e007c5c982cf0f9900be3ff8311005e13c45278575109617ac2e480a70871044e320811282fb21240f6417192ee01fa0b7c3e702c1059e148807e82bb213c03f4155917e01fa091c6410245054e73f819e82a3019465b414b955a276c0d2819e826b016400b412f8d0a32f2096c08318b232f2095c2131506083a094cd8508c611b4353411f85461f9208bc08b02a1043600b82f5191504161f383df04762a0a07fc623188d021e60e8d53010e2eca07cc0f9196103f615b8b0a81f308743258ca900620e4c65a40b199763154660809501c22e4c1098229045a02c4655831d01f218842228cae81f306fc0eb8095198203841168b9319860b9401280f916c20c2c00388a7179102c61608cc301621ac413c40b18dc602c2070cc551976038465b8a2101de3992070c0fd197a03fc196834501c103fe07e8cbd0182084c169861b040232844468ab9172503f62b286910c360d1c1a28ca1195630c413c40f792de32f2070caad1955028e6608cbb084a0204650821f089210a423b86550ce618f4124866c810332dc22480350856155c0408cb9075e270462a8cc10d5e282c1ee836d17f609dc09f813d0786055402b81ab1c9d020607b86870d161a0c65e8cab198218443098cb7089200d41fa8cbb08de200c66987011902038443e8035126e394c5e48b610146020441d40f7996e112401a8cbb01ee253465c40f78856155c1d789c118aa33041ee836d0b8e04f41ce839f10fe1e9a076c68b000203b465d882f0dfa3282076ccb701d60f2453a8cbd196e1a3c0388ca10d1620bc65d408f8d8a1e7402a4071997a09cc64080ed17921a2c0d480f701fe0a8c03880fd1866000c18c8a2905420d7402b82bb0922023a07ec3b3179203dc660868b035203fc62a856501f903fe00f86c681fb2f2462a8d8d065a28a471c40f787663304345829f07560cb462a80f7116230ca07bc68b053e0d4414e83b505f2307a076c00116c21a2c0768bfb01ee32bc0038c33189e132c30c83f281ef03b45fd84dd12be32ea076c25d01d732bc073cb6b197501d665e8075190232ac320808280eb072411780e701d632bc3108ddb121629ec28a8cc105b201d41cb892e81d732ec0e4894c81cf32ec0e4801f07fa253465740e5879232f4627876719020a8c15680e394fe32aa069c4cb09ae320426e8caf030210fc3108cb91976007410986570e0222dc66040c380ca09bc05d8c908173002c0048b8104d206542f88166816b079c3c2854f0c6502ce0f389bf0016045a04fcb6d181a092c697409d9d0632da04dc19f1901026619689830b4102160fd801f010a33042ed85850c8632ac4ac8cbd0c3e030429b86810f2a269c2b74085803e2e4c65d821f010a0a8c16987711979021600f844517250086010809917f60934655808504262e4c22a84af09760c5204cc02102be2e4a010c02101ba32f2010c02117f62b2c0f78ca1002632ac30f88150127215c660408594420cb465d80850c3e32f4269828f055a2fec05987c91725021632380fc80fb2c3c319407796d2144461c407591123152038c395071a294a035cbfb055232aa025c0fb017100e603f8caa803f03940388039142e0674035801f0096281c03b853f14a22cbc054807d07ae01d203ec04b0072281c29f8a1702a601dc0ce80e500e201ac5288b2f0152001c66c404b803e01ac01c819d1276285c03880e50126169c02d85d314a227e459683d90096)) (q (ReplayFast.packedGroup 6 0xf2405e819f195d0306041819f002a01f4058c065015f01c4650407d8d060f2403e8df7098a15dc0ed86d70a5101f60f3861f000a0f2427284b30d5236a2027c07119c2013c0cf80130c3e22dc6a281b51a1d005600a8065016202bc1e48caf0d0601f2057c009015d02c6057801500ca002465b40af802a187c032868300e200940588cb718d62f7461f8ce1069e22dc0b58347000a117416d811916e204540578c1281631a0c01280150c3e01c405888b708ba1fe422d80cd018233ac4588c5e8183187c0028119019a01c43fc82db01821e5463240c18d06045406480c0819b1a0c1e48c4a81931a0c1e4816b10a203ec66840c197e2110460e40b1802a01945e48c55186601c40328ca108821e4c66040af81f62142031c61f0f2d00fe654894d1959005601f801500e2018c055ca3d1941018e01f801500e213bc1e48063007201fc075816c814f01c404bc039199d018e00a807100c6328419788d71869018e00a86830792018c04b8cfd195d025e00a8017014e0bb40a78c4280c70d0400a80170d060f2404b8063014f01f465b406380e237d4031409782ce32ba01fc009007d01f64a68cba807f00fc277807d0106025c05e809d8c4606646ac409789de00fc0418cab186602561b58cbe810701c4650808180e228f203ec071191601ec6148c7d06d6321a01fc4ef079201c40cf803f00e63354143807f01f101ce63f82c9191100fe0cf83c900e60a1c03e807f007d01f60388b6b19c901ce143807102d900fe64080ed007e32ba038c01b0c46019464c8073003601c403a8001126e084c311833e80eb04845e94073803601944e280710036188c03982b517c901ce00d86230c8231646aa40718036019409a80710c46190462c8c091aa901c6038801b0c46345c320868b0c2a20b46bb8aa31ae501c6034864718b201c400d80590742188c10a8d551a2e1c64436832d0aae1a446bb407180d2191c62c801b00ca242409a4069920e006a031c0bd17ce02f412a81711891011e1bb8928808317d43018594806f35443dd8d428037048c00d402592ca172c26440218c42145200dc021003632dc65c8025006e2fec0238caf0c3a32ec0318cc1008231543208659197e32ac0388c8110ee01a2038c7530d961eba034ca411725010600d8cb70042010465c4063808e32bc26680248083011c65780410049011e01b8bfb004232e400d8047196d00de00d8cb700c632bc01b801b196e01a462a8021075e32e2034c06900c632bc00f8b93003632dc224807119020b3c41b407180d2018c657801b196e007c5c98449004a0304109883680d3009415182cb05a6320429c820e80c7009400d817905aa14042518063003e388c23885b50272032406682cb0ee9018e0108cb9004a0b5421f801b00d232da012c01b196e00945c9806300db113465d4063803632dc0108cb900c601a61d78c5480c7008465c8cbd004a2e4c03484d717f6132c03683dd06da282c0318137019203341e18a9480db006c65b802100da32e2034c01b196e008465c806900db27046604069804232e400d8cb7075e31540128b9307ba0db4031896d0279018e109804582820112012ccbd004232e400d8cb7004a32bc0178c55003e2fec023c7b7006f111c65d402f8eb232da012c021197232f400d8cb7004a32ac1b48cc10abe1d5c5fd801f032e3152012ccbd004a19040418c80804b008465c801b196e1884117890b198238ac26b8bfb003e0382010c01b196e00841e48025172601c403a4025806a0084012868b005e188410c8a7f07e62fec15182bd099608246c08c54805f0094345801b196e008465d844d005e2fec4128d9c805f32ec640802107921f1c65e4025995600d401083c9197a009430986110d0e04b4640802f17920004195800716c22fec61980d301c900be0108059097e2d84660801b196e32ec22688890f4a04ac62a4025968a008600d8cb7195e00845c9802501a232f2010ccbb006e0082012c02517f632bc26e802e806f32bc00d8cb7006e00fe4748b92806f006c65b813100e100ce3d585650145009665780251726006c040402f80360272012c025004232ea012c01b196e02bc0384021803632dc6578c6300e9006e00d810b0042191c5fd802f004a155c436806919561f7465e402f8036042c01082251982191c1968719144232ac1a28c550b0207940b9813c804b042c010802507a632f2012c10b004232ec11286911981006e01080250b02042c00d86fd1792011c017822501622e4c6578c8119761fb45b040258042011c08582250c8e21b40348cbd004a1bec0588c811976334c65540258c8e10ec0108047005e389423a8afd00c617ec078806c8037191c0108003008e006c0318b0b00da12942408225004a0f1410640258042011c3238003003601cc0318b0b00da128c2538001006e00fc3a08033004a1ad420f403380661d14063406d8156016a01fc003000200bc323803f02ad006e0018001005e17cc0ab801a808f00841e98095004208940368001003e191c03e84e70192032c1cb8047041a1e7c1c182e9169a19e2023c07d0042011c1748745084200ca03ec07d00410256010806d021e01f603180fc80e701a422b876880db042c0108073001a01b40ba8575012a007c0798b0b07960f1c273851d02121a0c06586cd039e0f5c0c9847a80e7) (q (ReplayFast.packedGroup 6 0x130402b81d1003200fc0bf8a7f02a6384c30782811b22120a054c1cd05822ccc06380cb0c1e04cc27382650c0901660cf80590012048202cc05908ba034c00580cd05f60bdc0bf80d70662122c0a480d50152015a06bc00507220b7206ac0d302fe033417d807107c209441ba81530c7a1c42069c0cd05f60bdc15e82c30819024e1ea83d705fa024a068c005044e108c0f3861b0236089a027c04f019b38e472b8b31033d013e038804e818739ec6dc40bb87ae0f7c1ba8dfe81530e3c0a9404f80e6333a021c6830086013a050c77b0405025666088571941024e16f8320811f09ec05088d08107001c00a407d9bfa163426486830bce143457c8549044d01ce005801480df07841be40678c36067a030c1051cea384c5318af11c1a0f6444b40558caa103c1fc403380e2079c2398e13113e2bc2016c19f004a0b8459a4025937e206c2394015817601c40128b97002a035c0168849044a0ef2016c0bb00e200945cb8b89068201f43d98bb0804b005406b802d00fa0a1c0388009044a0154019801f02321fe416d8715004a019c03087950c1e01bc2ab8847099101be037808f17c101be6c6806e80cf01c46728bcd19d6317c5018ce680c318443ca4025804a063c2e5809480670054019871b002a00cc01680d7001201541438005044a01f4038845f00ce2d8c5e68bff01f601cc1968b2f015201843ee8ce680c300143418257150204541db83b908620182039c45f0b02212409e813f009a056435c8a830382016c16c84e51bed019e00a80330b022124016800501ae01f4112885700ce030c5bd406781ae00540418033802a00b4002828701ae002403e822500e21fe401980670aae01cc0378d8d17c2116c047cbe30d222f9a037c09318e900ce22f803280cf0a1c00a822500e21fe4016800500120154033843f00de132c00a828701ae00b40028009005601f43d983ff1a6901be00a8287005a001406b80090056015426384c30c260f6c2a281da80ab00142b482751156130a019c287044a01c43fc85fd006610e421b860f0aae01bc02a8213040201ce0388bcd1b1a317a037c16307362982019c5fd00de12842f6402b80e205f423183350ffe04ec03384ab093e27f46fd4015805601c401680d7002a3354310807d03ce06fc08f8ce8805700b405d80d7002a00ac5d388e701262eca015c02d01ae01cc019808f00fa0a1c03888b703ce1364049899b12822dec3fc85770056030e1448c1c811f035c00a803310ae22dc69b40338c36035a00ac0bb005a01f400a8033175235040028b71011e31ac00f80d31825023e03e8033005a035c05d8ba900122f740388ce1002a3504002834102d61e5c33287a3024e18441098c130282023a019c02d000a00ca039c005005900ce00a80bb00e600b403e828700e200cc5cb8ce716c600245e6837f0186007c0698bfe818701c46758c5f0ff222c2019c02d002a0fd406b80bb00e601f400480cd06fe034400f80c30c22215c3ca80d5183a0ab401940c3929a030c6a78b19182d034606b807d050e01c43fc87950c2225346a98c6f08822f82066c0cd0c221a1c1de40cd929a2eb205dc0d1116e035c07080d10c4202ec0668d2c817702ec07086211a620344016800907ca22a446540e181a21a1c039861b044a182464840d7833e00b205dc07300e202ea068c07101a201cc05dcc8b005a01f405d8ce881a300b40688d5900e6326c016807d01770bc459a407383ee00b2019c07116f61c743b68c1c805b01cc040807d006601cc05d815d02e200b40e28b8913ca2e0a016c17102ba019414380d7003e00b41e9831681af0e0438482ab07a631c205dc06500e2322c00b80910b02057462640958bba2bb2041c8490f2901ce019807d00e23284064834301c100ce03e808300e632dc05d8c81012a00cc62a8a65172601c44ce858319761f64196861b0ad604f2019cb9303fa00cc657409580e6020c03e80d7012a3152070c7b3197d035e03980bb1902020c00f8bfb01ae33041a188570fba187c65e40d780e632dc65d8687131e26742c1894d0a8232bc1e48442817701cc03e8015197a21c465f4073810601f403282ed01c201cc0ae84ef003e37d405e86f1183901ce0328083192201f41768df501ae326c3ed868717ea02ec03940e180fa0bb403280831bea035c3ed83ad17ea32445c68c9b00e61a1c30440d780ca035405e8015192d035600a8d5681a70ab43b640c180ca186c060402b803e00aa068c093033d033612288b68193089466040c190ae02765078cc08127079c30d8aa680fb01c461a807d1866019461680bd0332312203ec19f0c3601c461a8c470c4630cc0cf81e7154e22dc624407399020174647404f802a002c47d861f00ca00fc1e480711982013c6548857193d013e0a88c6300ca32ea01fc0130792067c01f807119aa0b24657403f80e20a1c0cf816d00e6020a00ac04f0182005401f8013033e01ce16480e6807f0054009801501820b2434183c900e2067c039882f1961005600a809d00fa013c04e80650d060f2401f809d0182187c03288fb0125030e4a68d52813b0054060809d002e30b464680c319360d0c42180c88187005c34183c90db6030c064c0091901027604e80bd10a6067c0688caa813b03240cf809d19560334068c53117f5033600f8535172503261e48d05187a) (ReplayFast.packedGroup 6 0x32dc0108b610082146465d40078032001c37d402180321bea003c05d0036328410d861900ba00cc65b8021197a001c6f1840909ee1724045803118a9001e02e8021197a18fc30c80190832001c0188c550116036c300403180620e1c66080279b4e00e2003c007167602443a485c908c215ec4258165004d008602e84cd05aa330408b8020806701745b0802300ba00fc0198bc9007a010602e806c806701740038c3300662c9401c403f80ba32fa019cdd10ed6157c3448cc0804701740214019801a00640cf801f00ba06bc2778cb70046001c02188050f05008e019843f0032067c02e81af196e007c277802300ba007c00c819f0c3200fc0d784ef006610fc0208cb70c7a1c8c4f98670808306bc65b85f10c32006c48d88891982369c31e872306de07fc00d891b035e32dc334867f04c60edc01185f1104a2b9a019c01f035e0064277819f00ba32dc70e84cb13aa010a00cc00d003e017400d8621082a06ac525803f0be200640048dd503ce11cc00580a505a60b043d880331432149c12f8729137e371c1df804102021a342f0865b105901063948a310b9e1bda019cd85018a0aca00cc05d008233040a38621007e17c41458cbd003e006c0568c550bf200cc00c82c1068e260c6ed404180ba188401f81ab082a292c00f83b1196e1c9c02084cb0086275462a4043801a1252020c1470be20a2c0c0843f13e618f40c0843f0ce203bc41286f6807f136405f83e90f9500ce006801b05b6040445e803304da3144652834504cd00ce00688bd0202006c64e801b05b601244be8701195900660558bff136a067a00ac0131979003600a801907d601c40068a3d0031003600c800d1672005400c83a100e2354c672815517c100ae22384270047222466040198046010400c803f0d06010c65b894d008d008e00c8cbd0082008c006821d0056006401f8cb7009e2dac019403f8082013c00c803f0c7e316465e80c90032008c38089050df500fe011800d003218fc62c8cbd044a3304026803f003e2a7c62a404f8086011a026c0230fae0032021c02300320f2465e800d035212bc02181af0979010e02180190c3222dc660800d19760e8c6554043803232dc00a8bc9079232f430c88b71982003402182b119762aac380821d1c521ea40268cbf0ca60ccc19e824308f2367c3678698809b1c04216855718ba1a72021c619146600fe00c8bfa805720fc006c04f0032005400b806517f600346578cbb005632f426e8559002a005c01f8019009e01945fd802b197a010c254803880870064032803f16320272015c0150086005a006c015002e1884026868b07e6138c2748a7f05720af41e4807111fe0164006816f00ae0bf471c834d0c163a2c28f805b09b600aa006c019002a005c25f800c80b3006400a8017009a12fc3108a7f05720af41e4800d0d1605bc2098056809b00540268016809f0054027801680a7315400f8b92809f27c4026c065003200cc060803e80930d0c1a38c52807f00640584015807e01c451e8014807f0054041807e802b0054020402184020d1c62a401580460054041803f0d16008400c876b1901005600a8083007e1a2c0118019004220bc5c5402181060064010862101c6008449680190042188402483f30d1632aa024c021079200642658cbb003233041518ab7197900ae33e866e804300640108cb716760054048856908ea129c25285810aea0894244863f007e0f140c84021802a00640108cad172a23a46584021808e2dac01f4015802a001c3458001003200ac02480650c4200841f984cb17f630cc3108065003203945b0404980320124640804900820124345882f004501261648080805701c42cd802b003232dc0208b6b008f00646574041803232ea015c0010032024459d8489079629d42ba858114d600ac00384e7002a1a2c5a686c5064201240c8826104a6182c7284015800e005401fc8f300670064655402b8032001c00a80a7000e08941e980910b0215d4244863f003201c434580bb064200ac15e846904c219c41e08ac91c7100ae038868b017600645088093060d008e0578019803200140048023006601cc0388b9f199e2da468980751a0a115451a40238032067c0f380090c3622dc021816f00e2002c53181bf0056005461c84eb004626fc68c8d151a2601d44dd801f008e1c041df8c650ff223e2019c019033e002c019402b84a2097c0cf8071037a298c0df8e0d1376008e005802280532a0c16c4023807e002400c819f00ce001400a80410c2622dc021853b00e226fc239824104be2bc401483270046089c331840f009a00ac3598439087e013c1fd8ccc809f0fec050404d8032067c01f89bf04be11cc014832700e2019c45b8b2d00120014151804d01a2076c2fd85f300fa09a40a080150032014a026c059099600fc00c819f08e60e54021853b00e22bc44df825f0482005403388b70012060402680e9009e01e468c405980320014151801518722da43b38c0680a730e45b480b7180d01060cf8067007e18544df847304be19740118028807f00640cf804300160c1200cc68b0016033417d82f700b2006401f819f0982002400281d303a2015c29e80c30152031c14980b9047a0df473a860f0082120c235857700a61bcc04740c7801601640cf80cd0d16074c17b8005018602a4004853d05f6)))) (q (q (ReplayFast.packedGroup 6 0x10940008065000e00b41d4817b1a2232ac5b4804313a2103c0f380a5044e2304008404380ca00b40048caa805f00bc0218045805a3452021c02f1a6618846aa8031801a35240018ce703d622046ab402f801a001c0178c0d1a5e143c69b8643005a146c682402f884a00040328621005e00c400b8009008600b45b48d13180e2f4c2878d1907622e7c10f81431641010e0018ccf011a2ffa00bc065002d00c60328621005e00c45fd850f0083369c66040318c420062017c00d000632e46718c150f46344400cc0190d4100ae0018029805a333a00dc00717f5005e0168caa800300140078001195e32dc001802d012e1d4465e800d000a037465c400f805a01fc0018a3c800300040018005006205b42c984bf0006193400b8005001e32845558aaf00562e4a001c003003600a447940038086006c017805d00ca07ec1b48003002e04d45498a97021a324464d8bf51c4e157c1b384ef075e275425c8d8b0b32123426785c10eed000e00d802f00ba23ac0208003008601a42af801b0c46010c32080890a49010600d83690429000e017806b000605d42ab80430036188c2924003803600bc02e8369087e118c0018041010e31d2020c0430006006c3238623011235543ab84d705621a742b1870118dd000e0178463087e006c02e82f50c8e01940e183670672382c38380df0426121c12d83df05360c1c0018e2d05e62f8a017c00d008200bc00d8007008a01a42c588ea808b006c01780290c8e23cc0448647000e0cda021c00d00832d0400d402f9ae6006a014c01b038600a2016c00d0052001401781c3003600b46748b6319c621d419d402d805a00a2019c2a3007d00c60028028805f001c014802f00122efa017c007005e00cc0188c0c805f003400380290386006c5ff802f182630540cf8c1d0abe0d0c42b86e90c3e2bda019c029000e00bc6098c17001a001c0e1801b17fe30540cf895f1266017c39a8477170a28c412b4031800e00a40e1801b17fe067c143862104da3074266802503a602ca017c0290386006c0cf80070c7e2ffc0178c0d0c4217e413687950f2e3074196803317e500be0068007005e30644ac8c14805f001c014819f119e187c1fb40298052001c475802f055200bc5fb8028805f01ec014c00d0052001c5fd8cb9195e13540178cbb0f7632dc321849a805f010466080311902001c5fd82ad005e32f2020ccc1003629cc6504031803632841a180071afe2fea017c61f00360252014c01b000e00c465e8bfb194200a43d18c54805300bc2ab8029196e00c465e800717f6006c6508cbb163233045388815172610fc10f8201065a011409e402f801a32e40188cbd000e1d5c5fd4029801a32e40188cbd000e2fec74c8031050e006c6508007197a2fec1568a731982137c62a852d013200bc0068621027a056c0ac852f02e600a46ed40318082003465c80310c3a32fc47a8cb7035e2e4c6838857190101062668cc0807f067c146803d85c2009200cc19f03ce186c0df8a63134a0a5400c40338b0a00be284813c8057390c3e8891d1d420c3c1bd83a50e25008617d8019833e00844df40078032001c0cf81c30036375423982d302de2bc2003c019033e37541518007059a186c0d5802b00dd001e0068019033e37541608d110032001c0cf8dd5058200bc16980dd1a29001e00c819f1baa0b040038d04805f00640cf8dd50582001c0178d05005e00640cf8dd50582343c0068019005e00cc0cf8dd505820b4c45d8d10806700640cf8dd50582007c632802f8032067c6ea82cd0c3606ac03782a300570a3417082588043097c0f44019803201ec0178019017a00ac31180211a2e35646bb82210df6007c1c4402f8032001c6b98019004223cc01580190c4600bc0dd8833079900be0158019017a188c6a18d590abe20cc5bc802f0f561bea017c01f000631cc06c80fe805700345a08019803600840038ca1007200645c9801f18aa00ac64082390cc900ae006801b1942007c62a8341197232bc01187950c1e187c2a14023803e315400d8ca10046018c65e4019801a32e40038caf003200cc65b4019801a0064640801b1942008401c8cb9000e32bc0428c5519760d043ec4023801a32dc6578cb9143a2e4c00f802f18a900860068021000e008c0158623059201ec4838d4b147a02f46ac855f026200ec6aa402b800e008c0108043196e009c0158b930067028c47b8cba805732fc65b8031000e008c00f84ef005632ea013c61b0026268465e8cc1143a134c5a380528043001c01080239ae632ba010c00d0c7e022401180210c460b240d0807b042a352c6aa8b79147a134c5a38c73139a382a011c023004e000403280170c46001c6b988671aa1009e006802303420b2431180071ae628f410a86fb1a96191c044801f1aaa24946394023800e32bc010c0430c7e02242a14019800e14d46574007801a017400d8019000e0014010861907e210744188cb919422e4c21f8179099632f4011802719822d1c62a89c1196e022c0a64023803615746504021800e001402e8c8105d6001e003819f0032079c005819f0c42017400d8e1305820182003c00700ba3204006802300420174180808b18aa17c40a385e500620064145803319821a341a382c108b100ce242863f0e4615e433882af0ded008602e80210063006c650402180ba) (ReplayFast.packedGroup 5 0x79c0058060803300b46894009801a00440328019001232dc65c8caf19761eec5fd8027004632aa004c00d0032186c00b8011000a079c00581bf0546002400d80ad004a0b8418d809f051a00dc1be84d505f6265c61c401b8022006c0038c12803711cc10981e7003a006c0038c16803b186c0df8019181a0b04023401b888e01541fd4009801a186c0f381bf054600440058005003234f46a38d2f16e631042238009182a0b0400e40098c36079c0df82a3001202942398213000a02dc0a0865500a219cc05a4019801a005c032801b1972079c00c8e130066344200ec00d1a22005c00f84df18d9006e00b801100ca006c65b81e70032384c0198d0e8037186c00b8065003a00b401c8013197a010403281c70035007600281e71c260a8c00c8021005a00740184021801600640f38e130546005c01f8c38803b2da43b384d71a2a145c2668d188033186c0f38a63134a00841be4017800600a40018017000e2ffa00bc003002e33540098ce70c420044670800d0006338c6d3852a802f00340328003194200446708ce307ea005c4d48ce70076157c675802b05fe33a45508c34802f000c00c40118006005c0088019802600a2008c02d002e010c009802f003200445cf800b187217e468284d5132e345a008c0170086004c0168d1300223194017842500022da400c80ad000600d43ec832d02be34140048509001609a461c83d507b208ec00e4043805a005c0098038805f00b400380170026301a00cc00d0031005e00680170033019465c802d0032344200bc017008600bc00884250002000c01680311a2a333c5b48c6509ae12dc0058557187201dc067804a808700bc0168d1501ba3412018c0070061005e00b802f884a0004032802f008632fc00181e7001635546748b791906311c60d84d7004a0b840258757159a05042ab81690271010e001861b0086132c02289a503ce320c39a88cd03ce186c6c28e131cea05845784045899601940018cbd09a6135c6578bfb1b0a1482021c065008632f40228cbb00ca33043808697000e1b0c3d68bfa808700bc00189a503ce002c6418997186a31145f8802505f61d5c2ab8009011605bc0ca8378805f00440328c5518e231cc0038bf309ae002c4cb8c2680230034008802f002600b4688402f802204742128001000600bc00b8043005600b40038923180e1fe40058076808700bc0218047805a3412021c007005e004401688cf180e2bcc68c4031805a301a017c013002300440178d550c3600c2017c00d002201940178019197100be017801100ca010c4928cc1008b186c44040438022006630d801880230034022802f07ea)) (q (ReplayFast.packedGroup 3 0x2e1a000c00d002200b400c8015000234f4688844903ce320c60a87e900263522000c015003200b400880010036343c609800b0296350c61f8aa11a81006e00a801b0032000450e8013136a306200dc0310003006400084d51d060062000c015002e00440008b711a86002c0128125187d00560068019005a005c0088065196e32e401c8a1d002900660068065003232bc310802d002e00e465c8011196e145c02040198032003400d8017000a079c0058c83007a027a00dc0130c42002400181e708e6298c0b7823a8033006400d801d005a34140068d110f7600c200ec011005a343a00dc02d0012019465586210006) (q (ReplayFast.packedGroup 1 0x328404d8cbb043a001c0168bfb007206c43c082b1025d00060008009000a001c5c24005801a00240328001172600145a58bb11756005c0058025024a) (ReplayFast.packedGroup 0 0x3c000819f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33857 : (runProg 6 (evenMask 217) (s33857,get4 s33857 0) p33857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h35 h50 h51 h57 h67 h99 h116 h118 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s33857 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4737,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6108,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1749,Z7230,Z1749,Z1749⟩,(R u112 Z2480 112)⟩,⟨⟨Z354,Z5063,Z354,Z354⟩,⟨(R u96 Z1242 96),(R Z6330 u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2006 119),(R (R Z7492 u35 35) u99 99),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u113 Z2924 113)⟩,⟨⟨Z590,Z5280,Z590,Z590⟩,⟨Z1407,Z6566,Z1407,Z1407⟩,⟨Z2182,Z7686,Z2182,Z2182⟩,Z3163⟩,⟨⟨Z749,Z5749,Z749,Z749⟩,⟨(R u32 Z1523 32),(R (R Z6876 u118 118) u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2339,Z3566⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4792,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1114,Z6160,Z1114,Z1114⟩,⟨(R u116 Z1864 116),Z7275,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u113 Z2558 113)⟩,⟨⟨Z395,Z5104,Z395,Z395⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z6384 u118 118),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),(R (R Z7569 u35 35) u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2978⟩,⟨⟨Z622,Z5429,Z622,Z622⟩,⟨(R u96 Z1446 96),(R (R (R Z6594 u35 35) u99 99) u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2236 u99 99) u123 123),Z7715,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5871,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1572,Z6989,Z1572,Z1572⟩,(R u48 Z2363 48),Z3684⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4903,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1148,Z6206,Z1148,Z1148⟩,⟨Z1925,(R (R Z7363 u35 35) u99 99),Z1925,Z1925⟩,(R u119 (R u113 Z2720 113) 119)⟩,⟨⟨Z498,Z5164,Z498,Z498⟩,⟨Z1341,Z6454,Z1341,Z1341⟩,⟨Z2121,(R (R Z7604 u35 35) u99 99),Z2121,Z2121⟩,Z3006⟩,⟨⟨Z671,Z5541,Z671,Z671⟩,⟨Z1483,(R Z6680 u118 118),Z1483,Z1483⟩,⟨(R u112 Z2269 112),(R (R Z7773 u35 35) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3333⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6020,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1605 96),(R (R Z7059 u35 35) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2406 48),Z3787⟩⟩,⟨⟨⟨Z320,Z4971,Z320,Z320⟩,⟨(R u119 Z1194 119),Z6284,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1955,(R Z7432 u123 123),Z1955,Z1955⟩,(R u119 Z2822 119)⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5236,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1360,Z6502,Z1360,Z1360⟩,⟨Z2162,(R (R Z7652 u35 35) u99 99),Z2162,Z2162⟩,Z3115⟩,⟨⟨Z719,Z5692,Z719,Z719⟩,⟨Z1506,(R (R Z6809 u35 35) u99 99),Z1506,Z1506⟩,⟨Z2313,(R (R Z7825 u118 118) u123 123),Z2313,Z2313⟩,Z3452⟩,⟨⟨Z1016,Z6058,Z1016,Z1016⟩,⟨(R u96 Z1649 96),(R (R (R Z7140 u35 35) u99 99) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2453,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4745,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z1089 u69 69) u81 81),Z6122,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1761 u66 66) u97 97),Z7241,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u112 Z2484 112)⟩,⟨⟨Z360,Z5068,Z360,Z360⟩,⟨Z1255,(R Z6342 u123 123),Z1255,Z1255⟩,⟨(R u119 Z2019 119),Z7502,(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u113 Z2937 113)⟩,⟨⟨Z595,Z5303,Z595,Z595⟩,⟨(R u32 Z1418 32),(R (R Z6572 u35 35) u99 99),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2186,Z7694,Z2186,Z2186⟩,Z3175⟩,⟨⟨Z764,Z5806,Z764,Z764⟩,⟨(R u32 Z1534 32),(R (R Z6937 u35 35) u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2343,Z3615⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4807,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1122,Z6174,Z1122,Z1122⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7307,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u116 Z2671 116)⟩,⟨⟨Z404,Z5116,Z404,Z404⟩,⟨Z1315,Z6404,Z1315,Z1315⟩,⟨(R u112 Z2073 112),Z7578,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2988⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5455,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1456 96),(R (R Z6598 u35 35) u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2240 u99 99) u123 123),Z7731,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,(R u119 Z3257 119)⟩,⟨⟨Z883,Z5907,Z883,Z883⟩,⟨(R u32 Z1576 32),(R (R Z7001 u35 35) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2377 112),Z3715⟩⟩,⟨⟨⟨Z288,Z4912,Z288,Z288⟩,⟨(R Z1173 u55 55),Z6224,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1931,(R (R Z7369 u35 35) u99 99),Z1931,Z1931⟩,Z2748⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5185,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1348,(R (R Z6460 u35 35) u99 99),Z1348,Z1348⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7616 u123 123),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u51 Z3016 51)⟩,⟨⟨Z679,Z5583,Z679,Z679⟩,⟨Z1487,(R Z6704 u123 123),Z1487,Z1487⟩,⟨(R u112 Z2279 112),(R (R Z7779 u35 35) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3341⟩,⟨⟨(R u51 Z954 51),Z6032,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u32 Z1628 32),(R (R Z7098 u35 35) u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u48 Z2410 48),Z3828⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5001,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1210 32),Z6294,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1968,Z7452,Z1968,Z1968⟩,(R u119 (R Z2834 u115 115) 119)⟩,⟨⟨(R u67 Z546 67),Z5257,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1371,(R Z6528 u123 123),Z1371,Z1371⟩,⟨Z2167,(R (R (R Z7658 u35 35) u99 99) u123 123),Z2167,Z2167⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z724,Z5704,Z724,Z724⟩,⟨Z1510,(R (R Z6830 u35 35) u99 99),Z1510,Z1510⟩,⟨Z2326,(R (R Z7846 u118 118) u123 123),Z2326,Z2326⟩,Z3460⟩,⟨⟨(R u116 Z1022 116),Z6074,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u96 Z1653 96),(R Z7153 u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2461 48),Z3877⟩⟩⟩,⟨⟨⟨⟨Z158,Z4760,Z158,Z158⟩,⟨(R (R Z1094 u69 69) u81 81),(R (R Z6136 u35 35) u99 99),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1843 u35 35) u52 52),(R Z7255 u123 123),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,(R u113 Z2508 113)⟩,⟨⟨Z375,Z5072,Z375,Z375⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6358,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2039 48),(R (R Z7531 u35 35) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2958⟩,⟨⟨Z607,Z5309,Z607,Z607⟩,⟨(R u32 Z1425 32),(R (R (R Z6581 u35 35) u99 99) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2193,(R (R Z7698 u35 35) u99 99),Z2193,Z2193⟩,Z3182⟩,⟨⟨Z773,Z5816,Z773,Z773⟩,⟨(R u96 Z1548 96),Z6960,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2347,Z3619⟩⟩,⟨⟨⟨Z187,Z4821,Z187,Z187⟩,⟨Z1129,Z6184,Z1129,Z1129⟩,⟨Z1900,(R Z7315 u118 118),Z1900,Z1900⟩,(R u116 (R Z2675 u115 115) 116)⟩,⟨⟨Z472,Z5141,Z472,Z472⟩,⟨Z1327,(R (R Z6416 u35 35) u99 99),Z1327,Z1327⟩,⟨Z2084,(R Z7592 u118 118),Z2084,Z2084⟩,Z2992⟩,⟨⟨Z648,Z5495,Z648,Z648⟩,⟨Z1474,Z6618,Z1474,Z1474⟩,⟨(R u48 Z2247 48),(R (R (R Z7736 u35 35) u99 99) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5956,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1581 32),(R (R (R Z7007 u35 35) u99 99) u123 123),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2387 112),Z3758⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4926,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u119 Z1181 119),Z6240,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1937,Z7411,Z1937,Z1937⟩,(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨⟨Z512,Z5203,Z512,Z512⟩,⟨Z1352,(R Z6476 u118 118),Z1352,Z1352⟩,⟨Z2143,Z7636,Z2143,Z2143⟩,Z3075⟩,⟨⟨Z697,Z5603,Z697,Z697⟩,⟨Z1497,Z6754,Z1497,Z1497⟩,⟨(R u112 Z2286 112),(R (R (R (R Z7789 u35 35) u99 99) u118 118) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3397⟩,⟨⟨(R u67 Z970 67),Z6040,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u32 Z1636 32),(R Z7116 u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2430 112),Z3832⟩⟩,⟨⟨⟨Z334,Z5028,Z334,Z334⟩,⟨(R u32 Z1218 32),Z6306,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1974 u118 118),(R (R Z7458 u35 35) u99 99),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u119 (R Z2839 u115 115) 119)⟩,⟨⟨(R u67 Z556 67),Z5261,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1376,(R (R Z6534 u35 35) u99 99),Z1376,Z1376⟩,⟨Z2171,Z7664,Z2171,Z2171⟩,Z3147⟩,⟨⟨Z738,Z5720,Z738,Z738⟩,⟨Z1514,(R (R Z6848 u35 35) u99 99),Z1514,Z1514⟩,Z2330,Z3514⟩,⟨⟨Z1029,Z6090,Z1029,Z1029⟩,⟨(R u96 Z1657 96),(R (R Z7179 u35 35) u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2472 112),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4769,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1100,Z6143,Z1100,Z1100⟩,⟨(R u116 Z1858 116),(R (R Z7262 u35 35) u99 99),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨Z382,Z5093,Z382,Z382⟩,⟨Z1293,(R (R Z6368 u35 35) u99 99),Z1293,Z1293⟩,⟨(R u48 Z2048 48),(R (R (R Z7537 u35 35) u99 99) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨⟨Z616,Z5389,Z616,Z616⟩,⟨(R u32 Z1432 32),(R (R Z6590 u35 35) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,(R (R Z7704 u35 35) u99 99),Z2208,Z2208⟩,(R Z3208 u118 118)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5859,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1558 96),Z6979,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2359 48),Z3660⟩⟩,⟨⟨⟨Z262,Z4868,Z262,Z262⟩,⟨(R Z1144 u118 118),Z6192,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7344 u35 35) u99 99),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u116 (R Z2679 u115 115) 116)⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5146,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1335,(R Z6444 u123 123),Z1335,Z1335⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7598 u35 35) u99 99),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z2996⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5505,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1478,Z6642,Z1478,Z1478⟩,⟨(R u48 Z2255 48),(R Z7752 u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5986,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1601 96),(R Z7030 u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2402 48),Z3762⟩⟩,⟨⟨⟨Z300,Z4945,Z300,Z300⟩,⟨Z1188,(R (R Z6260 u35 35) u99 99),Z1188,Z1188⟩,⟨Z1948,Z7416,Z1948,Z1948⟩,(R u119 Z2815 119)⟩,⟨⟨Z531,Z5217,Z531,Z531⟩,⟨Z1356,Z6494,Z1356,Z1356⟩,⟨Z2151,(R Z7647 u118 118),Z2151,Z2151⟩,(R Z3101 u123 123)⟩,⟨⟨Z705,Z5658,Z705,Z705⟩,⟨Z1501,(R (R Z6770 u35 35) u99 99),Z1501,Z1501⟩,⟨Z2302,(R (R (R Z7796 u35 35) u99 99) u123 123),Z2302,Z2302⟩,Z3436⟩,⟨⟨Z992,Z6048,Z992,Z992⟩,⟨(R u96 Z1645 96),(R (R Z7128 u35 35) u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2434 112),Z3861⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5058,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u96 Z1232 96),Z6318,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1981,(R (R Z7481 u118 118) u123 123),Z1981,Z1981⟩,(R (R Z2865 u52 52) u55 55)⟩,⟨⟨Z565,Z5266,Z565,Z565⟩,⟨Z1389,(R Z6550 u118 118),Z1389,Z1389⟩,⟨Z2178,Z7670,Z2178,Z2178⟩,Z3155⟩,⟨⟨Z742,Z5743,Z742,Z742⟩,⟨Z1518,(R (R (R Z6854 u35 35) u99 99) u123 123),Z1518,Z1518⟩,Z2335,Z3531⟩,⟨⟨Z1036,Z6098,Z1036,Z1036⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z7217,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,(R u112 Z2476 112),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4742,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6110,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1755,Z7235,Z1755,Z1755⟩,(R u112 Z2481 112)⟩,⟨⟨Z356,Z5064,Z356,Z356⟩,⟨(R u96 Z1244 96),(R Z6332 u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2007,Z7494,Z2007,Z2007⟩,(R u113 Z2927 113)⟩,⟨⟨Z591,Z5284,Z591,Z591⟩,⟨(R Z1408 u123 123),(R (R Z6569 u35 35) u99 99),(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨Z2183,(R Z7687 u123 123),Z2183,Z2183⟩,Z3165⟩,⟨⟨Z761,Z5760,Z761,Z761⟩,⟨(R u32 Z1531 32),(R (R Z6892 u35 35) u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2340,Z3589⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4799,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1115,(R Z6162 u123 123),Z1115,Z1115⟩,⟨(R Z1866 u99 99),(R Z7276 u123 123),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u51 (R u49 Z2590 49) 51)⟩,⟨⟨Z400,Z5106,Z400,Z400⟩,⟨Z1307,Z6392,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z7571,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2979⟩,⟨⟨Z628,Z5430,Z628,Z628⟩,⟨(R u96 Z1450 96),(R (R (R Z6595 u35 35) u99 99) u123 123),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2237 u99 99),(R Z7716 u123 123),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u119 Z3251 119)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5872,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1573 32),(R Z6990 u123 123),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2364 48),Z3688⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4904,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1151,(R Z6214 u118 118),Z1151,Z1151⟩,⟨Z1927,(R (R (R Z7365 u35 35) u99 99) u118 118),Z1927,Z1927⟩,(R u113 Z2724 113)⟩,⟨⟨Z501,Z5167,Z501,Z501⟩,⟨Z1342,(R (R Z6457 u35 35) u99 99),Z1342,Z1342⟩,⟨(R (R Z2131 u73 73) u97 97),Z7605,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u51 Z3007 51)⟩,⟨⟨Z676,Z5558,Z676,Z676⟩,⟨Z1484,(R (R Z6684 u118 118) u123 123),Z1484,Z1484⟩,⟨(R u112 Z2273 112),(R (R (R Z7774 u35 35) u99 99) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3335⟩,⟨⟨Z936,(R Z6024 u123 123),Z936,Z936⟩,⟨(R u96 Z1606 96),Z7071,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2407 48),Z3789⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4979,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1195,(R Z6288 u123 123),Z1195,Z1195⟩,⟨Z1957,Z7434,Z1957,Z1957⟩,(R u119 Z2823 119)⟩,⟨⟨(R u67 Z543 67),Z5241,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1362,Z6506,Z1362,Z1362⟩,⟨Z2164,(R (R Z7653 u35 35) u99 99),Z2164,Z2164⟩,Z3121⟩,⟨⟨Z720,Z5694,Z720,Z720⟩,⟨Z1507,(R (R Z6820 u35 35) u99 99),Z1507,Z1507⟩,⟨Z2314,(R Z7830 u123 123),Z2314,Z2314⟩,Z3454⟩,⟨⟨Z1017,Z6062,Z1017,Z1017⟩,⟨(R u96 Z1650 96),(R (R Z7142 u35 35) u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2456 48),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4751,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1090 u81 81),Z6128,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1762 u66 66) u97 97),Z7245,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u112 Z2485 112)⟩,⟨⟨Z366,Z5069,Z366,Z366⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z6346,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R Z2025 u99 99),(R (R Z7503 u35 35) u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R u113 Z2939 113)⟩,⟨⟨Z599,Z5304,Z599,Z599⟩,⟨(R u32 Z1419 32),(R (R Z6574 u35 35) u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2187,(R Z7695 u123 123),Z2187,Z2187⟩,Z3176⟩,⟨⟨Z765,Z5810,Z765,Z765⟩,⟨(R u32 Z1535 32),Z6946,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2344,Z3616⟩⟩,⟨⟨⟨Z184,Z4808,Z184,Z184⟩,⟨Z1124,Z6176,Z1124,Z1124⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7308,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u116 Z2672 116)⟩,⟨⟨Z405,Z5127,Z405,Z405⟩,⟨Z1316,(R (R Z6413 u35 35) u99 99),Z1316,Z1316⟩,⟨(R u112 Z2074 112),(R (R Z7579 u35 35) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2989⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5459,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1458 96),(R (R Z6599 u35 35) u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z7732 u123 123),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,(R Z3260 u123 123)⟩,⟨⟨Z894,(R (R Z5919 u35 35) u99 99),Z894,Z894⟩,⟨(R u32 Z1577 32),(R (R Z7002 u35 35) u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2378 112),Z3716⟩⟩,⟨⟨⟨Z289,Z4916,Z289,Z289⟩,⟨Z1175,(R Z6226 u123 123),Z1175,Z1175⟩,⟨Z1932,(R (R Z7390 u118 118) u123 123),Z1932,Z1932⟩,Z2749⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5186,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1349,Z6462,Z1349,Z1349⟩,⟨Z2136,Z7617,Z2136,Z2136⟩,(R u51 Z3019 51)⟩,⟨⟨Z680,Z5592,Z680,Z680⟩,⟨Z1488,(R (R Z6722 u35 35) u99 99),Z1488,Z1488⟩,⟨(R u112 Z2280 112),(R (R (R Z7780 u35 35) u99 99) u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3393⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z6034,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u32 Z1629 32),Z7107,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2411 48),Z3829⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5007,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u32 Z1212 32),Z6298,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1971 u118 118),(R (R Z7453 u35 35) u99 99),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u119 (R Z2835 u115 115) 119)⟩,⟨⟨(R u67 Z547 67),Z5258,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1372,Z6530,Z1372,Z1372⟩,⟨Z2168,(R (R Z7659 u35 35) u99 99),Z2168,Z2168⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z735,Z5706,Z735,Z735⟩,⟨Z1511,(R Z6837 u123 123),Z1511,Z1511⟩,⟨Z2327,(R Z7852 u123 123),Z2327,Z2327⟩,Z3462⟩,⟨⟨(R u116 Z1024 116),Z6076,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u96 Z1654 96),Z7155,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u48 Z2462 48),Z3878⟩⟩⟩,⟨⟨⟨⟨Z159,Z4761,Z159,Z159⟩,⟨Z1095,Z6138,Z1095,Z1095⟩,⟨(R Z1844 u52 52),(R (R Z7257 u35 35) u99 99),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u113 Z2515 113)⟩,⟨⟨Z377,Z5077,Z377,Z377⟩,⟨Z1281,(R (R Z6365 u35 35) u99 99),Z1281,Z1281⟩,⟨(R u48 Z2044 48),(R (R Z7532 u35 35) u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2959⟩,⟨⟨Z612,Z5362,Z612,Z612⟩,⟨(R u32 Z1426 32),(R (R (R Z6582 u35 35) u99 99) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2199,(R (R (R Z7700 u35 35) u99 99) u118 118),Z2199,Z2199⟩,Z3184⟩,⟨⟨Z774,Z5834,Z774,Z774⟩,⟨(R u96 Z1549 96),(R (R Z6962 u35 35) u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2349 48),Z3620⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4848,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1133,Z6186,Z1133,Z1133⟩,⟨Z1905,(R (R Z7323 u35 35) u99 99),Z1905,Z1905⟩,(R u116 (R Z2676 u115 115) 116)⟩,⟨⟨Z475,Z5143,Z475,Z475⟩,⟨Z1329,Z6422,Z1329,Z1329⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7594,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z2993⟩,⟨⟨Z654,Z5496,Z654,Z654⟩,⟨Z1475,Z6620,Z1475,Z1475⟩,⟨(R u48 Z2248 48),(R (R Z7738 u35 35) u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z920,Z5962,Z920,Z920⟩,⟨(R u32 Z1582 32),(R (R Z7008 u35 35) u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2388 112),Z3759⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4929,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u119 Z1184 119),Z6248,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1942,Z7412,Z1942,Z1942⟩,(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨⟨Z518,Z5211,Z518,Z518⟩,⟨Z1353,Z6482,Z1353,Z1353⟩,⟨Z2144,(R Z7638 u118 118),Z2144,Z2144⟩,(R Z3077 u52 52)⟩,⟨⟨Z702,Z5624,Z702,Z702⟩,⟨Z1498,(R (R Z6755 u35 35) u99 99),Z1498,Z1498⟩,⟨(R u112 Z2287 112),(R (R (R Z7790 u35 35) u99 99) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3399⟩,⟨⟨(R u67 Z979 67),Z6042,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u32 Z1642 32),(R (R Z7119 u35 35) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2431 112),Z3858⟩⟩,⟨⟨⟨Z336,Z5030,Z336,Z336⟩,⟨(R u32 Z1219 32),Z6308,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1975 u118 118),(R (R (R Z7459 u35 35) u99 99) u123 123),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2840⟩,⟨⟨Z557,Z5263,Z557,Z557⟩,⟨Z1379,(R (R Z6535 u35 35) u99 99),Z1379,Z1379⟩,⟨Z2172,(R Z7665 u123 123),Z2172,Z2172⟩,Z3150⟩,⟨⟨Z739,Z5724,Z739,Z739⟩,⟨Z1515,(R (R Z6849 u35 35) u99 99),Z1515,Z1515⟩,Z2331,Z3515⟩,⟨⟨(R u116 Z1030 116),Z6092,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u96 Z1658 96),(R (R Z7193 u35 35) u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2473 112),Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4773,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1101,(R Z6150 u118 118),Z1101,Z1101⟩,⟨Z1859,(R (R (R Z7263 u35 35) u99 99) u123 123),Z1859,Z1859⟩,(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨Z383,Z5095,Z383,Z383⟩,⟨(R (R Z1301 u73 73) u81 81),Z6370,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),(R (R Z7538 u35 35) u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨Z617,Z5414,Z617,Z617⟩,⟨(R u96 Z1440 96),(R (R Z6591 u35 35) u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2214 u35 35),Z7709,(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5862,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1559 96),(R Z6980 u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2360 48),Z3672⟩⟩,⟨⟨⟨Z263,Z4874,Z263,Z263⟩,⟨(R Z1145 u118 118),Z6194,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7353 u35 35) u99 99),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u116 Z2680 116)⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5147,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1336,Z6446,Z1336,Z1336⟩,⟨Z2110,(R (R (R Z7600 u35 35) u99 99) u118 118),Z2110,Z2110⟩,Z2997⟩,⟨⟨(R Z668 u69 69),Z5508,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1479,Z6644,Z1479,Z1479⟩,⟨(R u48 Z2259 48),(R Z7766 u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z931 u81 81),(R (R Z5994 u35 35) u99 99),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1602 96),(R Z7034 u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2403 48),Z3763⟩⟩,⟨⟨⟨Z308,Z4955,Z308,Z308⟩,⟨(R u119 Z1189 119),Z6261,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1950,Z7422,Z1950,Z1950⟩,(R u119 Z2816 119)⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5224,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1357,(R (R Z6497 u35 35) u99 99),Z1357,Z1357⟩,⟨Z2154,Z7649,Z2154,Z2154⟩,Z3105⟩,⟨⟨Z706,Z5661,Z706,Z706⟩,⟨Z1502,(R (R Z6784 u35 35) u99 99),Z1502,Z1502⟩,⟨Z2306,(R Z7798 u118 118),Z2306,Z2306⟩,Z3437⟩,⟨⟨Z1001,Z6050,Z1001,Z1001⟩,⟨(R u96 Z1646 96),(R Z7135 u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2435 112),Z3862⟩⟩,⟨⟨⟨Z346,Z5059,Z346,Z346⟩,⟨(R u96 Z1235 96),Z6320,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1992,(R Z7488 u123 123),Z1992,Z1992⟩,(R Z2866 u52 52)⟩,⟨⟨Z567,Z5267,Z567,Z567⟩,⟨Z1397,(R Z6552 u118 118),Z1397,Z1397⟩,⟨Z2179,(R Z7671 u123 123),Z2179,Z2179⟩,Z3156⟩,⟨⟨Z743,Z5744,Z743,Z743⟩,⟨(R u32 Z1520 32),(R (R Z6855 u35 35) u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2336,Z3533⟩,⟨⟨Z1042,Z6100,Z1042,Z1042⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z7218 u35 35) u99 99),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2477 112),Z4733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4743,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1070,Z6114,Z1070,Z1070⟩,⟨(R Z1759 u97 97),Z7238,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u112 Z2482 112)⟩,⟨⟨Z357,Z5065,Z357,Z357⟩,⟨(R u96 Z1247 96),Z6338,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2017 119),(R Z7496 u118 118),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u113 Z2928 113)⟩,⟨⟨Z593,Z5287,Z593,Z593⟩,⟨(R Z1409 u123 123),(R (R Z6570 u35 35) u99 99),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2184,(R (R Z7688 u35 35) u99 99),Z2184,Z2184⟩,Z3167⟩,⟨⟨Z762,Z5785,Z762,Z762⟩,⟨(R u32 Z1532 32),(R (R Z6908 u35 35) u99 99),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2341,Z3591⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4802,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1116,Z6166,Z1116,Z1116⟩,⟨Z1871,(R Z7290 u123 123),Z1871,Z1871⟩,(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55)⟩,⟨⟨Z401,Z5107,Z401,Z401⟩,⟨Z1309,Z6398,Z1309,Z1309⟩,⟨(R u112 Z2070 112),(R Z7573 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2984⟩,⟨⟨Z634,Z5448,Z634,Z634⟩,⟨(R u96 Z1451 96),(R (R (R Z6596 u35 35) u99 99) u123 123),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2238 u123 123),(R Z7724 u118 118),(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u119 Z3252 119)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5879,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1574 32),Z6991,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2375 112),Z3708⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4906,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1160,(R Z6216 u118 118),Z1160,Z1160⟩,⟨Z1929,(R (R Z7367 u35 35) u99 99),Z1929,Z1929⟩,(R u113 Z2725 113)⟩,⟨⟨Z504,Z5183,Z504,Z504⟩,⟨Z1343,(R (R Z6458 u35 35) u99 99),Z1343,Z1343⟩,⟨(R (R Z2133 u73 73) u97 97),Z7611,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u51 Z3008 51)⟩,⟨⟨Z677,Z5579,Z677,Z677⟩,⟨Z1485,(R Z6686 u118 118),Z1485,Z1485⟩,⟨(R u112 Z2274 112),(R (R Z7775 u35 35) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3337⟩,⟨⟨(R u51 Z943 51),Z6026,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1607 96),(R (R Z7073 u35 35) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2408 48),Z3826⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4984,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1206 32),Z6290,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1959,(R (R Z7435 u35 35) u99 99),Z1959,Z1959⟩,(R u119 Z2828 119)⟩,⟨⟨Z544,Z5242,Z544,Z544⟩,⟨Z1363,(R Z6516 u118 118),Z1363,Z1363⟩,⟨Z2165,(R (R (R Z7655 u35 35) u99 99) u118 118),Z2165,Z2165⟩,(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨⟨Z721,Z5696,Z721,Z721⟩,⟨Z1508,Z6822,Z1508,Z1508⟩,⟨Z2315,Z7831,Z2315,Z2315⟩,Z3456⟩,⟨⟨Z1018,(R (R Z6066 u35 35) u99 99),Z1018,Z1018⟩,⟨(R u96 Z1651 96),(R (R (R Z7143 u35 35) u99 99) u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u48 Z2457 48),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z4754,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R (R Z1091 u69 69) u81 81),Z6130,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7248 u35 35) u99 99),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u112 Z2487 112)⟩,⟨⟨Z372,Z5070,Z372,Z372⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6348,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2032 48),(R (R Z7513 u35 35) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z2942 u123 123)⟩,⟨⟨Z605,Z5305,Z605,Z605⟩,⟨(R u32 Z1420 32),(R (R Z6575 u35 35) u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2188,Z7696,Z2188,Z2188⟩,Z3177⟩,⟨⟨Z771,Z5813,Z771,Z771⟩,⟨(R u96 Z1546 96),(R (R Z6950 u35 35) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2345,Z3617⟩⟩,⟨⟨⟨Z185,Z4812,Z185,Z185⟩,⟨Z1126,Z6178,Z1126,Z1126⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7311 u35 35) u99 99),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R u116 Z2673 116)⟩,⟨⟨Z459,Z5137,Z459,Z459⟩,⟨Z1317,(R (R Z6414 u35 35) u99 99),Z1317,Z1317⟩,⟨(R u112 Z2076 112),(R Z7583 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2990⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5480,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1466,Z6602,Z1466,Z1466⟩,⟨Z2242,(R (R Z7733 u35 35) u99 99),Z2242,Z2242⟩,Z3264⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z5934 u118 118),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1578 32),(R (R (R Z7004 u35 35) u99 99) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2385 112),Z3733⟩⟩,⟨⟨⟨Z293,Z4923,Z293,Z293⟩,⟨Z1177,Z6230,Z1177,Z1177⟩,⟨Z1934,(R (R Z7402 u35 35) u99 99),Z1934,Z1934⟩,Z2750⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5189,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1350,Z6466,Z1350,Z1350⟩,⟨Z2139,Z7633,Z2139,Z2139⟩,Z3055⟩,⟨⟨Z694,Z5597,Z694,Z694⟩,⟨Z1489,Z6728,Z1489,Z1489⟩,⟨(R u112 Z2281 112),(R (R Z7781 u35 35) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3394⟩,⟨⟨Z967,Z6036,Z967,Z967⟩,⟨(R u32 Z1632 32),(R (R Z7109 u35 35) u99 99),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2428 112),Z3830⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5014,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u32 Z1215 32),Z6302,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1972,(R (R Z7454 u35 35) u99 99),Z1972,Z1972⟩,(R u119 (R Z2836 u115 115) 119)⟩,⟨⟨Z548,Z5259,Z548,Z548⟩,⟨Z1374,Z6532,Z1374,Z1374⟩,⟨Z2169,Z7660,Z2169,Z2169⟩,Z3133⟩,⟨⟨Z736,Z5707,Z736,Z736⟩,⟨Z1512,(R (R Z6839 u35 35) u99 99),Z1512,Z1512⟩,Z2328,Z3510⟩,⟨⟨Z1027,(R Z6082 u118 118),Z1027,Z1027⟩,⟨(R u96 Z1655 96),(R (R Z7165 u118 118) u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u48 Z2466 48),Z3879⟩⟩⟩,⟨⟨⟨⟨Z160,Z4763,Z160,Z160⟩,⟨Z1096,Z6141,Z1096,Z1096⟩,⟨(R u116 Z1856 116),(R (R Z7258 u35 35) u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨⟨Z378,Z5083,Z378,Z378⟩,⟨Z1284,(R (R Z6366 u35 35) u99 99),Z1284,Z1284⟩,⟨(R u48 Z2045 48),(R (R (R Z7534 u35 35) u99 99) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2965⟩,⟨⟨Z613,Z5368,Z613,Z613⟩,⟨(R u32 Z1430 32),(R (R (R Z6583 u35 35) u99 99) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2202,(R (R Z7702 u35 35) u99 99),Z2202,Z2202⟩,(R Z3205 u118 118)⟩,⟨⟨Z775,Z5849,Z775,Z775⟩,⟨(R u96 Z1556 96),(R Z6966 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2351 48),Z3654⟩⟩,⟨⟨⟨Z247,Z4854,Z247,Z247⟩,⟨Z1138,Z6188,Z1138,Z1138⟩,⟨Z1911,(R (R Z7334 u35 35) u99 99),Z1911,Z1911⟩,(R u116 (R Z2677 u115 115) 116)⟩,⟨⟨Z478,Z5144,Z478,Z478⟩,⟨Z1330,(R Z6432 u118 118),Z1330,Z1330⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7596,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z2994⟩,⟨⟨Z660,Z5497,Z660,Z660⟩,⟨Z1476,(R Z6622 u123 123),Z1476,Z1476⟩,⟨(R u48 Z2253 48),(R (R (R Z7739 u35 35) u99 99) u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z922,Z5964,Z922,Z922⟩,⟨(R u96 Z1599 96),(R Z7011 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2389 112),Z3760⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4931,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1185,Z6254,Z1185,Z1185⟩,⟨Z1943,(R (R Z7414 u35 35) u99 99),Z1943,Z1943⟩,(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨⟨Z519,Z5213,Z519,Z519⟩,⟨Z1354,Z6490,Z1354,Z1354⟩,⟨Z2145,(R (R Z7643 u35 35) u99 99),Z2145,Z2145⟩,(R Z3078 u52 52)⟩,⟨⟨Z703,Z5636,Z703,Z703⟩,⟨Z1499,Z6757,Z1499,Z1499⟩,⟨Z2292,(R (R (R Z7794 u35 35) u99 99) u123 123),Z2292,Z2292⟩,Z3433⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6044,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1643 96),(R Z7126 u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2432 112),Z3859⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5053,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u32 Z1221 32),Z6310,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1976 u118 118),(R (R Z7460 u35 35) u99 99),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R Z2861 u52 52) u55 55)⟩,⟨⟨(R u67 Z558 67),Z5264,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1380,(R (R Z6536 u35 35) u99 99),Z1380,Z1380⟩,⟨Z2176,Z7666,Z2176,Z2176⟩,Z3152⟩,⟨⟨Z740,Z5727,Z740,Z740⟩,⟨Z1516,(R (R (R Z6851 u35 35) u99 99) u118 118),Z1516,Z1516⟩,Z2332,Z3527⟩,⟨⟨(R u116 Z1031 116),(R Z6094 u123 123),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1712,(R (R Z7206 u35 35) u99 99),Z1712,Z1712⟩,(R u112 Z2474 112),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4775,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1102,(R Z6152 u118 118),Z1102,Z1102⟩,⟨(R u116 Z1860 116),(R (R Z7264 u35 35) u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u113 Z2556 113)⟩,⟨⟨Z391,Z5097,Z391,Z391⟩,⟨(R (R Z1304 u73 73) u81 81),Z6374,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2058 112),Z7567,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨⟨Z618,Z5422,Z618,Z618⟩,⟨(R u96 Z1444 96),(R (R Z6592 u35 35) u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2219,(R Z7710 u123 123),Z2219,Z2219⟩,Z3211⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5865,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1560 96),Z6981,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2361 48),Z3677⟩⟩,⟨⟨⟨Z267,Z4875,Z267,Z267⟩,⟨(R Z1146 u118 118),(R (R Z6198 u35 35) u99 99),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7360 u123 123),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5152,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1338,Z6450,Z1338,Z1338⟩,⟨Z2112,(R (R Z7602 u35 35) u99 99),Z2112,Z2112⟩,Z2998⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5537,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1481,(R Z6646 u123 123),Z1481,Z1481⟩,⟨(R u48 Z2260 48),(R (R Z7769 u35 35) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6012 u118 118),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1603 96),(R Z7036 u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2404 48),Z3764⟩⟩,⟨⟨⟨Z309,Z4957,Z309,Z309⟩,⟨(R u119 Z1190 119),Z6264,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1951,Z7424,Z1951,Z1951⟩,(R u119 Z2817 119)⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5230,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1358,(R (R Z6498 u35 35) u99 99),Z1358,Z1358⟩,⟨Z2156,(R Z7650 u123 123),Z2156,Z2156⟩,Z3108⟩,⟨⟨Z714,Z5671,Z714,Z714⟩,⟨Z1503,(R (R Z6797 u35 35) u99 99),Z1503,Z1503⟩,⟨Z2308,(R Z7801 u123 123),Z2308,Z2308⟩,Z3439⟩,⟨⟨(R Z1014 u52 52),Z6052,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u96 Z1647 96),(R (R Z7137 u35 35) u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2436 112),Z3863⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5060,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1238 96),Z6322,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2001 u55 55),Z7490,(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R u119 (R u116 Z2872 116) 119)⟩,⟨⟨Z568,Z5272,Z568,Z568⟩,⟨Z1398,Z6558,Z1398,Z1398⟩,⟨Z2180,(R Z7679 u118 118),Z2180,Z2180⟩,Z3157⟩,⟨⟨Z746,Z5745,Z746,Z746⟩,⟨(R u32 Z1521 32),(R Z6861 u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2337,Z3540⟩,⟨⟨Z1044,Z6102,Z1044,Z1044⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7228,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2478 112),Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4744,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1077,Z6118,Z1077,Z1077⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7239 u35 35) u99 99),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u112 Z2483 112)⟩,⟨⟨Z359,Z5066,Z359,Z359⟩,⟨Z1254,Z6340,Z1254,Z1254⟩,⟨Z2018,(R Z7499 u123 123),Z2018,Z2018⟩,(R u113 Z2936 113)⟩,⟨⟨Z594,Z5293,Z594,Z594⟩,⟨(R Z1411 u123 123),(R (R Z6571 u35 35) u99 99),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2185,Z7690,Z2185,Z2185⟩,Z3168⟩,⟨⟨Z763,Z5801,Z763,Z763⟩,⟨(R u32 Z1533 32),(R (R Z6923 u35 35) u99 99),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2342,Z3614⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4805,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1121,Z6172,Z1121,Z1121⟩,⟨Z1873,(R (R Z7298 u35 35) u99 99),Z1873,Z1873⟩,(R u116 Z2670 116)⟩,⟨⟨Z403,Z5110,Z403,Z403⟩,⟨Z1312,Z6402,Z1312,Z1312⟩,⟨(R u112 Z2071 112),Z7577,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2985⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5453,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1452 96),(R (R Z6597 u35 35) u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2239 u99 99) u123 123),(R (R Z7725 u118 118) u123 123),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,Z3253⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5883,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1575 32),(R (R Z6992 u35 35) u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2376 112),Z3710⟩⟩,⟨⟨⟨Z287,Z4910,Z287,Z287⟩,⟨Z1162,Z6222,Z1162,Z1162⟩,⟨Z1930,(R (R (R Z7368 u35 35) u99 99) u123 123),Z1930,Z1930⟩,(R u113 Z2726 113)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5184,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1347,(R (R Z6459 u35 35) u99 99),Z1347,Z1347⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7613 u118 118),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3009⟩,⟨⟨Z678,Z5582,Z678,Z678⟩,⟨Z1486,(R Z6688 u118 118),Z1486,Z1486⟩,⟨(R u112 Z2275 112),(R (R (R Z7777 u35 35) u99 99) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3339⟩,⟨⟨(R u51 Z945 51),Z6030,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1608 96),(R (R Z7086 u35 35) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2409 48),Z3827⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4985,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1209 32),Z6292,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1963,(R (R Z7444 u35 35) u99 99),Z1963,Z1963⟩,(R u119 Z2833 119)⟩,⟨⟨Z545,Z5253,Z545,Z545⟩,⟨Z1370,Z6524,Z1370,Z1370⟩,⟨Z2166,(R (R Z7657 u35 35) u99 99),Z2166,Z2166⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨Z723,Z5700,Z723,Z723⟩,⟨Z1509,Z6826,Z1509,Z1509⟩,⟨Z2319,(R Z7832 u123 123),Z2319,Z2319⟩,Z3458⟩,⟨⟨(R u116 Z1019 116),Z6070,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u96 Z1652 96),(R (R Z7144 u35 35) u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2458 48),Z3876⟩⟩⟩,⟨⟨⟨⟨Z141,Z4757,Z141,Z141⟩,⟨(R (R Z1093 u69 69) u81 81),(R (R Z6134 u35 35) u99 99),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1818,(R Z7252 u118 118),Z1818,Z1818⟩,(R u113 Z2507 113)⟩,⟨⟨Z374,Z5071,Z374,Z374⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6354,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2038 48),(R (R Z7522 u35 35) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2946⟩,⟨⟨Z606,Z5306,Z606,Z606⟩,⟨(R u32 Z1424 32),(R (R Z6576 u35 35) u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2189,(R (R Z7697 u35 35) u99 99),Z2189,Z2189⟩,Z3181⟩,⟨⟨Z772,Z5815,Z772,Z772⟩,⟨(R u96 Z1547 96),Z6951,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2346,Z3618⟩⟩,⟨⟨⟨Z186,Z4817,Z186,Z186⟩,⟨Z1127,Z6182,Z1127,Z1127⟩,⟨Z1899,Z7312,Z1899,Z1899⟩,(R u116 Z2674 116)⟩,⟨⟨Z471,Z5140,Z471,Z471⟩,⟨Z1325,(R (R Z6415 u35 35) u99 99),Z1325,Z1325⟩,⟨Z2083,(R (R Z7588 u35 35) u99 99),Z2083,Z2083⟩,Z2991⟩,⟨⟨Z647,Z5488,Z647,Z647⟩,⟨Z1473,(R Z6610 u118 118),Z1473,Z1473⟩,⟨(R u48 Z2243 48),(R (R Z7734 u35 35) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5951,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1580 32),(R (R Z7006 u35 35) u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2386 112),Z3735⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4924,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u119 Z1178 119),Z6236,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1936,(R Z7409 u123 123),Z1936,Z1936⟩,Z2754⟩,⟨⟨(R Z511 u66 66),Z5197,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1351,(R Z6474 u118 118),Z1351,Z1351⟩,⟨Z2140,(R (R Z7634 u35 35) u99 99),Z2140,Z2140⟩,Z3056⟩,⟨⟨Z695,Z5601,Z695,Z695⟩,⟨Z1490,(R (R Z6739 u35 35) u99 99),Z1490,Z1490⟩,⟨(R u112 Z2285 112),(R (R (R Z7788 u35 35) u99 99) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3395⟩,⟨⟨(R u67 Z968 67),Z6038,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u32 Z1633 32),Z7110,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2429 112),Z3831⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5024,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u32 Z1216 32),Z6304,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1973 u118 118),(R (R (R Z7456 u35 35) u99 99) u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨(R u67 Z555 67),Z5260,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1375,(R (R Z6533 u35 35) u99 99),Z1375,Z1375⟩,⟨Z2170,(R Z7662 u118 118),Z2170,Z2170⟩,Z3141⟩,⟨⟨Z737,Z5712,Z737,Z737⟩,⟨Z1513,(R Z6846 u123 123),Z1513,Z1513⟩,Z2329,Z3512⟩,⟨⟨(R u116 Z1028 116),(R Z6084 u118 118),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u96 Z1656 96),(R Z7170 u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u48 Z2471 48),Z3880⟩⟩⟩,⟨⟨⟨⟨Z161,Z4767,Z161,Z161⟩,⟨Z1098,Z6142,Z1098,Z1098⟩,⟨Z1857,(R (R (R Z7260 u35 35) u99 99) u118 118),Z1857,Z1857⟩,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z379,Z5091,Z379,Z379⟩,⟨Z1287,(R (R Z6367 u35 35) u99 99),Z1287,Z1287⟩,⟨(R u48 Z2047 48),(R (R Z7536 u35 35) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨⟨Z614,Z5375,Z614,Z614⟩,⟨(R u32 Z1431 32),(R (R (R Z6584 u35 35) u99 99) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,(R (R (R Z7703 u35 35) u99 99) u123 123),Z2205,Z2205⟩,(R Z3206 u118 118)⟩,⟨⟨Z777,Z5857,Z777,Z777⟩,⟨(R u96 Z1557 96),(R (R Z6973 u35 35) u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2352 48),Z3656⟩⟩,⟨⟨⟨Z261,Z4861,Z261,Z261⟩,⟨(R Z1143 u118 118),Z6190,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7341 u123 123),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u116 (R Z2678 u115 115) 116)⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5145,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1333,Z6440,Z1333,Z1333⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z7597 u35 35) u99 99),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z2995⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5498,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1477,Z6626,Z1477,Z1477⟩,⟨(R u48 Z2254 48),(R (R Z7740 u35 35) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z927,Z5974,Z927,Z927⟩,⟨(R u96 Z1600 96),(R Z7020 u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2390 112),Z3761⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4932,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u119 Z1187 119),(R (R Z6258 u35 35) u99 99),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1946,Z7415,Z1946,Z1946⟩,(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨⟨Z522,Z5216,Z522,Z522⟩,⟨Z1355,Z6492,Z1355,Z1355⟩,⟨Z2146,Z7644,Z2146,Z2146⟩,(R u116 Z3092 116)⟩,⟨⟨Z704,Z5649,Z704,Z704⟩,⟨Z1500,Z6769,Z1500,Z1500⟩,⟨Z2295,(R (R Z7795 u35 35) u99 99),Z2295,Z2295⟩,Z3434⟩,⟨⟨Z989,Z6046,Z989,Z989⟩,⟨(R u96 Z1644 96),Z7127,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2433 112),Z3860⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5057,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1229 96),(R (R Z6314 u35 35) u99 99),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1977,(R Z7472 u123 123),Z1977,Z1977⟩,(R Z2864 u55 55)⟩,⟨⟨(R Z561 u73 73),Z5265,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1388,Z6538,Z1388,Z1388⟩,⟨Z2177,(R Z7668 u118 118),Z2177,Z2177⟩,Z3154⟩,⟨⟨Z741,Z5733,Z741,Z741⟩,⟨Z1517,(R (R Z6853 u35 35) u99 99),Z1517,Z1517⟩,Z2334,Z3528⟩,⟨⟨(R u116 Z1035 116),(R Z6096 u123 123),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1723,Z7208,Z1723,Z1723⟩,(R u112 Z2475 112),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4779,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1105,Z6158,Z1105,Z1105⟩,⟨(R u116 Z1863 116),Z7269,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u113 Z2557 113)⟩,⟨⟨Z392,Z5101,Z392,Z392⟩,⟨(R (R Z1305 u73 73) u81 81),(R Z6382 u118 118),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),Z7568,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2976⟩,⟨⟨Z621,Z5427,Z621,Z621⟩,⟨(R u96 Z1445 96),(R (R (R Z6593 u35 35) u99 99) u123 123),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,(R Z7713 u118 118),Z2228,Z2228⟩,(R Z3235 u55 55)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5870,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1561 96),(R (R Z6983 u35 35) u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2362 48),Z3680⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4900,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R Z1147 u118 118),Z6202,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1924,(R (R Z7362 u35 35) u99 99),Z1924,Z1924⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨Z497,Z5160,Z497,Z497⟩,⟨Z1339,Z6452,Z1339,Z1339⟩,⟨Z2115,(R (R (R Z7603 u35 35) u99 99) u123 123),Z2115,Z2115⟩,(R u51 Z3004 51)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5540,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1482,Z6650,Z1482,Z1482⟩,⟨(R u48 Z2261 48),(R (R (R Z7771 u35 35) u99 99) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3331⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6018,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1604 96),(R (R Z7044 u35 35) u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2405 48),Z3784⟩⟩,⟨⟨⟨Z310,Z4960,Z310,Z310⟩,⟨(R u119 Z1192 119),(R Z6276 u118 118),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1954,(R (R Z7425 u35 35) u99 99),Z1954,Z1954⟩,(R u119 Z2821 119)⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5235,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1359,(R (R Z6499 u35 35) u99 99),Z1359,Z1359⟩,⟨Z2159,Z7651,Z2159,Z2159⟩,Z3109⟩,⟨⟨Z715,Z5679,Z715,Z715⟩,⟨Z1504,Z6807,Z1504,Z1504⟩,⟨Z2312,(R Z7817 u123 123),Z2312,Z2312⟩,Z3451⟩,⟨⟨(R Z1015 u52 52),Z6054,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u96 Z1648 96),(R (R Z7138 u35 35) u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2437 112),Z3864⟩⟩,⟨⟨⟨Z353,Z5062,Z353,Z353⟩,⟨(R u96 Z1241 96),Z6324,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2002 u35 35) u55 55),Z7491,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,(R u119 (R u116 Z2873 116) 119)⟩,⟨⟨Z588,Z5277,Z588,Z588⟩,⟨Z1400,Z6560,Z1400,Z1400⟩,⟨Z2181,(R (R Z7680 u118 118) u123 123),Z2181,Z2181⟩,Z3158⟩,⟨⟨Z748,Z5746,Z748,Z748⟩,⟨(R u32 Z1522 32),(R Z6864 u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2338,Z3564⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6104,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z7229 u35 35) u99 99),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2479 112),Z4736⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33857 ok33857)
