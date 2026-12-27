import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s34300 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3424585) (lf 90167873224740) (lf 286731)) (node (lf 99517413499013) (lf 7600833256674315042832) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564270217) (lf 9372026973210245202010) (lf 14564270217) (lf 14564270217)) (node (lf 66528037642313) (lf 7231799293808627335180) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1663115) (lf 3252619) (lf 14093828178) (lf 1663115)) (node (lf 3288702993) (lf 9371765728147973521432) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 90170758299668) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664330421) (lf 738668411596603406) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361882121) (lf 1143997876692082712) (lf 1062960570116702282) (lf 44531361882121)) (node (lf 101167352135830) (lf 8043744273325080887326) (lf 101167352135830) (lf 101167352135830)) (node (lf 65426915254355) (lf 13557047370) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827243663455) (lf 111055640772628) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 119307280507017) (lf 1144024264971190339) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325179) (lf 7822239238048180518958) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 74769340989448) (lf 6241869853) (lf 6241869853)) (node (lf 3326231) (lf 137449020801046) (lf 3326231) (lf 3326231)))) (node (node (node (lf 882795696314450053) (lf 3195219) (lf 107759119400998) (lf 882795696314450053)) (node (lf 57727112241161) (lf 8043708236831480463376) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455051) (lf 141296371286024) (lf 113813212455051) (lf 113813212455051)) (node (lf 68726792478797) (lf 76973733101580) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552835723) (lf 3416479) (lf 16778215542) (lf 112711552835723)) (node (lf 1466419) (lf 7600770212876601507868) (lf 1466419) (lf 1466419)) (node (lf 7583965201) (lf 10066599958) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950812216) (lf 137448483930126) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7674638256168252833928) (lf 1116979577059827742) (lf 9224435001823744327762) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 7379517376979811090472) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 17248977012) (lf 5973401685) (lf 5973401685)) (node (lf 2105585) (lf 909824986230177812) (lf 2105585) (lf 2105585))) (node (node (lf 14698143883) (lf 1080981565829988419) (lf 14698143883) (lf 14698143883)) (node (lf 1548473) (lf 9150548926545760272430) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 801715503818391560) (lf 16980353181) (lf 16980353181)) (node (lf 3522847) (lf 909809596020375574) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205152083657228297) (lf 3408225) (lf 115456640434214) (lf 9740205152083657228297)) (node (lf 33538124849165) (lf 6346391613663047041048) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 76974471151628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957301805228) (lf 7748542315054057996300) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 1171471) (lf 900799095143686160) (lf 945853786202193970) (lf 1171471)) (node (lf 33538661834773) (lf 9372026939125384740892) (lf 33538661834773) (lf 33538661834773)) (node (lf 1522266157846519874) (lf 11007172644) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204713140443) (lf 8707809036785230168078) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1237015) (lf 918828887084392492) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261234) (lf 9372026945722454507560) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564368537) (lf 107762944950340) (lf 14564368537) (lf 14564368537)) (node (lf 3514795) (lf 7382827028) (lf 3514795) (lf 3514795))) (node (node (lf 990895282853224588) (lf 6198790635077291409424) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1459208065542299714) (lf 9150485880549023481910) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14967038159) (lf 7453286321284087955464) (lf 14967038159) (lf 14967038159)) (node (lf 3391789) (lf 115459727441956) (lf 3391789) (lf 3391789)))) (node (node (node (lf 6198790635083801870468) (lf 3178861) (lf 129755526299716) (lf 6198790635083801870468)) (node (lf 8707709976289488437388) (lf 7822194189957278826520) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 88520215658510) (lf 130306960629957) (lf 130306960629957)) (node (lf 111225898279995991998988336) (lf 945833992576466958) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 113810124972175) (lf 810731500307120152) (lf 107759522349124) (lf 113810124972175)) (node (lf 1098981675319574692) (lf 7822203200455068467230) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 102762089264516544363790356) (lf 6979633185) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139105067245805) (lf 1098960780235292692) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 118209782161559) (lf 963869282075574307) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992669) (lf 9150395803058917769260) (lf 12684992669) (lf 12684992669)) (node (lf 14832853195) (lf 141304022384744) (lf 14832853195) (lf 14832853195)) (node (lf 3375377) (lf 909809593067290646) (lf 3375377) (lf 3375377))) (node (node (lf 270365) (lf 6198817656675055681552) (lf 270365) (lf 270365)) (node (lf 1646727) (lf 9371909869724328706120) (lf 1646727) (lf 1646727)) (node (lf 1827025) (lf 945830696458010632) (lf 1827025) (lf 1827025)) (node (lf 3350935) (lf 882795693897973796) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 13556596774) (lf 1138821)) (node (lf 98967322140804) (lf 7600842263873569800208) (lf 98967322140804) (lf 98967322140804)) (node (lf 1663051) (lf 1319041) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098120) (lf 9224047653772882788364) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 24740957888523) (lf 3408249) (lf 16375513192) (lf 24740957888523)) (node (lf 7583703057) (lf 8043744270026546003992) (lf 7583703057) (lf 7583703057)) (node (lf 14966972559) (lf 1318932) (lf 14966972559) (lf 14966972559)) (node (lf 138554908508340) (lf 9529769998) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 82209907429036952849055752) (lf 900805692213190684) (lf 111058594152522) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 9372062969021915398174) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907479) (lf 852001) (lf 65427317907479) (lf 65427317907479)) (node (lf 140754603163870) (lf 134148203528212) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 972878685320454294) (lf 954876376337989699) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819226783) (lf 7600959373956556062766) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 74774709698568) (lf 8389369933) (lf 8389369933)) (node (lf 3522841) (lf 801723204023762966) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134610055) (lf 3342675) (lf 1126007667169984550) (lf 10134610055)) (node (lf 89464347826477860678582280) (lf 9372080975723843518480) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119860459298954) (lf 882794046778015752) (lf 119860459298954) (lf 119860459298954)) (node (lf 68727060930605) (lf 115458116829196) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479126669) (lf 3383707) (lf 882803391418892338) (lf 112710479126669)) (node (lf 1378133375436873762) (lf 7379454319987958022172) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027448465) (lf 882794047717539862) (lf 14027448465) (lf 14027448465)) (node (lf 140754200461528) (lf 9002812826777043746830) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1466515) (lf 783718698635870248) (lf 9224471030620763357266) (lf 1466515)) (node (lf 9150418326558640242840) (lf 9371765736944066543656) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385289) (lf 16778215457) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 107759119400980) (lf 3219847) (lf 3219847))) (node (node (lf 837756402579685514) (lf 1117012562409111587) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 1515697) (lf 9298276001523035996206) (lf 1515697) (lf 1515697)) (node (lf 8523604059) (lf 1098953083654029320) (lf 8523604059) (lf 8523604059)) (node (lf 3260709) (lf 82471291830294) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92919001325703) (lf 3514795) (lf 107764085456946) (lf 92919001325703)) (node (lf 90673421238059478307602444) (lf 7600770210677578252312) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082885) (lf 10805673996) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929839) (lf 9224281840953506480140) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 43432789811215) (lf 963849490866397200) (lf 1125997771565629490) (lf 43432789811215)) (node (lf 64324987297813) (lf 7379454321087469649950) (lf 64324987297813) (lf 64324987297813)) (node (lf 119861130461395) (lf 882795697723179044) (lf 119861130461395) (lf 119861130461395)) (node (lf 139654890217658) (lf 9224317870850037137422) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 47832447049751) (lf 900815587818102830) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 7600842279266732589100) (lf 4094074909) (lf 4094074909)) (node (lf 9150562459341049888920) (lf 1157554860163170378) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3211529) (lf 1126034055449444372) (lf 3211529) (lf 3211529))) (node (node (lf 10551960966121102950414) (lf 7526956208386795044880) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 112713432342661) (lf 9371900852629469298742) (lf 112713432342661) (lf 112713432342661)) (node (lf 14966972575) (lf 882780301674709000) (lf 14966972575) (lf 14966972575)) (node (lf 3457327) (lf 134151425392676) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7379454317793767399558) (lf 3285391) (lf 137452107808836) (lf 7379454317793767399558)) (node (lf 11142328850567662002190) (lf 7600842268271616311320) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 8117504253868195217548) (lf 9529729038) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140753663525072) (lf 6051207674188580175886) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 113811198828687) (lf 900803493190197272) (lf 1126007667170394180) (lf 113811198828687)) (node (lf 65424767508519) (lf 9371729702649489375262) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330785989) (lf 10805428262) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067180221) (lf 801730896981164052) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6715326495144419672198) (lf 927841584031490102) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228341815) (lf 7600977387255553949740) (lf 4228341815) (lf 4228341815)) (node (lf 14967070931) (lf 10805493870) (lf 14967070931) (lf 14967070931)) (node (lf 3490065) (lf 82470754369558) (lf 3490065) (lf 3490065))) (node (node (lf 1319069) (lf 7822131135164449013776) (lf 1319069) (lf 1319069)) (node (lf 117661570236550) (lf 9298086866831360507980) (lf 117661570236550) (lf 117661570236550)) (node (lf 1810641) (lf 738667307118788620) (lf 1810641) (lf 1810641)) (node (lf 3473729) (lf 7748542328248197529636) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 901158) (lf 1204363)) (node (lf 1324087980348203042) (lf 8855220860888101011472) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 50032947060747) (lf 1157502079175065608) (lf 50032947060747) (lf 50032947060747)) (node (lf 7449976939) (lf 7453223273088327909388) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 3506553) (lf 134156257230956) (lf 42334217805837)) (node (lf 16174686383) (lf 9371909843336049639448) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 111061479538708) (lf 5436465225) (lf 5436465225)) (node (lf 66528440148023) (lf 107761669537806) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 97316511015049) (lf 1116978477548462108) (lf 1126010965705277514) (lf 97316511015049)) (node (lf 8120639529) (lf 7379481348182792060968) (lf 8120639529) (lf 8120639529)) (node (lf 14564384979) (lf 15838576673) (lf 14564384979) (lf 14564384979)) (node (lf 2105473) (lf 13556596756) (lf 2105473) (lf 2105473))) (node (node (lf 10671595659) (lf 1117005965339246659) (lf 10671595659) (lf 10671595659)) (node (lf 499761) (lf 8855355985369596788782) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 7453160220494521352200) (lf 14832853197) (lf 14832853197)) (node (lf 3473693) (lf 8707745990788493377558) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666230281) (lf 3424599) (lf 111058056986662) (lf 22541666230281)) (node (lf 828759099802157192) (lf 7379400274593406222360) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 51132458688581) (lf 1157540562082611208) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429734148749316948012) (lf 134149814779916) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 112711552835717) (lf 684626310546522128) (lf 8707773027779420438578) (lf 112711552835717)) (node (lf 102266796671155) (lf 7527055294175667142684) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948553) (lf 141297311350806) (lf 16174948553) (lf 16174948553)) (node (lf 2056315) (lf 9224254820455253835790) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 1080956277062172707) (lf 1126034055449444462) (lf 46731190542357)) (node (lf 1414197357364871227) (lf 8855337967672552390696) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 5973286937) (lf 945853783786012705) (lf 5973286937) (lf 5973286937)) (node (lf 3285391) (lf 945866977925742612) (lf 3285391) (lf 3285391))) (node (node (lf 981886983818330250) (lf 1144046255204073507) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 2105521) (lf 9371765743541136310324) (lf 2105521) (lf 2105521)) (node (lf 6376054815) (lf 111059801817096) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 882795691481808932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110510650499205) (lf 3228003) (lf 129754318340146) (lf 110510650499205)) (node (lf 103915460010125) (lf 6420223625954293252120) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 882782501436162060) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438094895) (lf 945832895481266188) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961593097067841052682) (lf 1116971880478695440) (lf 909834883848290372) (lf 9961593097067841052682)) (node (lf 103915996995749) (lf 6420241643651337650206) (lf 103915996995749) (lf 103915996995749)) (node (lf 119861130453138) (lf 90170758971428) (lf 119861130453138) (lf 119861130453138)) (node (lf 2072701) (lf 1098956382323769358) (lf 2072701) (lf 2072701))) (node (node (lf 1252047979033067543) (lf 963865983540813870) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107741) (lf 6862999537914772619308) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195851) (lf 1157554860700041298) (lf 67626341195851) (lf 67626341195851)) (node (lf 3358987) (lf 7231862349700968775702) (lf 3358987) (lf 3358987))) (node (node (lf 10671546511) (lf 8043465042451602014224) (lf 10671546511) (lf 10671546511)) (node (lf 954875284611965060) (lf 9371909859828724056118) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 778329) (lf 909801898902110216) (lf 778329) (lf 778329)) (node (lf 3309875) (lf 7453286336677250744356) (lf 3309875) (lf 3309875)))) (node (node (node (lf 5033271307) (lf 3482023) (lf 13556891722) (lf 5033271307)) (node (lf 104465417232526) (lf 7379508360984463310872) (lf 104465417232526) (lf 104465417232526)) (node (lf 8707854109071898083468) (lf 882794047180668942) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 675618016813301774) (lf 2007157) (lf 2007157))) (node (node (lf 7600842271574581174410) (lf 963853888912646168) (lf 9002956974950468698186) (lf 7600842271574581174410)) (node (lf 65424633258007) (lf 8855256897381701435422) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206597) (lf 11945787425) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445872513900345131228) (lf 90166933094420) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1253401) (lf 1116992771199623222) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 9371909854331165917228) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 630578721601978376) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227925) (lf 107762206408726) (lf 3227925) (lf 3227925))) (node (node (lf 319523) (lf 6346436645261274316816) (lf 319523) (lf 319523)) (node (lf 12101532535098593321028) (lf 9372081008709192351820) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105561) (lf 909804095509004300) (lf 2105561) (lf 2105561)) (node (lf 3178821) (lf 9002920925262728740900) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 13221568645) (lf 3490125) (lf 909824986230177830) (lf 13221568645)) (node (lf 22542605918217) (lf 7822320286348798918672) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 74775447896072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960523) (lf 882782497342275596) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887797121271134789642) (lf 3277179) (lf 966766) (lf 9887797121271134789642)) (node (lf 11879653521) (lf 6346391615862070296604) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 141303619682324) (lf 7583965261) (lf 7583965261)) (node (lf 1684415537855774774) (lf 129751902421006) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 6493974569610265067656) (lf 819741998096760862) (lf 1126015363751673938) (lf 6493974569610265067656)) (node (lf 12416639129) (lf 8855220874082240544808) (lf 12416639129) (lf 12416639129)) (node (lf 14430134423) (lf 1319022) (lf 14430134423) (lf 14430134423)) (node (lf 1056881) (lf 901140) (lf 1056881) (lf 1056881))) (node (node (lf 14698127499) (lf 963886874261880867) (lf 14698127499) (lf 14698127499)) (node (lf 1564857) (lf 9150512897748741242926) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 7453223270889304653832) (lf 16980353237) (lf 16980353237)) (node (lf 3408159) (lf 909809595080851478) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1188972293469110281) (lf 3490139) (lf 115455700910118) (lf 1188972293469110281)) (node (lf 101166882300040) (lf 9150287705672744402968) (lf 101166882300040) (lf 101166882300040)) (node (lf 44535388872717) (lf 88519813742600) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057627309) (lf 7453286323483111211020) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7527046280383705464964) (lf 756683906732064784) (lf 945853785262669874) (lf 7527046280383705464964)) (node (lf 1482805) (lf 9371864809538799108124) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 82472030093334) (lf 1728595) (lf 1728595)) (node (lf 13946306041455445885018) (lf 9002920913168100835342) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1243039678521868309) (lf 1134999473396146216) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819325107) (lf 9371864816135868874792) (lf 12819325107) (lf 12819325107)) (node (lf 16711885015) (lf 1157554858552557618) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 1098989367538040852) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020239958036) (lf 1144050653250650179) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 614467) (lf 9371909858729212428340) (lf 614467) (lf 614467)) (node (lf 14967070935) (lf 9127706632) (lf 14967070935) (lf 14967070935)) (node (lf 3326247) (lf 1098968476816818212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92919001391241) (lf 3178857) (lf 137450899849266) (lf 92919001391241)) (node (lf 1062952877965025444) (lf 7895963151853741735960) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886871693) (lf 88520082128908) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503584176538449985582) (lf 675618010907705358) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 96216999387275) (lf 711652308504789016) (lf 9224281871739832057924) (lf 96216999387275)) (node (lf 846777897163571364) (lf 9371720695450234617886) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 46734814781461) (lf 2105382) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329235005) (lf 882787994900283412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 118207768879251) (lf 1135002771931029550) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091067) (lf 7822230229749414133804) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439179) (lf 17247879272) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326221) (lf 9002749780780306956310) (lf 3326221) (lf 3326221))) (node (node (lf 122608365592719) (lf 6420169578360718196752) (lf 122608365592719) (lf 122608365592719)) (node (lf 14430101705) (lf 9372080996614564446262) (lf 14430101705) (lf 14430101705)) (node (lf 1056861) (lf 945830695518486536) (lf 1056861) (lf 1056861)) (node (lf 3359035) (lf 801730901544681508) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155211) (lf 3277173) (lf 14093713490) (lf 1155211)) (node (lf 3288719405) (lf 7600878297068635340824) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556239) (lf 945844441963970574) (lf 61028197556239) (lf 61028197556239)) (node (lf 1675405039931916340) (lf 6567779558648170446862) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 9346855575561) (lf 1116976278525206552) (lf 111058057232458) (lf 9346855575561)) (node (lf 105015642841239) (lf 7600977379558972555294) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098997070630109380) (lf 13154656324) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445872510601273245884) (lf 90167872618516) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 84628054252200188107210772) (lf 1080973869248479299) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341855) (lf 9372080991117006307372) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675210) (lf 7453124191697502322696) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162391) (lf 129752439291926) (lf 3162391) (lf 3162391))) (node (node (lf 1315075283132653602) (lf 8043537100045640073232) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 14027399365) (lf 9372062998708729348180) (lf 14027399365) (lf 14027399365)) (node (lf 9445732885817342951584) (lf 76973732954124) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3293509) (lf 945846089083928612) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548875) (lf 3457353) (lf 1125990074984284196) (lf 548875)) (node (lf 810742502202318980) (lf 9371720687753653223440) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 114912455598217) (lf 9372063014101892137072) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 7453160222693544607756) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3277175) (lf 137453047332946) (lf 1155085)) (node (lf 7583703085) (lf 7527172385566955733016) (lf 7583703085) (lf 7583703085)) (node (lf 14027448463) (lf 10804838420) (lf 14027448463) (lf 14027448463)) (node (lf 138555110105300) (lf 9002749776382260445198) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 82209907356971112272592904) (lf 774704902311346204) (lf 1062960570653573194) (lf 82209907356971112272592904)) (node (lf 104465954168982) (lf 8855401012569777553438) (lf 104465954168982) (lf 104465954168982)) (node (lf 48934106587159) (lf 17248632906) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138711704186634616894) (lf 115454224154644) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119309428007063) (lf 1117004865827602467) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292335) (lf 7896026214343152943150) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 9126969352) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 7231925400095752077334) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 107759522054182) (lf 9597689991)) (node (lf 57727112224777) (lf 8043744265628499492880) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860593524939) (lf 9127075848) (lf 119860593524939) (lf 119860593524939)) (node (lf 68726792478765) (lf 97865930522636) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321394720901) (lf 3473789) (lf 7748515314347014651954) (lf 86321394720901)) (node (lf 32439284441139) (lf 7822131141761518780444) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 10805755926) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445145505848) (lf 7231925395697705566222) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237139) (lf 1116979577060089886) (lf 1098993765584846930) (lf 1237139)) (node (lf 12416524441) (lf 7896026211044618059816) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 966689) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 945853783786012692) (lf 3162371) (lf 3162371))) (node (node (lf 14698373279) (lf 1117010363385823267) (lf 14698373279) (lf 14698373279)) (node (lf 1548465) (lf 9371909855430677545006) (lf 1548465) (lf 1548465)) (node (lf 1826911) (lf 882780298319020040) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 9224281846451064619030) (lf 3178789) (lf 3178789)))) (node (node (node (lf 84122371432583) (lf 3440993) (lf 7919697958) (lf 84122371432583)) (node (lf 59926403915789) (lf 6420178589958019465240) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 141296639574028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 138554371571884) (lf 909804097522712588) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 17043571204107) (lf 918813493921603600) (lf 9224317890641246437426) (lf 17043571204107)) (node (lf 29140480991253) (lf 9372062967922403770396) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410953392339) (lf 11006910500) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067032763) (lf 945833994456023054) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 30238650343447) (lf 1144008871808360492) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548349) (lf 9372062974519473537064) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 1157559257807093828) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 7919697940) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 6346364587667236257808) (lf 1302559) (lf 1302559)) (node (lf 1459212463588810818) (lf 9371846809433940754486) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 17114587351) (lf 7453367386077380771848) (lf 17114587351) (lf 17114587351)) (node (lf 3457325) (lf 11006705700) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7379382255801213173892) (lf 3244397) (lf 13154238532) (lf 7379382255801213173892)) (node (lf 1433647) (lf 8043555118842196099096) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 725162012908371982) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225898279995991730552880) (lf 78072305057806) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113811198713999) (lf 819738698689306648) (lf 107760059220036) (lf 113811198713999)) (node (lf 1098981675520925860) (lf 7895990176750040891422) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 102762974726248130400518164) (lf 8657895462) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139105067245789) (lf 82471291109396) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 100615985488019) (lf 1116991671687872547) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091053) (lf 9371756731943835041836) (lf 16980091053) (lf 16980091053)) (node (lf 16846135515) (lf 141303082762348) (lf 16846135515) (lf 16846135515)) (node (lf 3408145) (lf 945838390623125526) (lf 3408145) (lf 3408145))) (node (node (lf 270361) (lf 6346391609265000529936) (lf 270361) (lf 270361)) (node (lf 1761487) (lf 9372026963314640552008) (lf 1761487) (lf 1761487)) (node (lf 2105567) (lf 9224317867551502254088) (lf 2105567) (lf 2105567)) (node (lf 3375425) (lf 9002893903664964468772) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 14093533222) (lf 1204357)) (node (lf 98967590576260) (lf 7822203192758487072784) (lf 98967590576260) (lf 98967590576260)) (node (lf 50033081294923) (lf 111061479989322) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098088) (lf 90169349013516) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 24740957921293) (lf 3424633) (lf 966760) (lf 24740957921293)) (node (lf 11879702701) (lf 8855401009271242670104) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728590) (lf 2105364) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1135043461982617780) (lf 909805195020779534) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 79724190736521) (lf 918820090991370268) (lf 1126010965705211978) (lf 79724190736521)) (node (lf 3825639465) (lf 9372080983420424912926) (lf 3825639465) (lf 3825639465)) (node (lf 12617996333166656897046) (lf 1319016) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 140754603163838) (lf 7919157268) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 7969822190145161576584) (lf 963883575726948419) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325167) (lf 7896107279136445759534) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 1125974681820758024) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 801723204426416150) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1171591) (lf 3391829) (lf 945866977925742630) (lf 1171591)) (node (lf 89464347826477860678565896) (lf 5829873772398985314328) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119860593516682) (lf 1157532865501102088) (lf 119860593516682) (lf 119860593516682)) (node (lf 62129722466349) (lf 9396092940) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552868493) (lf 3408255) (lf 9224254840246463135794) (lf 112711552868493)) (node (lf 102816619602099) (lf 7822176177757792567324) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432137) (lf 909809593067249686) (lf 14027432137) (lf 14027432137)) (node (lf 140754200461496) (lf 7748515294555805351950) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1728659) (lf 900812289283219496) (lf 1126015363751788626) (lf 1728659)) (node (lf 1531963) (lf 7600959370658021179432) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 16778535034) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 107759522054164) (lf 3227907) (lf 3227907))) (node (node (lf 981871590655541386) (lf 1144034160575987779) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 1515681) (lf 9372062977818008420398) (lf 1515681) (lf 1515681)) (node (lf 6376087583) (lf 74774709846024) (lf 6376087583) (lf 6376087583)) (node (lf 3309861) (lf 1125982378402889750) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187370119) (lf 3539297) (lf 111062620389426) (lf 110511187370119)) (node (lf 97318390243469) (lf 7895918115857467949080) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 17248124940) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574799) (lf 945832894541742092) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863553039) (lf 1080943082922598416) (lf 97864454619186) (lf 43433863553039)) (node (lf 93091568025198314593337380) (lf 7822176178857304195102) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 981902380739747986) (lf 945846092506480676) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1144052860663316666) (lf 1098956382189453326) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1252030385236410391) (lf 918829986596020270) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107765) (lf 9150368781461153497132) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 1098989370558283850) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 137447141720084) (lf 3260681) (lf 3260681))) (node (node (lf 10551960982613844549654) (lf 7600743184681767469072) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 117111478853765) (lf 8043744286519220420662) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587295) (lf 7748542312855034740744) (lf 17114587295) (lf 17114587295)) (node (lf 3162419) (lf 11006820388) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7379454317793767399556) (lf 3408241) (lf 115462277578826) (lf 7379454317793767399556)) (node (lf 104465417232526) (lf 7822203197156533583896) (lf 104465417232526) (lf 104465417232526)) (node (lf 8707800064226900869260) (lf 10805690382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140753663525040) (lf 82472901722126) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 6420178585566483398790) (lf 918817891968114712) (lf 945866979402203210) (lf 6420178585566483398790)) (node (lf 34638307680295) (lf 6715425577628246376478) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206611) (lf 141303619682342) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067049149) (lf 882795691481792532) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7895918115861830975622) (lf 954863182198259747) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341807) (lf 9371864818334892130348) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356811) (lf 137449758998638) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522833) (lf 1098960780235423766) (lf 3522833) (lf 3522833))) (node (node (lf 1319065) (lf 7895918111459421437968) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 9371900864724097204300) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 9395404812) (lf 2105565) (lf 2105565)) (node (lf 3506497) (lf 909817291662245924) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 80273610948740) (lf 3391821) (lf 16375513126) (lf 80273610948740)) (node (lf 1384489) (lf 9371756716550672252944) (lf 1384489) (lf 1384489)) (node (lf 58829040082955) (lf 725157614459142152) (lf 58829040082955) (lf 58829040082955)) (node (lf 8255283307) (lf 7748371178268217606156) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887652997286160605194) (lf 3187075) (lf 15838658668) (lf 9887652997286160605194)) (node (lf 11879686313) (lf 9372026936926361485336) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 115459526115348) (lf 7583965263) (lf 7583965263)) (node (lf 69826975031351) (lf 111060204470286) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114908697059465) (lf 1144000075715338268) (lf 115456103743570) (lf 114908697059465)) (node (lf 8120639513) (lf 7600842277067709333544) (lf 8120639513) (lf 8120639513)) (node (lf 14564384919) (lf 15839010924) (lf 14564384919) (lf 14564384919)) (node (lf 1056895) (lf 14093533204) (lf 1056895) (lf 1056895))) (node (node (lf 12550643859) (lf 1135020364117164099) (lf 12550643859) (lf 12550643859)) (node (lf 1056817) (lf 7896134300734210031662) (lf 1056817) (lf 1056817)) (node (lf 16980353243) (lf 738665108229881864) (lf 16980353243) (lf 16980353243)) (node (lf 3490077) (lf 882787997719232534) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852274697) (lf 3539287) (lf 1098989367538040870) (lf 40133852274697)) (node (lf 101166882300068) (lf 7526974227183351070744) (lf 101166882300068) (lf 101166882300068)) (node (lf 59928551710789) (lf 88519813693448) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845393964) (lf 9396207628) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 112711552966797) (lf 684626312694005776) (lf 909824988646293554) (lf 112711552966797)) (node (lf 100067639189650) (lf 7600842270470639566876) (lf 100067639189650) (lf 100067639189650)) (node (lf 14027399313) (lf 1157554856673509398) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979483) (lf 7748542316153569624078) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 46732801155093) (lf 1080956277062393896) (lf 137447141720174) (lf 46732801155093)) (node (lf 12685107379) (lf 9150485872852442087464) (lf 12685107379) (lf 12685107379)) (node (lf 8120901657) (lf 945853789087875122) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 111057654333460) (lf 3293443) (lf 3293443))) (node (node (lf 981886983952547978) (lf 1144046255204073539) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 2105505) (lf 9371864822732938641460) (lf 2105505) (lf 2105505)) (node (lf 8523604047) (lf 115457848393736) (lf 8523604047) (lf 8523604047)) (node (lf 3227943) (lf 909817289648685092) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001325701) (lf 3260771) (lf 11946278962) (lf 92919001325701)) (node (lf 130304812884133) (lf 6715371531134182948888) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1157532865769537548) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584177088541573198) (lf 9224317869750525509644) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 9961593105863934074890) (lf 1134986279256612880) (lf 8707773037675025088580) (lf 9961593105863934074890)) (node (lf 134702322573477) (lf 6641602572536254922782) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 311329) (lf 1744981) (lf 1744981)) (node (lf 68727732084845) (lf 738672804676943892) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1252047979033116695) (lf 1080959575597277230) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107381) (lf 7379508371979579588652) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 1157559258746617938) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178765) (lf 7453223278585886048278) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 9371630615761105649680) (lf 12819095703) (lf 12819095703)) (node (lf 112163609419908) (lf 9150666024534118629430) (lf 112163609419908) (lf 112163609419908)) (node (lf 778321) (lf 9002920909869565952008) (lf 778321) (lf 778321)) (node (lf 3326259) (lf 7748434241857140441124) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033287691) (lf 3506545) (lf 134153975529546) (lf 5033287691)) (node (lf 104465417232526) (lf 7822230218754297856024) (lf 104465417232526) (lf 104465417232526)) (node (lf 1695823) (lf 1157532865903755278) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 9002686725987477143566) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600842271574581174406) (lf 1080947480969109528) (lf 945866980341727306) (lf 7600842271574581174406)) (node (lf 65425170161703) (lf 9150404802561591132190) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002018649834406084) (lf 11946696754) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445872513900345131196) (lf 1062939679260966932) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13745439023113) (lf 1144014369366499382) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309023) (lf 9150666019036560490540) (lf 4228309023) (lf 4228309023)) (node (lf 14698569931) (lf 9002641686692668473352) (lf 14698569931) (lf 14698569931)) (node (lf 3277077) (lf 111060741341206) (lf 3277077) (lf 3277077))) (node (node (lf 417827) (lf 6420223621556246741008) (lf 417827) (lf 417827)) (node (lf 12101460473106039078920) (lf 9372026966613175435342) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1777825) (lf 945832893064839180) (lf 1777825) (lf 1777825)) (node (lf 3195205) (lf 909817292601770020) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 11074117765) (lf 3440975) (lf 945853783786012710) (lf 11074117765)) (node (lf 57727112241189) (lf 7896107262643771342864) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233316286277107722) (lf 141296371138568) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255266891) (lf 909804095509151756) (lf 8255266891) (lf 8255266891))) (node (node (lf 95117487743115) (lf 3342715) (lf 16778215534) (lf 95117487743115)) (node (lf 16174686377) (lf 6641539521041959993372) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 10805493780) (lf 5436448785) (lf 5436448785)) (node (lf 2039929) (lf 9530359822) (lf 2039929) (lf 2039929))) (node (node (lf 7674566190327676371080) (lf 954849988058832926) (lf 1062964968163213394) (lf 7674566190327676371080)) (node (lf 16711622839) (lf 9150368779262130241576) (lf 16711622839) (lf 16711622839)) (node (lf 14967038103) (lf 2105454) (lf 14967038103) (lf 14967038103)) (node (lf 2105599) (lf 16375513108) (lf 2105599) (lf 2105599))) (node (node (lf 14698373277) (lf 1117009263874179107) (lf 14698373277) (lf 14698373277)) (node (lf 1564849) (lf 9371873826633658515502) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 7748371176069194350600) (lf 14832803997) (lf 14832803997)) (node (lf 3440927) (lf 8707773012386257649686) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188989885655154697) (lf 3539291) (lf 1062964968028782630) (lf 1188989885655154697)) (node (lf 828759099802157192) (lf 9297861658262689251352) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 59929625468997) (lf 1157559253780561928) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127393965) (lf 7748434228663000907788) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7527046286980976582794) (lf 774698305241579536) (lf 8707809056576439468082) (lf 7527046286980976582794)) (node (lf 31339638579237) (lf 9371900838335818137628) (lf 31339638579237) (lf 31339638579237)) (node (lf 50033618231379) (lf 141297311465494) (lf 50033618231379) (lf 50033618231379)) (node (lf 13946306041455445884986) (lf 909805197973864462) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 10182981059645553180693) (lf 1144006672785104936) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 138001528610995) (lf 8855364989270316662824) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384921) (lf 1157559256599134258) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 111058593857556) (lf 3416479) (lf 3416479))) (node (node (lf 10478164998020239958028) (lf 1144052852273938499) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 680003) (lf 9372026952319524274228) (lf 680003) (lf 680003)) (node (lf 14967070927) (lf 134149546344456) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 97867541135396) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110511187435657) (lf 3211625) (lf 111063828348996) (lf 110511187435657)) (node (lf 1062946280693858444) (lf 6641602569237720039448) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323589) (lf 141296640262156) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974385) (lf 9529622542) (lf 1974385) (lf 1974385))) (node (node (lf 113809185431691) (lf 756688302966595608) (lf 945863681269973060) (lf 113809185431691)) (node (lf 9002857885867424759972) (lf 6715398556030482104350) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158293) (lf 107762944606246) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672658288700) (lf 909809593067159572) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87421443301511) (lf 1144009971319988270) (lf 87421443301511) (lf 87421443301511)) (node (lf 12685058221) (lf 7896017206044386557996) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 141303619682408) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211535) (lf 738672810179985430) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843072142) (lf 7379400270195359711248) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1695945) (lf 9371864826031473524794) (lf 1695945) (lf 1695945)) (node (lf 106390194915959185433296928) (lf 8707809033486695284744) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473723) (lf 9224173767756588924964) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13624254603) (lf 3309941) (lf 129756465823826) (lf 13624254603)) (node (lf 3288719401) (lf 7896026202248525037592) (lf 3288719401) (lf 3288719401)) (node (lf 12322920488879407095882) (lf 88520216346638) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1675407238955171892) (lf 7453223274187839537166) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 26939175854093) (lf 1134990677302861848) (lf 1098989367538286666) (lf 26939175854093)) (node (lf 855785096552530070) (lf 9371864810638310735902) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1098999269653364932) (lf 17248583748) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089087) (lf 1125990074983677972) (lf 2089087) (lf 2089087))) (node (node (lf 84628054252200188107210760) (lf 1117002666804314147) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325111) (lf 7822230230848925761582) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 7748272096877392019464) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 10067230742) (lf 3211543) (lf 3211543))) (node (node (lf 1315079681179164706) (lf 9371702673355143708688) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14564270277) (lf 9372026971011221946454) (lf 14564270277) (lf 14564270277)) (node (lf 876611) (lf 1125976880844013580) (lf 876611) (lf 876611)) (node (lf 3342661) (lf 9002956954059747770404) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 141841429446666) (lf 3539273) (lf 11945787430) (lf 141841429446666)) (node (lf 98967590600869) (lf 7379481334988652527632) (lf 98967590600869) (lf 98967590600869)) (node (lf 119310502109321) (lf 9372081028500401651824) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 9002686724887965515788) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 15944059559947) (lf 3309943) (lf 15838576744) (lf 15944059559947)) (node (lf 3288670225) (lf 9371846792941266337816) (lf 3288670225) (lf 3288670225)) (node (lf 14966972619) (lf 17247289364) (lf 14966972619) (lf 14966972619)) (node (lf 138555110105268) (lf 738668412133474318) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 82209907429036952849072140) (lf 783712101566103580) (lf 9224434997425697816650) (lf 82209907429036952849072140)) (node (lf 104465887019158) (lf 9371909846634584522782) (lf 104465887019158) (lf 104465887019158)) (node (lf 65426915254295) (lf 14093533217) (lf 65426915254295) (lf 65426915254295)) (node (lf 115457138711704186097745982) (lf 6979633172) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 828750302635278472) (lf 1117004865827602499) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819292319) (lf 9150404811357684154414) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 909801896485748744) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 7453286328980669349910) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 1098986069003108390) (lf 10134560903)) (node (lf 57727649128457) (lf 9372026932528314974224) (lf 57727649128457) (lf 57727649128457)) (node (lf 981897982156300426) (lf 10805641224) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 59930564993069) (lf 107761535320076) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 112709673787525) (lf 3506557) (lf 882803390479368242) (lf 112709673787525)) (node (lf 1378131176279400482) (lf 8855148809891132719132) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027448521) (lf 17248206870) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955257345633878072) (lf 7453286324582622838798) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12013723795) (lf 1144001175226703902) (lf 115456640663634) (lf 12013723795)) (node (lf 16711622825) (lf 8855256902879259574312) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 1319030) (lf 8120901719) (lf 8120901719)) (node (lf 3187075) (lf 1125997771565187092) (lf 3187075) (lf 3187075))) (node (node (lf 14698373267) (lf 1117010363385823299) (lf 14698373267) (lf 14698373267)) (node (lf 1548449) (lf 9150666020136072118318) (lf 1548449) (lf 1548449)) (node (lf 6376087639) (lf 909801896485896200) (lf 6376087639) (lf 6376087639)) (node (lf 3195173) (lf 945838392502534166) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92918464454791) (lf 3473761) (lf 129749754937382) (lf 92918464454791)) (node (lf 11068316686594672459788) (lf 6641539518842936737816) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 100344827939109294114947084) (lf 1157507577001721868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399170220) (lf 9002920912068589207564) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 25839664226315) (lf 927820693310562320) (lf 97863917699122) (lf 25839664226315)) (node (lf 64324987412517) (lf 6420223629252828135454) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211795902611) (lf 17248321572) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204578660539) (lf 9002956941965119864846) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 47830836387863) (lf 810743594935025710) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 6641611587432091074604) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 945866983227408458) (lf 14564270233) (lf 14564270233)) (node (lf 3383707) (lf 137447141605396) (lf 3383707) (lf 3383707))) (node (node (lf 34636696838159) (lf 6420151563962208682000) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857246274) (lf 9371864823832450269238) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14967038111) (lf 882780300735184904) (lf 14967038111) (lf 14967038111)) (node (lf 3506477) (lf 129753378816036) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7379454313395251101828) (lf 3211631) (lf 134153572876356) (lf 7379454313395251101828)) (node (lf 34637770711055) (lf 9371720692151699734552) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 738678859104550926) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225898279994892218925104) (lf 1098956382188765198) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113810124955787) (lf 819738699561877528) (lf 1126007667170279492) (lf 113810124955787)) (node (lf 1499191) (lf 8043564129339985739806) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 17247830054) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105067245757) (lf 90162503909396) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100615985488007) (lf 1116991671687995444) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091037) (lf 9371765739143089799212) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066955) (lf 1157559260491448428) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440913) (lf 82470351716374) (lf 3440913) (lf 3440913))) (node (node (lf 270353) (lf 7379409277394614468624) (lf 270353) (lf 270353)) (node (lf 1695879) (lf 9372062992111659581512) (lf 1695879) (lf 1695879)) (node (lf 1826977) (lf 74774710386696) (lf 1826977) (lf 1826977)) (node (lf 3408193) (lf 882795694837497892) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 852006) (lf 1138823)) (node (lf 1324083581899038754) (lf 7895990169053459496976) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 58829174317131) (lf 141303082745889) (lf 58829174317131) (lf 58829174317131)) (node (lf 1621357445551554600) (lf 6567779557548658819084) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 42333143965709) (lf 3449251) (lf 16778215528) (lf 42333143965709)) (node (lf 11879702697) (lf 9150548914451132366872) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 97867339808788) (lf 1712209) (lf 1712209)) (node (lf 69827109511255) (lf 945833992576614414) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 97316511015053) (lf 963856087935901724) (lf 1098989367672602698) (lf 97316511015053)) (node (lf 8120639541) (lf 6641602578033813061672) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 1056872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061709118423230) (lf 11945787412) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 972878685320454280) (lf 1080977167783411779) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325151) (lf 8855337970971087274030) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 82472499068936) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 7453367393773962166294) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3424597) (lf 111057654333478) (lf 1237127)) (node (lf 97318121808009) (lf 6346382606463792283672) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 909815644542287880) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 129751768203276) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049477) (lf 3473791) (lf 7748542335944778924082) (lf 95118293049477)) (node (lf 102816619585683) (lf 6641602571436743295004) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174948557) (lf 909815645481811990) (lf 16174948557) (lf 16174948557)) (node (lf 1153058410180837560) (lf 882783599270068238) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14161436819) (lf 918826688061136936) (lf 137447141654632) (lf 14161436819)) (node (lf 67624193450035) (lf 7822320299542938452008) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973385241) (lf 17249026170) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 107760058925076) (lf 3252619) (lf 3252619))) (node (node (lf 981886983952629906) (lf 1117024657037197379) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 2105529) (lf 9372080992216517935150) (lf 2105529) (lf 2105529)) (node (lf 6376054863) (lf 97865662087176) (lf 6376054863) (lf 6376054863)) (node (lf 3326245) (lf 11006165028) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261111943) (lf 3162467) (lf 115460666966066) (lf 110512261111943)) (node (lf 130304007577765) (lf 8855148807692109463576) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1157522970164740108) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 8707809035685718540300) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25840603750411) (lf 1080943082922860560) (lf 1125997771565678642) (lf 25840603750411)) (node (lf 93091568025198314593222676) (lf 7895963155152276619294) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 117661972979858) (lf 90170758856740) (lf 117661972979858) (lf 117661972979858)) (node (lf 138555311210682) (lf 78073245270030) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1252047977422454807) (lf 927837185984978990) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094009373) (lf 9371729710346070769708) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 111061479899210) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293449) (lf 90170020102166) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613844549646) (lf 7822104113566684741648) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111747289221) (lf 8855401025763917086774) (lf 117111747289221) (lf 117111747289221)) (node (lf 9371950412022486253726) (lf 909801898499457032) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195187) (lf 137449960325156) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1138699) (lf 3441009) (lf 13556842570) (lf 1138699)) (node (lf 12752126127) (lf 7895990173451506008088) (lf 12752126127) (lf 12752126127)) (node (lf 8707854109071898132620) (lf 17248141326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140753663295664) (lf 7453160223793056235534) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 7600770206283894702214) (lf 927825091357073432) (lf 8707809069770579001418) (lf 7600770206283894702214)) (node (lf 30239992635415) (lf 7822230222052832739358) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 17247944742) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664527069) (lf 909817289648668692) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7896026202252887867526) (lf 1080963973643788342) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228341791) (lf 9371900847131911159852) (lf 4228341791) (lf 4228341791)) (node (lf 14967070923) (lf 76974940848136) (lf 14967070923) (lf 14967070923)) (node (lf 3178773) (lf 82471291240470) (lf 3178773) (lf 3178773))) (node (node (lf 1319057) (lf 8043492064049366286352) (lf 1319057) (lf 1319057)) (node (lf 57729259970569) (lf 9372026965513663807564) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810593) (lf 801717702841499660) (lf 1810593) (lf 1810593)) (node (lf 3522881) (lf 8707773020082839044132) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 9463472261) (lf 3440973) (lf 966694) (lf 9463472261)) (node (lf 26940786663461) (lf 9371765723749927010320) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081278475) (lf 1157503178686709768) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 9002749775282748817420) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887797112474236461066) (lf 3219847) (lf 137454792163436) (lf 9887797112474236461066)) (node (lf 11879686289) (lf 9372062965723380514840) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 141303082745876) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537923153974) (lf 115458251046926) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 114910844559503) (lf 783713201077731358) (lf 1098993765584797778) (lf 114910844559503)) (node (lf 12416639157) (lf 7822203205952626606120) (lf 12416639157) (lf 12416639157)) (node (lf 14967038163) (lf 17248911468) (lf 14967038163) (lf 14967038163)) (node (lf 1056893) (lf 851988) (lf 1056893) (lf 1056893))) (node (node (lf 14698127507) (lf 1144027563506122787) (lf 14698127507) (lf 14698127507)) (node (lf 96718788214909369626001440) (lf 8043708253324154880046) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 90169080578056) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 9224254824853300346902) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926016521) (lf 3359067) (lf 111058593857574) (lf 40134926016521)) (node (lf 96768365985928) (lf 7895909108658213191704) (lf 96768365985928) (lf 96768365985928)) (node (lf 42336231399437) (lf 141296371826696) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091597) (lf 137448349712396) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 6346382602072256233604) (lf 702640711203520528) (lf 909824989183164466) (lf 6346382602072256233604)) (node (lf 102266662445202) (lf 9371756723147742019612) (lf 102266662445202) (lf 102266662445202)) (node (lf 16174948497) (lf 1157559254720086038) (lf 16174948497) (lf 16174948497)) (node (lf 68727731871803) (lf 909805197034340366) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 46732801187861) (lf 1116985074618007587) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393267) (lf 9298059825442386935848) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384981) (lf 945853786940391474) (lf 14564384981) (lf 14564384981)) (node (lf 3318163) (lf 1062960569982205972) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 1135043453861691427) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 9371900851529957670964) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 9127657480) (lf 6375989279) (lf 6375989279)) (node (lf 3260711) (lf 945846087204519972) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187370117) (lf 3309923) (lf 134152364916786) (lf 110511187370117)) (node (lf 130303739076749) (lf 7379454317788934766616) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629963) (lf 909815644810723340) (lf 130306960629963) (lf 130306960629963)) (node (lf 13503584177088541573166) (lf 76973733642252) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 9961593105864873607183) (lf 1143993478645571600) (lf 909834884250943556) (lf 9961593105864873607183)) (node (lf 134702591025317) (lf 7527046288075924013086) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369477) (lf 1318950) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727732084797) (lf 82465922400276) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 87421443301523) (lf 1116988373152940067) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685107373) (lf 7527082324569524437036) (lf 12685107373) (lf 12685107373)) (node (lf 12765696389844770185298) (lf 141303082745960) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3195149) (lf 738672809240461334) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 5829873768000938803216) (lf 14966579351) (lf 14966579351)) (node (lf 116561655931012) (lf 9372026953419035902006) (lf 116561655931012) (lf 116561655931012)) (node (lf 1056863) (lf 909801899438981128) (lf 1056863) (lf 1056863)) (node (lf 3391797) (lf 801730900605157412) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1197998183750402059) (lf 3178869) (lf 13556957258) (lf 1197998183750402059)) (node (lf 12752117902) (lf 7896017195049270280216) (lf 12752117902) (lf 12752117902)) (node (lf 61028331806795) (lf 909805195020738574) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727597867061) (lf 675618017350172686) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7600842271574514024582) (lf 1080947480969371672) (lf 9224317903835385970762) (lf 7600842271574514024582)) (node (lf 65424633159703) (lf 9371765731446508404766) (lf 65424633159703) (lf 65424633159703)) (node (lf 990910679573217476) (lf 17248436274) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445872513900345000124) (lf 90167335747604) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 31337759301653) (lf 1116994970222805027) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243487) (lf 9372026947921477763116) (lf 4228243487) (lf 4228243487)) (node (lf 16846119123) (lf 78074452492296) (lf 16846119123) (lf 16846119123)) (node (lf 3293461) (lf 115458787917846) (lf 3293461) (lf 3293461))) (node (node (lf 1351717) (lf 7379454313390888255504) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593320968) (lf 9371909876321398472788) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2105553) (lf 76972793430028) (lf 2105553) (lf 2105553)) (node (lf 3227973) (lf 9224281854147646013476) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 13221601413) (lf 3457359) (lf 909834881834975270) (lf 13221601413)) (node (lf 57727649128487) (lf 7600977371862391160848) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 725162012505718792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 945832893064986636) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787531) (lf 3375485) (lf 16375529588) (lf 112709673787531)) (node (lf 16174686353) (lf 7379409283991684235292) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 738678859641421846) (lf 7583965257) (lf 7583965257)) (node (lf 66528440393833) (lf 134149948997646) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7674638256168252850316) (lf 963857187447791646) (lf 9003074072938827055186) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 9371729708147047514152) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962176150) (lf 16375513121) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105597) (lf 966676) (lf 2105597) (lf 2105597))) (node (node (lf 14698143891) (lf 1117009263874179139) (lf 14698143891) (lf 14698143891)) (node (lf 1564833) (lf 9298113871936450363438) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 738665113061720072) (lf 16980353229) (lf 16980353229)) (node (lf 3473695) (lf 909809595483504662) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1188989886728896521) (lf 3318163) (lf 115456103563302) (lf 1188989886728896521)) (node (lf 1417261) (lf 9371648634557661675544) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 141296371941384) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554573168844) (lf 9002812825677532119052) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 7527046286980775231620) (lf 783705504496336912) (lf 945853785665323058) (lf 7527046286980775231620)) (node (lf 31339638579221) (lf 8043744272225569259548) (lf 31339638579221) (lf 31339638579221)) (node (lf 1522263958689046594) (lf 90170758316068) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 13946297033705294348346) (lf 9224281842053018107918) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1243039680132481045) (lf 783720897659125804) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16845889723) (lf 9371909852132142661672) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 909834887673495620) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 1126010965704917012) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736230924) (lf 5756068777307456864272) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 9372062981116543303732) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 9127772168) (lf 17114587355) (lf 17114587355)) (node (lf 3522857) (lf 107763145932836) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110512261177481) (lf 3309929) (lf 115461874925636) (lf 110512261177481)) (node (lf 1062952877965025420) (lf 7379472332187444281368) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912724033677) (lf 1157554856002420748) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946281) (lf 801718802353127438) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96216999387271) (lf 756688304778575896) (lf 945863681806843972) (lf 96216999387271)) (node (lf 1098981675520925874) (lf 7379481342685233922078) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48933972254741) (lf 111061479538726) (lf 48933972254741) (lf 48933972254741)) (node (lf 114852675792889672121417788) (lf 82470351585300) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100615985504407) (lf 900818886352863267) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058205) (lf 8043591158634331406380) (lf 12685058205) (lf 12685058205)) (node (lf 14832853203) (lf 10805493864) (lf 14832853203) (lf 14832853203)) (node (lf 3244303) (lf 10066640918) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 7600761199080276983824) (lf 1318945) (lf 1318945)) (node (lf 13893181575) (lf 9372026955618059157562) (lf 13893181575) (lf 13893181575)) (node (lf 1827037) (lf 945830695921139720) (lf 1827037) (lf 1827037)) (node (lf 3506491) (lf 7453367401470543560740) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1171595) (lf 3342709) (lf 14093762642) (lf 1171595)) (node (lf 3288719377) (lf 8855256894083166552088) (lf 3288719377) (lf 3288719377)) (node (lf 12322848423588720623630) (lf 88520216461326) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104933028053) (lf 7748371179367729233934) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44531361898509) (lf 1134990677303123992) (lf 111058594103370) (lf 44531361898509)) (node (lf 104465954169010) (lf 8043708244528061857822) (lf 104465954169010) (lf 104465954169010)) (node (lf 1098999269854716100) (lf 13556596769) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827243729007) (lf 311316) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 84628054252200188107194376) (lf 1117002666804314179) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325103) (lf 9371756733043346669614) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 675614712372822024) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 134150485868566) (lf 3277079) (lf 3277079))) (node (node (lf 1315079681447600162) (lf 6420241635954756255760) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 13490495625) (lf 9372062999808240975958) (lf 13490495625) (lf 13490495625)) (node (lf 876579) (lf 675616912469835788) (lf 876579) (lf 876579)) (node (lf 3375433) (lf 1098968476817358884) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 1106053) (lf 3162443) (lf 13153894438) (lf 1106053)) (node (lf 94569275629700) (lf 7527055287578597376016) (lf 94569275629700) (lf 94569275629700)) (node (lf 972891882211803272) (lf 9372081032898448162936) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66527500509225) (lf 675616917838544908) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42332338626571) (lf 3342711) (lf 901224) (lf 42332338626571)) (node (lf 7583703081) (lf 9371864807339775852568) (lf 7583703081) (lf 7583703081)) (node (lf 13893197967) (lf 270356) (lf 13893197967) (lf 13893197967)) (node (lf 136355885252788) (lf 9224110705267177717774) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 82209907429036952849072136) (lf 810733699330375708) (lf 1098989367538335818) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 9372026940224896368670) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 14094180434) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711701987074490430) (lf 7382286356) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 972865490711134344) (lf 1144026463994478659) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17114325175) (lf 9371765740242601426990) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 74773770174472) (lf 6241820701) (lf 6241820701)) (node (lf 3473689) (lf 7748434234160559046678) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122439) (lf 3293523) (lf 107760058925094) (lf 1122439)) (node (lf 57728185999369) (lf 9372062961325334003728) (lf 57728185999369) (lf 57728185999369)) (node (lf 113263389532298) (lf 1157522969896304648) (lf 113263389532298) (lf 113263389532298)) (node (lf 68727060930637) (lf 111060070252556) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95118293082253) (lf 3359103) (lf 882803390882021426) (lf 95118293082253)) (node (lf 1378133375302656034) (lf 9371657643955939688476) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948559) (lf 1157522970835828758) (lf 16174948559) (lf 16174948559)) (node (lf 136905641107641) (lf 801718805977251854) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161207443) (lf 774711499381112872) (lf 1126015363751723090) (lf 14161207443)) (node (lf 16711622809) (lf 9150404808059149271080) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 2105462) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 945863679390810132) (lf 3195139) (lf 3195139))) (node (node (lf 14698373259) (lf 1144031961552699459) (lf 14698373259) (lf 14698373259)) (node (lf 2105533) (lf 9372026949020989390894) (lf 2105533) (lf 2105533)) (node (lf 6376087631) (lf 945830694041731080) (lf 6376087631) (lf 6376087631)) (node (lf 3227941) (lf 82471291781142) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110510650499207) (lf 3490145) (lf 137447141654566) (lf 110510650499207)) (node (lf 11068532865974057410572) (lf 7379409281792660979736) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100344827939109294114897932) (lf 9395511308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856929871) (lf 909804098462236684) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 25840603766799) (lf 954842291477438480) (lf 97864454570034) (lf 25840603766799)) (node (lf 64324987412501) (lf 6715371534432717832222) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953375891) (lf 882795691481792545) (lf 120410953375891) (lf 120410953375891)) (node (lf 139654890217690) (lf 945833994992893966) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 47832447000599) (lf 819750794189783086) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 7527055302971760164908) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 1062960573539254346) (lf 16711884953) (lf 16711884953)) (node (lf 3178761) (lf 137447141654548) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850933027094542) (lf 7379382255796850196496) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 117111747322053) (lf 9371873831031705026614) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 882780301137838088) (lf 17114587343) (lf 17114587343)) (node (lf 3359023) (lf 11006754852) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7379454317793297612932) (lf 3244399) (lf 13154304068) (lf 7379454317793297612932)) (node (lf 61026049777679) (lf 7379481339386699038744) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 88520215805966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057660081) (lf 78073244581902) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113810124955783) (lf 900803493189935128) (lf 1098986069003452484) (lf 113810124955783)) (node (lf 31339772796967) (lf 8855220868584682405918) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771155) (lf 141303082745894) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067180253) (lf 11006148628) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 118209782210711) (lf 1144013269854871604) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 8855337969871575646252) (lf 1564735) (lf 1564735)) (node (lf 138003676356819) (lf 141303082827884) (lf 138003676356819) (lf 138003676356819)) (node (lf 3457297) (lf 1062931982679588886) (lf 3457297) (lf 3457297))) (node (node (lf 1319071) (lf 7526983229984559317008) (lf 1319071) (lf 1319071)) (node (lf 1761415) (lf 8855365009061525962828) (lf 1761415) (lf 1761415)) (node (lf 1810649) (lf 78074720927756) (lf 1810649) (lf 1810649)) (node (lf 3440961) (lf 9224254832549881741348) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 15838576678) (lf 1204359)) (node (lf 1324087979945549858) (lf 8043564121643404345360) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 58829979623499) (lf 725156514947497992) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361843598065704) (lf 7231862344203410636812) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 42334217707533) (lf 3473785) (lf 15838593132) (lf 42334217707533)) (node (lf 11879702673) (lf 9298122867041077215256) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 141299189956628) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511223) (lf 97866064740366) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114908697059469) (lf 1116978477548199964) (lf 9224471026222716846154) (lf 114908697059469)) (node (lf 3825541145) (lf 8855211866882985787432) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856315822102) (lf 2105448) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 140754602934462) (lf 13153894420) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 10671595667) (lf 1117005965339246627) (lf 10671595667) (lf 10671595667)) (node (lf 516145) (lf 9150485876150976970798) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 7231799291609604079624) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 882787997316579350) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3359063) (lf 1062960569982205990) (lf 1122313)) (node (lf 101716168319113) (lf 6641530511643681980440) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388921925) (lf 945844441561317384) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429788193594314408012) (lf 9396142092) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 112710479093893) (lf 3506559) (lf 909824988243640370) (lf 112710479093893)) (node (lf 837769598330101906) (lf 9371720694350722990108) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027432081) (lf 88520753217558) (lf 14027432081) (lf 14027432081)) (node (lf 140754200232120) (lf 882783599672721422) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 29139004497941) (lf 927833887450095656) (lf 1126029657402884204) (lf 29139004497941)) (node (lf 11585104751533025091634) (lf 8043681228427855724584) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901705) (lf 909824992068845618) (lf 8120901705) (lf 8120901705)) (node (lf 3260675) (lf 1126007667169984532) (lf 3260675) (lf 3260675))) (node (node (lf 981886983952629898) (lf 1135039055815114819) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 1450145) (lf 7896026217641687826484) (lf 1450145) (lf 1450145)) (node (lf 8523604055) (lf 107761266884616) (lf 8523604055) (lf 8523604055)) (node (lf 3162407) (lf 801730896981180452) (lf 3162407) (lf 3162407)))) (node (node (node (lf 84122371432581) (lf 3195235) (lf 11946229810) (lf 84122371432581)) (node (lf 130304007577741) (lf 9371657641756916432920) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849541) (lf 882794047046451212) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856700463) (lf 945832894944395276) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863667727) (lf 1116971880478433296) (lf 7748542345840383574084) (lf 43433863667727)) (node (lf 101716973740197) (lf 9371702681051725103134) (lf 101716973740197) (lf 101716973740197)) (node (lf 119860996235410) (lf 90170758905892) (lf 119860996235410) (lf 119860996235410)) (node (lf 139654822838458) (lf 1125977980356378638) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 10256777044239291973655) (lf 954858784151855150) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8389107757) (lf 6715425585324827770924) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195859) (lf 1062964971585765458) (lf 67626341195859) (lf 67626341195859)) (node (lf 3326217) (lf 6567779563046216957974) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614550765582) (lf 7895891089861657165840) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 116561924391109) (lf 9150548930943806783542) (lf 116561924391109) (lf 116561924391109)) (node (lf 778333) (lf 8707773004689676255240) (lf 778333) (lf 778333)) (node (lf 3277107) (lf 7231925407792333471780) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 129755928952906) (lf 1006739467)) (node (lf 11812593806) (lf 6715425574329711493144) (lf 11812593806) (lf 11812593806)) (node (lf 8707854107422429315212) (lf 801729253887852558) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153054011597390000) (lf 675618016410648590) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7600842263877932630150) (lf 954846689523949592) (lf 945866979804856394) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 7896017198347805163550) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 137449758998566) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664527037) (lf 945846087204503572) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7896026205551422750854) (lf 1116992771199516707) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341883) (lf 8043744281021662281772) (lf 8523341883) (lf 8523341883)) (node (lf 16846151899) (lf 7748263089678137262088) (lf 16846151899) (lf 16846151899)) (node (lf 3195157) (lf 97866601611286) (lf 3195157) (lf 3195157))) (node (node (lf 303139) (lf 9371657637358869921808) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 9372062994310682837068) (lf 57729796874249) (lf 57729796874249)) (node (lf 1777873) (lf 882782497342128140) (lf 1777873) (lf 1777873)) (node (lf 3547567) (lf 909817292064899108) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 11074084997) (lf 3457357) (lf 16778215462) (lf 11074084997)) (node (lf 31338833174565) (lf 7600959357463881646096) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979607051) (lf 88519813005320) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255299691) (lf 9395552268) (lf 8255299691) (lf 8255299691))) (node (node (lf 9887797121270329483274) (lf 3244411) (lf 16375513198) (lf 9887797121270329483274)) (node (lf 16174686381) (lf 9372080980121890029592) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 10805428244) (lf 5436448841) (lf 5436448841)) (node (lf 1684412239320891446) (lf 9530310670) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 114908697043081) (lf 819741997224189982) (lf 115456640614482) (lf 114908697043081)) (node (lf 12416639145) (lf 7895990182247599030312) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631447) (lf 901153) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056889) (lf 15838576660) (lf 1056889) (lf 1056889))) (node (node (lf 12550643851) (lf 1144027563506122819) (lf 12550643851) (lf 12550643851)) (node (lf 1564861) (lf 8855364992568851546158) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 7231862342004387381256) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 7748542320551616135190) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 1126010965704917030) (lf 40134926082057)) (node (lf 101166412497032) (lf 8043483061248158040088) (lf 101166412497032) (lf 101166412497032)) (node (lf 59928551710733) (lf 1157554855733985288) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091565) (lf 7231925394598193938444) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7526974222789667537028) (lf 711647910458277904) (lf 9224281861844227407922) (lf 7526974222789667537028)) (node (lf 102266796662930) (lf 9371765730346996776988) (lf 102266796662930) (lf 102266796662930)) (node (lf 8855378520966094717072) (lf 82471291199510) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827243499579) (lf 909805197436993550) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1243022086335823893) (lf 1116985074618228776) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16845873339) (lf 9371846801737359360040) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 141299190399026) (lf 14564384969) (lf 14564384969)) (node (lf 3326211) (lf 111058056986644) (lf 3326211) (lf 3326211))) (node (node (lf 10478020867438799912972) (lf 1135043453861691459) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 565315) (lf 8043744285419708792884) (lf 565315) (lf 565315)) (node (lf 8523603999) (lf 129751499767816) (lf 8523603999) (lf 8523603999)) (node (lf 3309863) (lf 90167335764004) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261111941) (lf 3342691) (lf 11946344498) (lf 110512261111941)) (node (lf 846773498580074636) (lf 7822176175558769311768) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 1157540562351046668) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503521126143666798638) (lf 76973733691404) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 9961593105864873598986) (lf 702645107102547992) (lf 909834884787814468) (lf 9961593105864873598986)) (node (lf 134702859460773) (lf 7600833264370896437278) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158341) (lf 1056806) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329366077) (lf 10066509844) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100615582834835) (lf 1116988373153112110) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107357) (lf 7600869300864496861228) (lf 12685107357) (lf 12685107357)) (node (lf 12765696389844770185290) (lf 10805428328) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3244301) (lf 738672809643114518) (lf 3244301) (lf 3244301))) (node (node (lf 14966579343) (lf 6198808649475800924176) (lf 14966579343) (lf 14966579343)) (node (lf 116561924366468) (lf 9372062982216054931510) (lf 116561924366468) (lf 116561924366468)) (node (lf 761945) (lf 9224281838754483224584) (lf 761945) (lf 761945)) (node (lf 3424565) (lf 801730901007810596) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597722763) (lf 3195253) (lf 137452510462026) (lf 9597722763)) (node (lf 1450033) (lf 7379517368183718068248) (lf 1450033) (lf 1450033)) (node (lf 61029271330891) (lf 909805198712061966) (lf 61029271330891) (lf 61029271330891)) (node (lf 66528305913909) (lf 90169483231246) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187857) (lf 1116976278524944408) (lf 1062960569982451786) (lf 1187857)) (node (lf 101717107957911) (lf 7600959365160463040542) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269854716114) (lf 13153894433) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445872513899808129212) (lf 1098968476816801812) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31337759285257) (lf 954873077803057187) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341871) (lf 9372062976718496792620) (lf 8523341871) (lf 8523341871)) (node (lf 16846119115) (lf 7231763262812585050120) (lf 16846119115) (lf 16846119115)) (node (lf 3326229) (lf 10067181590) (lf 3326229) (lf 3326229))) (node (node (lf 29140078370853) (lf 7822176171160722800656) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485861384) (lf 9372026969911710318676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1712289) (lf 1098955282677137420) (lf 1712289) (lf 1712289)) (node (lf 3260741) (lf 945846088681275428) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 13221798021) (lf 3162451) (lf 945863679390810150) (lf 13221798021)) (node (lf 57728185999399) (lf 9371864802941729341456) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410416455883) (lf 738678858701897736) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722712141) (lf 76973196230668) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 95118293049483) (lf 3391869) (lf 137455329034356) (lf 95118293049483)) (node (lf 8855234388183685070992) (lf 7526983236581629083676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436416017) (lf 141297310810134) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955258445950943320) (lf 9530425358) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7674638256168252850312) (lf 1080950779504255006) (lf 1062964968700084306) (lf 7674638256168252850312)) (node (lf 12416622745) (lf 7379508369780556333096) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 16375881844) (lf 1777753) (lf 1777753)) (node (lf 2105593) (lf 16778215444) (lf 2105593) (lf 2105593))) (node (node (lf 12550660235) (lf 1144030862041055299) (lf 12550660235) (lf 12550660235)) (node (lf 2105535) (lf 8855401021365870575662) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 9127116808) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 9002920917566147346454) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188989886728962057) (lf 3375457) (lf 1098993765584617510) (lf 1188989886728962057)) (node (lf 26941055082509) (lf 6198817661073102192664) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 88520081440780) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554573168812) (lf 9224173754562449391628) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 7527046286980976582788) (lf 810727102260609040) (lf 9002956961756329164850) (lf 7527046286980976582788)) (node (lf 33538661834789) (lf 9371909845535072895004) (lf 33538661834789) (lf 33538661834789)) (node (lf 1522266157712302146) (lf 11006148641) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 13946306040904549089338) (lf 945833994053369870) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1243039680132513813) (lf 810742495423397932) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16845856947) (lf 9150566937645734903848) (lf 16845856947) (lf 16845856947)) (node (lf 16711885013) (lf 1157554859760517188) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 115455700910100) (lf 3482023) (lf 3482023))) (node (node (lf 14832345229) (lf 5829855753602429288464) (lf 14832345229) (lf 14832345229)) (node (lf 46734412161093) (lf 8855337975369133785142) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 137448081276936) (lf 14967070879) (lf 14967070879)) (node (lf 3375405) (lf 111061680865316) (lf 3375405) (lf 3375405)))) (node (node (node (lf 110512261243017) (lf 3342697) (lf 13154189380) (lf 110512261243017)) (node (lf 1062952877763625100) (lf 7527046284777389129752) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 1157559254048997388) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225898279995991999184976) (lf 909805195020632078) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 96217938927759) (lf 783709902542848024) (lf 9224317900536851087428) (lf 96217938927759)) (node (lf 1098979476296319140) (lf 7600842271570151194654) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327135043605) (lf 115459526115366) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792886373586534460) (lf 82470754238484) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 118208171548823) (lf 954862082686738484) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091061) (lf 8855247897879028072492) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139083) (lf 17247944808) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293455) (lf 882787994900414486) (lf 3293455) (lf 3293455))) (node (node (lf 270367) (lf 9371648630159615164432) (lf 270367) (lf 270367)) (node (lf 1761481) (lf 9371864833728054919240) (lf 1761481) (lf 1761481)) (node (lf 1827033) (lf 9002956938666584981512) (lf 1827033) (lf 1827033)) (node (lf 3522875) (lf 7748515306650433257508) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13624270987) (lf 3211639) (lf 134154512400466) (lf 13624270987)) (node (lf 7583703087) (lf 9150404799263056248856) (lf 7583703087) (lf 7583703087)) (node (lf 14027448523) (lf 141297310679060) (lf 14027448523) (lf 14027448523)) (node (lf 136905641074869) (lf 738668411193950222) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 26939175854089) (lf 1143997876691820568) (lf 1126010965705162826) (lf 26939175854089)) (node (lf 855785096552530070) (lf 9371900839435329765406) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1761367) (lf 13557309514) (lf 1761367) (lf 1761367)) (node (lf 69827243728991) (lf 107756703236116) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 101715094462601) (lf 1135017065582231619) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325087) (lf 7600878309163263246382) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 738665108095533064) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 10067296278) (lf 3293463) (lf 3293463))) (node (node (lf 99517413531813) (lf 6641602564839673528336) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399305) (lf 9372081014206750490710) (lf 14027399305) (lf 14027399305)) (node (lf 194620672196642) (lf 82472767504396) (lf 194620672196642) (lf 194620672196642)) (node (lf 3408201) (lf 90167873175588) (lf 3408201) (lf 3408201)))))))
set_option maxRecDepth 524288 in
private def p34300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x491416d85f50bd6490c23883c7249248945b2808b249f487c55b524d8102004a912c71b0e422f5438f8bd70c062ca416d871d07620e9c130922503fe1a2a924c71d0e362f6438f8bd7179219cc16d872117aa0ec41d38c5d18be18a43458b6503fe0982921c71b0e422f5425081e30e3a2f6404181090ec61cec3c687c1245e2adc0598b650c520d3c123522f8e3a1c6c5ec858d06a206ea3ddc2db0e361c845ea871d17b217d42f592490c52189c5b28bc5245e1eec9218471010602ac0598a15156e0794144858d06a248fc3b1924b8e761e340dd522f8e361c7c5eb85f107660eb41899247245d1eee38d871f17ae2f2438e8bd90ce61eec3418c3a8f771c6c38f8bd7179214ac38e8bd90ce61c44352888f0e7e1eec445873d0eca1c845ea92490c4e2f143148b6505b60ec41d39245247e09840fa8d5b04561a2c0ff8b28a47f020c0558a1503ca48fa924c2db1aa9491e18883131652017c5405245850e0a24594805d1429490e16d871b0e422f5438e8bd9078e49065e286271aa948fe2508108a47b0f1c27a523b85121284332523986961b7a91bc3510b1a1a9436f92359112228444f42db85b6343a918d22d142a00c4917c18d150148b62fa83b3076202ac0904d538f561fe641e87f885b71c6c38f8bd70e422f5438e8603165248bc6a9871b0e3e2f5c38e8bd90e422f543018b29075a18fc16d922d1761354e6a9871b0e422f5438f8bd70c022f0c3018b29025a0acc390871d07620eb431f863d03fe08ec0268057002602848ef4d538e361c845ea871f17ae18045e1871d246218fc31e8d53078e489638e871b17b21c7c9128bd69aa71c6c3908bd50e3e2f5c3018b29075a0e9c6a9923383fe0b8a3c4c7430f11354e38d871f17ae1c745ec8bb10cea354c2f885eb09e6350c5e484d9193148c638d872117aa1c7c5eb860316521c74917c63f0e3e1c741d883ad0d0a07fc119522d8cea3482915c5ff0fe248a6449884ca44f095c31f5225979219cc69052238e421c7431f52218be20ecc1d68189004a063290fc5eb07660e9c0e0521d867e04a415b521b877201cc20c521980fa06ca90bc7210e3a18f290ac4c10e5f001441288690e5d484e19f81a8a42307440d5520f8bea17c400e8015080d48363d7874791261d1a905c0a303814826095920780fa004a902c2c903f9480e38d85c70bf1480638b85250b4a176a8ecc3950d4647943f34197a3b206f20c9c1970326004a8e4c5db2392229c41f51fb83d216548fd51ff83d20d5c1bd83b4a3fb032c0648a42a3f716ec2fc41af8a7a13da0d6c1af002206b28fcc5bb23e62e22629c53d07ad19be39084b10cdd313e6278c53076947de1e3859708d147d6390866ea3e7163c2c883d6a3e329240638a68a3df1f941ca51ed8cba195a5c4c4a507f617e257bc08109152b7657b80cb01922b7257bcaf7018e2e221eec3dd002547ae03c80b4a3d314948ec51e78e86212a8f2c73d111547662ed878d114221020dbd1d9036d211e3a088470bb520661a787c58b1218b412484470f8a212440c48a79152229a3bdc8950ef5478e45087d4a3c3150c35751df85260d6c0ff8256a3bb07ac8e885f107691f5e0de82cd0f1e22343eb42db83fe0d6c16d418583d606128edc3c7080d47663c983950e821faa8ebc59d0df133d667a8cf30769335666a8cd90769468e8d1877aa3ab185478b4c8b9912322c1da51d383d615140c551d183d6062a3d8d1a30f61473e89d8808a39b035c8e5c7b30ebb22043ae47d991521f62383c7130b661c1a8e4c7130e0d471e450878ca38b1c6433191c3872a21bc43887e8a383228443551bf904646f64408896905f22a44174861912621828ddd18d0419213e42785fea3731ed43bec8690ef946de1338c6ca36b17d42f580250026006400a8470a3670ec41d3801f2363007413051afa2de1eba8d6c07723011ce639c87b88eb722543ad47298a3200b40b7421183e21ca410851ab80320f4a8d4c7cf0e62469e3978004a34b00640094bd38e421c7c302860717a5468e44a8820a3432204405519f878a46763f887250e471c8c002517583e245d23d6c7390f59466e00e845307ad46661dd84bea32f456440f514d800a45340fe476d91261db2323c6470bfd461e0f89186a32b00940094827907a209a8c9c5ff097e214c8c8c8691049463e390871f0e3a1c6c6018675180946362ff87b1112a213a8c5c4510c794626413883d0fa1461e1338210a2f30bbc8bc51858436083a8c1c1f105de45ae2ff916b0551460600e80128e531ec439487cd055145fe2f885eb003e13f28bed13b0f9945ee15287cd0e521ec4107517985da32ea8bbc4ed0d0545d617782a8a2e7214c2ff51718f9645be44987a28ea7224c3a9516d858e17fc153916b90a645a643487cea2cf1a4c5d551658e3e1c741698684a2bb457420e480f907a203a8b1c01d22c301dc8afc02b00251cb620d880b0e5a1cae3958004a2bb450c405515b900e456644987f0a2af0ee42ff5155842245168a287b08e6b17fc42a87338e6a1ccc002514f8bfe215439a8733229d454e09291518052004a8a7c1f1000945363d188930e45452e03b91498046004a8a3c0770025451639487278e4e00128a1c72d228321442ff513f8a32134289ec88110a144ee44a87b0a27307c466c513783e2084289ac1f30549) (ReplayFast.packedGroup 6 0xb8a401c533246d1ff61d883a704b11eee0da823d0c52022c05f8c5c81b30504115814305b60c1c390871f0e3a1c6c38885eb07660e9c06c86710f762c2c5838b090c0248dc3528aa71116070439e886d0cca0a0c1448ad9014e27ba3ddc0d90ce20504115814305b6051c18385e307660e7c0ed807d244a1b643dd9165025200ac00987fd187a0bd461047fd87620e9c00a82570e421c7431f8d6705ea339a3ddc14104560eb41d382d90f7601f43fe812b0026008c6138c2105de30f23fec7210e3e1c6c38885f10bd6178c27a851d077a2fec5fe86010d4a0fdc44787e790e2200a36cc71f0e3a1a1206cc1410456050c16d81470bc60ecc1cf80d90fce1b640ed47e78e421c7c38e871b16162c1c5848aff0c0219cc6ad46d9845605040a1814705b6036438d83ad074e1b64094818f05ba1f9c55d812f17691f9e099813115691b6603e83ad074e1b64171915f0f77080400b9223186d1b6611581410286051c16d80d90f761c7c38d86d917f204cc5de46d98e2218046ad86d90cca21b439e880107e91eee03e87210e3e1c7438d85eb07660eb41d38c0518062fdc3398133026230ec5dd8ac100460b8c0e0818f0ed3006c00942db8e421c6c2f183b3073e127424f8491160e28945f980e103b503662f885eb09fa13dc18387210e3617d42f183b307620e7c16d80d903b62c1458384c505060a1c1448ad9159e27bc08f811d0136005406ec045002503662f885eb09fa13dc390871b0bea0ecc1d88769160a2c1c262827f05122ba44f780dd01b2004c8d6801902411da62f885eb09fa0ef427b87210e3e1c6c03e812b088a0fdc401873f111e1da4601827f05122eac06f8a268ed317c42f584f7025601f4390871b0e220eb41d386a50db2463c5dd802b05c645fc00946d98e3a1c6c13f8283050e0a2436c86751452037c5d646d98e360eb41d386d901be284c501923313f51b6638d83ad074e2df45a6923316390b6e1de85e307660e7c36c82db03b51b66390871f0e361c445838b090c020fdc33286d59002223443642db818212e41de830703c61c8438f871d0e361c4403e812b088a0fdc3fe880110061d1439e873f106a1d94436888f020e19945128c0518062fec16d80e10d4a130c36a86d917e630042d38554888b1c8438d84450c02181c1b88b40888b1c8438f871b180618145a1837187620eb41198239002e452216dc0c1060e078c390871b0e221d943f38107072a28941b880df174d08ae390871f0e3a1c6c38885f10bd62f645ea8bd7088a2f0c24e852f0c021da45e4822b16ca0a0c314866510da1cf440082db0f760fda16dc2db01061c6c6908a81088a2f0c2fa83b3076200bc019812114290b6e38d872117aa11145e1849d0e3e2f5c300871d17b208ac5b286290e220a0c332886b0e761f045e482db1aca19d45d8834f075a0e9c12481f505c508ae38d872117aa1c7c5eb84451786180416d871d17b208ac92047bb877a13f2115c71b1a422a040f1872117aa46cc1158083016602ac55b8a15051248fc3b1873b0f1a48ba115d1b30e361c7c5eb871d17b21eec33a8bb11a422a04189872117aa11145e186010a5e127416d85f50bd60ec41d3847104c20ef40fa81ff07ee2ca4402828704561ef63a187bc8f771c6c38f8bd71a422a041898bc90e422f542228bc30c0214bc24e82db0e3a2f6438885f50bd635943528627111e2f1439f880323660fdc3dd83bd08e146ce38d8d21150211145e1802f006648b450a4d21979234849228bc90ed2111416d871b0e3e2f5c38e8bd90be217ac1d883ad074e19d45d884fd05ba46cc91883d301420972922c71b0e422f5438f8bd7088a2f0c30082db0e3a2f645b286291aa91eee041871b0e422f5438f8bd7088a2f0c300852f093a1c4418986a511161cf43dd81e30eca2adc0538a15051204223ddc0830e361c845ea871f17ae11145e186010a5e1c745ec8711246e1eec3138a1501562f12918c5f107660eb40c49221236b04940094bc98e361c845ea871d17b20b6c38f8bd7088a2f0c3008d550c4e2f143148b650ce214bc2f883b3075a0e9c5e48083015602cc0508a15156e1eec342831106262ca454081ff031a062416c812523692f2638d872117aa1c7c5eb84451786180438e8bd905b635543148b6507620e9c12e47698e361c7c5eb871d17b22f2433992251a41111616d871b0e422f5438e8bd90ed22f143138445005e1c7c5eb83b1075a3554301823916511da6222802f0bea17c48ed871b0e422f543b48b29088a00bc38e8bd90be20ecc1d692450c5248c45b252458e3a1c6c5ec871f17ae2f2433982db244a3592921c1230025489638f871d0d052f1e1e384fc8f771c7438d8bd906a216340f2871f17ae1c44352924b11111da6222802f0b130ec41d68238888b0b6c38d871f17ae1c845ea871d17b217d42f883b1075a1eec3018b29088a30dc203823b0c52189c5b28bc503fe0f1c5d8868b0cea30ea222c71b0e422f5438f8bd70f76180c59482db0e3a2f643889245248e017c02e8a81142a078c29984a1244a2f142c486272486020c08487630eca1d9c3b4873b0e7a1cfc3a088130f0a2114439844502f6176c3308477178e0f645e885091acd490e38d872117aa1c745ec862705b63174046924ea44b1c6c3908bd50e3e2f5c3dd86031652017450a805f1502)) (q (ReplayFast.packedGroup 6 0x47406081c682070114390871b050a0a045a091df16e903fe3f287990f061c7438d8721180a0d440f080450e3e300c38885f507660ec41868afb1526040c2e885250a5e2fec5f18ad902be0584583822b06e60e540e780c1023a289407f87210e3617c41d6838f050a03ec5a081cf00be2c1c0af91d081ff1c6c390871f1806040c2978be30a4a2fec2e8878315f62a4c18687e50f321c74602835103c201143888c4502be0584583822b06e60e540e7828501fe2d0402f8c1082071c6c390871f18061e0c57d8a93061a1c74602867511121d8c0f087110be20ecc1d686a10d4a2ca409a818d244206245fb802f161605640098b371672289413e8103021109f602287210e36126c24f87cf17c60f1c5674103805e1c8438d83b1073e0a1413e8b41174e017c5f1849f020603041354b3980b2016c3eb4b3787660eb438d87210e3e300c3c18afb152617c40c4830d0e3a301433a871111121a843f2879906a2078402285f5076207245fd815f02c22c1c1158373038e0e5406080fb166d072642087990e3a1c6c3908c050b1a0784022871f18061c442fa83b307621a44115815d160e16c42ed81c9018203f459bc11d1449056638d871f0e4205646014b298e361c7c3908c030e3a301433a82b90db232620acc15902ae2fec348822a9617015402987d695f70c340f08533025e05e2543c1e3150d1e1638f871d22ed1316446878487bb30ec0b98c98808b01141ee84c50ffb01e4921476580ae19141658d14898b0f74022871b0e422bec54983ad074e329403c80130eca1ff4262812905b91316390871f0e3a1c6c2f885e3075a0e7c8b282fb0d0608ac0a38bfb098a14723fec7210e3e1c7438d8bbb0d0a1c7438d8721180a1c7c60186750ff91d9638d872100f201141ee80130e3a301438f8c030eca2eec33a8b0b0ffb04a43fe4b0b80f201141ee80130db21d961d683a702520b621eecafb07620eb400d80150462483c1a5404587ba00ac38d871f0e42300c2fa83b30762047c02380450fae343a1eec0270b121c6c3908a25001e00340038afb1526078c0418b4100620a14013834b16161cf43b28109092a0f745f94b0b80621c6c38f872118060c4c29981e30f0a05ec584c141001e003400387210e36178c1d9839f07ba00ac5f98c1503b603245834afba4422b640918afb15ff01e40094afb8be20ecc1d6801503192ba60918ad987660eb42f88188959f17d42f5808108d12ae613f86648fab18143ea4ab782c2474255ac35103792a9e33a92388ffb34ec67583ad073e32d417d82488faf1c8438d87d70c021ff23ebc7210e361f5c5f1476782b620fa39fc73f0ecd056e45487968097012c0ad91d0950f05f44f781bc942b1f3443fc89510fd27ee6598d39075a0e7c17f8d6705e208aa451c3ad073e0bf23b5c1f122f50b2e390871d0e360b2c3b58c049117048451247fd8c0e2d023ebc603166d1f5601a8c348f7f2a543488a908f771c7c38e871b180e1a445ff476b8c562de2165c7210e360b2a1a5c7210e3e1c6c6018a9316822f8c303803718690b2e313862d16e90a0e1e28d5303f50926176822a831f1d0c3b54057831e015c90b87fc80af063c90b871b0e3e2fbc38e8bf10e422fb41d883ad16d618a46aa86010c062f7c59c823b00ba015c50f87bb15720b2c90f418f8e3e1c6c5f7872117da27ec3e7808303ea1c6c38f8bef0e3a2fc43908bed0e22063c5ef849d0c0209245b581ff176619d436c8d5a84930a0c314834f049219940e2d1c10f81063e3e7808303ea1c6c38e8bf10e422fb40e2802f00ba287c0f28289094204243b1873b0f82063c5d981ff16d618a41a78248831f1c6c0e2805f150e017450f871f17de1c745f88675031d07163e7801b242e1c6c38f8bef0e3a2fc43908bed0bea17c42f583b307620eb41d381c50ce219d43398bb317d607fc5b58629186e063427b82dd192a2a1c03c812d02e602e40098cb30052047a0e2c7cf0036020c0fa871f0e362fbc38e8bf10bea17c41d983b1075a071450f811f00ee0d2c55c80bd0b1a0d440ff8bb3061a1efc097888a8f7f07843eb434b8bea0ec41d9811f01821f3c04181f5242e1c6c38e8bf10e422fb438885f1075a029c5b582830c520d3c6068c3704921efc3e187450e7e1e5c451818d192a1b7c54381730b9e32cc0e481d115f507163e7801b01ee07140ff82cb80f202e20e2c71b0be20ecc1d68bb31116063e38f871b17de0c3438e8bf106961f3c00d81f5075a0e7c0e2812f157201e40c7873b0faa0b2c150804d0326004c5ed812305460bfc115418f8e3e1c6c5f7830d0e3a2fc41a5872117da0a240f287110fca0e54026819300262f6c0c7836d15f5071638f871b17de14cc186871d17e20d2c3908bed09420a240f287cf010607d438885e307660e7c16687d50e761d8c3c187e5020a05e41ca80c1028207140ed8afa8f9f485c1d883a704ba1f3a026c3b1075a013411c47cf8e361c7c5f7872117da1f3c3008bdf0c062ce45148a1f242e1c745f885eb07660e9c5b5862918ba022c50a4a298bea0ecc1d8805d024128560e08ab8904b0bf4177822a8f9f0e9c90b83b10e361c845f6871d17e23554314825d16d50a963e78825054a1a4425e4a13909a17fa4fdcb390c06343a4f7c78d11421e0a437c73f10dd222e0c68a8690db0eb41d3886b8ce2) (ReplayFast.packedGroup 6 0xecc0228121144a020407f8013097e1624018804d1681162638d87210bea0ec41d98045024228945848052897f0ec41cf83a7075a05048ee8589069503fe269871b0e420ec41cf83a7075a014c0a091dd152617d41d98045024228943a28c010ae626cc4098be300663044618808d097e1f3c40f80ff0e4a30ac3f883c4902717c42f583cb09e91d1602981410e361c842f183b3073e1d142d385ab17e62c1c24381da8e8b152c04081b50e3a1c6c3908c0510262f740d886b502521d12409c54b0102014c0a080450e421c6c38e85f10bd60ecc1d883ad074e20ac43681290312204c549813117ee10a4445845109fa4594913488b8bc6014c0a0839f076602040da81ab03b601142fa85eb085210ac23880e701fe004a436c3a7073e0d02409c05302820114390871b0be20ecc1d681891886204c549486b875a0e7c17d474588121c7438d8721180a0d442c6871f18061c441d683a70aae20d43a2889d0db619c433a82dd177520ae2a5871d0e361b1a409c71b0e3e1c8460183130a661c7460283510b1a078402287110bea0ecc1d881b90f1a1cec3c1884102fa176c017810111151f96029814115b11f160c48a928ecb130c28e423ba46a1a820e3c4c309e903fe390871b00320f241e68be317ee03fc0e34103874e0ec412b87210e3a1d92029c71d0e361c8460283510b1a1c7c6018711075a0e9c029873b113e040c11d861d154e1b7c4358bba84770114625823b0e361c8402283a70762040c1308b750486331211dc71b0e42040c029873b113e1c7460283510b1a1c7c6018711154e1b7c4368bba82071c743908103047618f23e0c12d002508ee390871b0e3a301438f8c0306a2014c39d889f0b1a1c44081861d0dbe19cc5fb8671047617c42f58bc6820708ec081801700a61cec415871d0e361c84602858d008a1c7c60185f50bd60ec41d387c108e20ef41e38bf70ce614ac27181311526017c12e82068f83015c02283b1074e0e3c13e8c5c871f0114390871b07620e9c04887c484fb0974165423b8206005c029873b113e1c7438d8721180a0d442c680450e3e300c38885f50bd62f8c11d8bf70ce61b7c30e83d508e2015c1df82cb1a861a2c0ff838e848b18742fa85eb07620e9c040825d08da0b2c02b423b8206005c0fa80530e76227c3e0871d0e361c84602858d008a1c7c601871107620e9c11d838f04fa2eec553812f0c3a2a4c9108ae9002601f412287c584ba2dd21c7c103002e0114390871b0e3e300c2fa83b307621f5c658802500ca047403e924284fb040c00b81f500a61cec44f87c10e3a1c6c3908c0506a21634022871103fe2dd41228023071e19c436f82cb0f9e09f4009812319490e3e2f885eb075a0e9c27e82dd09ee0f4c096827d06e1091638e871b0e4230141a880450bea0ecc1d8811d144a022c140824484fb1c7439080450bea17ac03f863f08d908ee1d883ad074e0e7c64541c9802e07fc032922100d5040e029873b0e3a1c6c3908c050e3e300c11d86710cea2eec08181c9008a1c6c39085f507620ecc0908a250e3a30142c681e100a61cec3c6823b0ce21c7c60186751776040c55a808d0f9e05645fb85f123b5040e390871b02b22fdc2fa83b1076601140908a2510261c74602858d0be217ac1d68103031a13f454983bd078e015c046849b04fa111a11dc7210e36014c39d815917ee17d41d883b3008a0484512889f0f1a1c7460283510b1a1c442f883ad0dbe187411d818d152604bc5dd8103080e0f1c02b808d04fb0b2c60881ff00622d02081c71b0e420ecc1d685f1031a2a4c0978bbb0bea0ec40228121144a2f8c1a5810303fe022c5ba423b8e361c842fa83b1076601140908a250e3a30142c681e10bd62ad404687cf08e20f1c0e4cbe3038f1c6c39085f507620ecc0228121144a17c41d6818d183600cc54941598e361c842fa83b1076601140908a25113e20ac3c6871d180a0d442c681e10e3e300c38885eb0ce614ac36f861d01fe2ad4271808d077a11c43e740ff8e421c6c2f883b3075a04c407f41038e361c842fa83b1076601140908a250be20eb4608803301ff063454940538e3a1c6c3908c0506a20784022871f180617d42f883b307621e0c07f8bbb00a62a4c299831302f605e4017813102422fdc512803100662d045f1810303ea07fc5ba808b080e0a041de83c700ae126c3e2410387620eb411d40538be20ecc1d681891112011438d871f0e42300c38885f507660ec40e38bfb0a4a014c5128121167201645a0831118b6072435140538e361c7c3908c03038e2fec081831100a62d02081c71b0e4203fc5dd81c717f61f940f0871d0e361c8460283510e22222438f8c030a4a040c1ca88410be20ecc1d683a7031a014c0ac801716160b8c33886a482b348841d983ad0be2063407b871b0e3e1c8460185250e220e9c032827d002648c40ac82dd0ce21a8213ec71b0e3e1c8460185250e3a30142c681e1008a1c4413e8b070b62176c24d87cf07fa2b3a13ec7210e3605741158369033e2f72029c3b3075a17c40c692210e361c7c3908c030a4a210438e8c050b1a0784388805f00a62f8c24f85db240216c46008b0702aa068400941c78e361c843f2871d180a0d440f0871f18061c440af8161160e08ac1848373072a1c6c39080ff17761e640f080450bea0ecc1d88103144a))) (q (q (ReplayFast.packedGroup 6 0x14ec0c44249804a46d2081c023022208b4032410188a601ec05b40ff82562bfa06cc1310b0e2a1a029c28909420412026c0ff009a1c8438e871b0bea17ac1d983b1074e070402981230206015c322810101b2047409081d100261c6c06c8019009e0b6c11dc51902d5040e081824882031c8438e810100ad040e38f871d075a0e9c1658013079a007c16c868a80a70e9c2f583b3038203fc0268103045608ec029824910d60b2e38f871d02521a0c1e6801280a70ecc1d685f103120e9c2f581c10e421c7438d85f50762015c32282cb192a32cc62e805305b60c1c0908c3702e6274a183c01907fa0f4a16dc2cb1aa2325438d85f10bd613d469f84d9157602445b6423b81fe0134390871d0bc60ecc1cf812b0f0a092402b86450596317469f84351a9215cc0d582a503b5040e07f823b0f0a092402b82cb020609262fa85eb244611c2081c7210e3a19144fd9165020508ee1d983ad0be206241d385eb038203fc33880450e3e1c6c2f1851d04760c1c1a5862904922b0c16d8abe86971c7c38d8b7716e20b6e34882da849317c42f1851d0ce203fc1d385eb076607041d6818904760c1c38f871b04922ff40a3922319650c1e38e871b0f760b6c5ff42498a660c1c0f180450e361c442f885eb0db216341a8844502621b7c3018601113e229439d874111121e4c35081bb0d222dc45fa8b3d17c2022c04884f514520f1c50f423b808a1c7c38e871b0e22299451e8a95152e2a441c7834f0b1a0c24314852504761b7a07fc04d0ce21c7c38e871b0e2217c42f585e307660ec41d683a704ba095c30e81c10696004c091812b01fe06241248a3d152a2a5c2c683510dbe227c39d88890db608ac184851d15220e3c29286a08db701341d383b104ae0d2c00981230db503fe02683a70762095c1a580130246459407f83a70762095c8b28ca722f2327a124c3a70762095c8b2804d0696004c091812b049217ac1d981c104ba187433880450e3e1c7438d87110be2178c392822b028e14745ff8bfd157e111409786031772477c59e4725874e0ec412b86dba2ca21aa124cc7f191e228c1248c848db316341a886df037219d6452850990921e4a222c31310050f761fe8066871f1c7c38d87be8697080436c42db828e32ea152c487085509f6093913e848b1d0c3d041c9a38619920acc3fd00c90136390871d0bea17ac1d983b1074e091403e811d0382013402b863d0e360ec41d38c5d04ba036602989df0122280a029c08d011e2aba026c5eb076602042fa83b100fa0474390871f0e3a11b491291f70c7e1a141d883a704ae477c8b281c9114608ac02687d719ca357c1778d36809b011438f871b17ca289c3ea8b42808b1c8438d85eb07660e9c022804d03822b02026c0450e361c842fa83b307620eb41d3839f00a6050406c812123ba2894549804d00ae023460881731885040632282cb18b9013638d871f0e42300c1d8839f074e0eb4029814101b2477454985f5076601140908a25009a1c74602810102b219cc33a8bf7177647dc5f1834b00663044045923316e90566080871b0e420ec41cf83a7075a014c0a080d923ba0f7454941018bea011402685eb08d211b430e871b0e3e1c8460183b1073e0e9c1d68053028203648ee8a93062614cc1d98121144a1c7460283510b1a078438885f10bc619c43c286df113e1cec42088890d4214745fd85070a12315c61881010bb50366026805302821c7438d8721180a0d442c680450e3e300c2fa85eb075a0e7c017815917ee1f9454985330626162413e87cf23ee11b45f1861d0606036213ec1e10e3a1c6c3908c050b1a0d4413e81bb008a0ec41d3809116ea0974390871d085a18f213ec71b0e4200bc0ac8bf70fca2a4c38e8c050b1a0d4438f8c030a660c4c2c4812f177601340298141008a1c442fa85f10bd6178c1d983ad074e0e7c3c687930e761d043ff88a5054a19c427b84fd05ba0ef4096827d0f9e0f1c2368be30c3a036436e82ab17ba1ad460084c317f6051458382db03b6068422283f684fb0114216827d0db6485c1c746db885a485c62e427d874e01141d8861d04f90a963c98741114a1e3439d88890e361c84017815917ee1f94549871d180a16341a8871f180614cc1898589025e2eec0268045136626c438885f50bd60ec41d683a7073e1a9435086db0dbe187430985ff08da213442980570e4a1cc416587f104c207fc5a0860707861d1462f8c4f22ca13b462682a518ad1d16022804d0bd617d430e846d071e015a2c4c1e10b11056638d871f0e42300c38e8c0500a605041a8858d0be20ecc1d68744809b014c0a0871d0e361c8460283510b1a1c7c60185f107660eb4026802f02b22fdc3a2c7c50e7b14ac0f08313026216260be89ef0371056602687210e361d1460085730102014c2f885eb02b213d425fc019033b009c009415982821c8438d85f107660eb4094819d03122c1c0ac8a92809b1c8438d87451802014c0a083b1075a0e9c1cf91dd15260134094819d160e05660a180ff90d608aa026c7210e3603fc0268bf681ff1c6c38f872118060ec41cf83a7075a014c0a091dd15260c4c29985f5076601140908a250e3a30141a8858d03c217c4339813102b206e439d878f0f061cf40be882d0066138c5f183bd080d013638d872107620e7c1d383ad00a605048ee8a930bea) (ReplayFast.packedGroup 6 0x12f61dd84bc89830eec26041cb83be072a0e6c1df0399041e0f28106854f07cc153420f83e2083a106c1f104190eb630b83ac8ccb127433246df8b8a1b7a056c0ad0e851c6e38d873a8db71c7436d471f8e3e47823a0c1ed0e811b760f686dc8203007408042cb83d60b2a3f1c01f07a9040e00b810280a7079402947d58e3248ea3e3c1ef24091efe25591f68e431c748eb412183da048208dc1ed023504660f68118823f07b408f411d83da04720edc1e703b519b6390866c8cd71c8433546698e4219a20c6c1eb0319061e0f58186831307ac0c446f98e3a1be2387c71b0e1d1abe38f86ae8d5b1c7c35646ab8e3e1aaa354c71f0d511c3638d870c8e171c6c38547098e361c2237bc71d0ded1bd638e86f48de71c7437946f18e3a1bc2392c1ed0e49111e0f584468f470fac304475f8da21b32398c3950bb6479c3f646478fc60e522fac3950fde1fb22f8c1d101d917ae09181d124310f860f891848763186c309906e875b184484a43a780fa1f5213ac5ff227a219a137c26f073609d21cfc6170e6108ae45487c6834b185c37e87e480d7473489b4057907a1d7a026c1ef0f4501161d883ad00ae011402682330472009c00b812b002501366878d2707620e7c0d280c104d60eb402682fd10a21efc1ef822a809b0ec41cf81a5018209ac02280570e421c7c38e85f50be217ac1d3812d0fe221443df864707c20f7c009880b099a483c1e58407002e13f412b804d0c7e2194346806b1ac51fc61d8839f034a030413583db10a21efa3dcc69d0d2d1e4e2b9842a8bc721a444141fd83de07f21d9c869113101160d280c107620e7c13983b309fe21444368045075a0e7c17e87f10605011669381a501820e7c1d882730766214468d85e3008a1c7c38d8ce519da191c43287928c8f1c8438f8b131732180c5cb40458bc6346c0d2885122720ecc27f80c1073e0ec4139871b04560b948c387b90fc2215c4158865008a256c32348658e421c7c346864b174920ae38f871b17361a345cc4793808a2eac3018b1c8bc7069442880c1073e0ec413983db11150ece0d280c10762015c2f885e3075a20ac1198239004e005c00983b30f26048c28e4793834a2144060839f076209cc3c9886487670ecc2f1839f0246076a3c9c1a501820e7c1d882730e3621445d1871f17421c845cf871d0f260f6c5c586011ab2357c37e8d610aee1b1a415c1a510a203041cf83b104e6202c1ef888a90170694060839f076209cc38e871b075a2e8c4058d591abe1bf41158d6110560bf2445cd0f0f7f1c7c3df486d8456349a435c0192329219606087210e3e1c6c1d985f507622e4c5cf8ba317422b8c32580c91ab228344058601023e01745c5482b867e1b223dfc7bf10562c6c3008b1090a72cfc3008b2e90a333641338d1a8fe3015c1d883ad04661fc411c42a983e60aa23d1c1fd0bfe48a43d1428383de0a0a426c61122e520964408866902744ec3f948038dfa1afa3f2c6bf2286225a3ebc1f322d51efe390871f10490dc60148812834b1efc636871b0e3a1b1c364805707620eb41d3839f19aa0cfc0d181a519ea00ac1368d0f06e2349c17e80f505de0f6c40147bf87620e7c3f28c6d1a5a346c1368d270f7e1bf43eb47bf8252015c243802b0f7e10aa405c7210e3e202a415c6030c0a2e3a412cba51632181c5c64813824607440b7480b97422c5c3018b9e90071c8438f880317a62efc3018bc090071c8438f8b25164e180459047ffa31a083a3f8c01704911f966368d2d1a36015c390871d0bea17ac1d883a71a4e1bf4022802b1a1e197468a863d0c7e1f5c0948013016211a400f82568faf349c1d8839f075a0e9c66a882519e91cc637e865884571c7c38d873104561a3c3468b8284571c6c38f873104561a445d147d58052074407a47cf912a21923dfc05701ea068c02b83b30bd60eb41d3839f056e0c0c01481d100261efc07647c590ae17fa3dfd20b03511eee01191a48f4300741e947978c9628440648ae68f2717d42f1848a8f1b21448ab4785940e287406789e68f0707c48dd47678ece27b40678a0e8ecf03240658ae480af1c8438e85f50bc61e1402b8d150c7a11442168d030772346c30c807d18da122c23c921b1016220442887831a5a1d9c38d89950bfd1e0e38e871b0d92069c363405780f21e14004808100ad18a61ed83d280af346c1d883a70c3a097462585f50bd6340c236843707a61e0c1ed80570e421c743148be68f071e0c68746298c962da43148be88f0b01e46878cfb0e421c742fa85eb07620eb41d3839f189602046818469086a18f468a8d1b19aa09b432e8b9100fa46da3c1c7210e3a18f468a805707620e7c68d865d0ca209b45c847678dfa349a3b0cadd142d01ae3908ba50e3a2ea41d883a70c3a18a41308b4a80d301ac00380688e8b0784098830f02f91d0e1b081c08ccb1c6414386050cc91d0614a811c8e7716f43874731970a459c5d0418b85f20adc1bf8168809301240c54725896a0a7408f4391839a1e5c45487610f1604141c881ba8e2312ac2c885f88cc71c6433146df83d6057c0ed46dd8966047236dc6810b321bd20e0c1e903811b6609684d08d430d4436e444782c20c6416544458a6e170425285f8871f0efc24b8446869f00a407541cf8bb61d9c0e7434b8a4e05140bc42db83ca02342c581bc8597)) (q (ReplayFast.packedGroup 6 0x1c42222c0450889327e02291f8993301148fd4b89808a47fa2fcc04517110ed602285f885c301141da42df85c20e8416f4c95a33a0f0a647c06f0e65321633d9199104e21ea63fc1fd114322848cc4c738786354c0fd4b9b8c1a2e6c3184c71876e1cd2636c46d003a119a62fc3790e09312e62583c49587213c3f58ac298bb04ac2ba81aa98b7042c0314c578376313e0298c4d8e7e1e42625c1ef2455223e437888e8fff07c43ff4c4584420832621c01f040d30f61dc919298770bb489a4c378d3a19744d645f180fa17c261ac3b70f8930c63ad80d2985745bc0fd4c27a3ca1d0a13ac275073d30861f583c2983745cc60ad16922692f7649a8bdc982318140fc4305860a0f0a606c1f1231a461a603c0232411301604085730851300e03d8453084d220e1788882960f072c12285da8c672c1c3194159804e0562600c73f0f392ffe10d820c97fb0b240fd4be597ca0a9a5fdc21b03f246bc1064bf9841a217e39c885e8e5b0ee43964bf785ca0ae41594b7184262dc25fac1ef17e11afe1d986be97e7099c1064bf1a4560f0a5f7c07d0352028c0754bed83e617fa5f5c55309812eb61dd8bac97d307c48a04af194fa05145784be78ff20f0204bc06f012d225e037889697cb46248cc4be383f22f863d28bdfa276083a5eec84f0fd6183a5edd145041d22b643788ac97b304a41a04bd780f611642134bd586361aba5e9c00d0012047408d829900cd2f2603f8012978f007c1e94bc580be0c8c0c64bc389de0fec5e0c01d07a92efe32e8b070c612ef66388c730bf12eee2ba812b099d2ee607a80ed176b0a3c0904bb3824a0ad25d8ccb1195e0ed25d6c50714212eae28384bc9753134c2a584ce974f1d5c3954ba585de083a5d1c2f5041d2e8627f84d309992e7e2ba812b09a12e6e11e8a1e97270e8c1d482dc97230a4c12e4b8f85e20aa25c6c6cf0d92164c59246818d021b325c5c4d70cf52e161779134967b007c59e829b07a62df625691f496f3135c7844b7785a20cd25bac54103112dc615c820896db0bbc1078ad984262b625b5c5e30f692b6656c820896d3070c0a94b658a0e2afa5a6c59708d92d2e18e8238968711cc27f83e8967f0b4c1594b3d803e19bc14d8297040d2ce616a82088e8312bc3a04b378036451a597c4df10cd02fe09682b6817702fc00480ba96531b3436483870e352c9e36786c706b21be2592c35f0df12c8609682b4963b0f04182cd5303f10c06182839906012c6e110820e963313b41eb4ae795ce133a2b3c55b0ace17e258bc6cd0df22c2e1cb870e96130bd41f04b0790c2284a57dc5990d992bde2768ae9899a2b9e00583d695cb46741e04ad9857244d23c6c41923421e32567c6fb0d312b0e32e860c837f06ac0f481bf0bf12b061788a64957f0bd40a94abb89a62ae600c83fd07a92ad61898730955f1bec3654aa7843207e254bc4a307a52a5617a913695271e7c1ca485b8a9617aa3eec85b11090bce3cf87dc85d30bcc1748730903b20743a84a65858a44d2514c32b05ca0ada513c35f0e41289626983d6943f084c1034a1d8d3a19e250bc85b0bfd28460b98a0f82a21df48d34a0d8e66281e3e89134867b07441a74335866a0ad219bc3370679280e89a8133097927ee1639134867b0cf41da45a18b420d940e049ef88c60f5a4efc38503b5025e07c809693a70ae434349b189ae136c77549959fc6136477b48a9886613641e248a5844607e2451c2e52439228641387aa913f0d8c37c48958586225244ec4db058e226625e91892269215626c8854912f03e43958757012d225689a8893a2e207f2446c7ed0c65222e03c91809107213c440c87f0d2d21e642388ae90eb0b4c43247c98f921c72438c01f07ad21b634e84db0cf121a61dd800490cf10cc1e24845805a2112432c33f10c704a415a485b904e12f242cc01f0415215e03e812322a1215625e8851a32e0f12425c3fd1093009c031484580361ff2421c4330781210609282b6907f00b43fe483d90de1d4241cc69909821bec2a586ce872307841c8419783c2065a0dbc1e1036d20de0f9916c8f2f19443cb40d98a5a036239ec5870e7920d603e8af68f2747f48f8474581021e4a2c1c52d0e8901261918048831704940c543dd80320f720acc01902b10d2e0f1834a871f160c1c746a18e2a1a823f7c71915710f161db83c48d4b1c5c35246a38e2e1a8a34fc7170d3d06ee0f081ba837307840dc41bd83c206f2381c7130e051c16389870487870edc1e143c1876e0f020fcc1ef03f107ee0f781fa82130794084410583ca041232fc7190cbd05f60f1817c82f3078c0bc417b83c605ea20cc3b90831106e1dc841a883b0ee420e46618e3219823efc7ef0fbd1e563f787948fc3212441c479f90921e7a002c7e100091f4e3f087d28f031f843c047778fc21dda3acc7e10eb11d3e3f0874e8eff20f43bf4775907a1dd23a6c83d0e992076438881c902f21c440b47c990e21f223e1c8710f8520c64468830905b22344164801911a2002415c8a1106d01d64548074901722a441a47f190d221e23b9c8690ee51fb644088628eaf22043ab47eb912a216a3a4c8950e911fa644988748fcb224c42c45ff90aa17fa2edc84b0bb51d4642285da8e87210c2ed473b9082176a39bc83f0bb50e563f583948e3b1fa41ca40758ea201d2002c7370009) (q (ReplayFast.packedGroup 6 0xd2411e8255112606a40948304912701b41a48255047a0cac19f8cf507560e941d7839d1982224c1618c8a860b33d467c8cc1060a32221a4c1ed03d20e942fb85ed075e119c05d834904b1295e00580b693ef090c0fc434983da07a400d80b6860b13641618c7e81870eac1d283af073a030c66a40c5858613645f240c39506107c8c28a3114ee0ebc1ce8273097217cc1d581ed03d217b40368101017602dc11e80070036005411884f5060a030c6308c81182e086455391af17e5030e0f681eb018631946648c1f04ce136458a8a6b0062282a061c1ed018603144fb8a0b0432099c60940c5897207b41a484d904ce30a410c89f2818712e40f380c50692136413380c31852086456240c583ce07a40f5806d018a08645558a5715962c545e691db165903160f3806d182603140618ae0979b07ac0368a57162a00cc0624305897217cc2f684f503da07ac6a08ccf192e30e410c84d913ee295c0198304977b0eac0f3839d03d600b417e8168950701b45388a8297630b4c1044b1f875607b41d781eb07d60fb4607802700d2018c00b8232960b18445df4a838a9628c40368427085a07b40f48a7702022a0c5eb84b90be60eac1d285ed09ea1abc34185770ded2c0e0f381eb179a2c0c0a18a8a950b079c0f58bd1160a050c5484a7794ee3122541ccf922d6347a53bc06f18d529c60f681e714bb00ac24380ec946328c42b98d06946328c4523ccff00e631aa449c893054d28c601581ed00da079c075839d075e09b250dc1e703d2186c30c8c5d1ad508ee0f381eb024e08ea50ccc4913b701c467f49c788ca33e2474c2d30d11174e3698632872306e40e5815b0f150d262f985e50bee17b45de84d918f1071e0f681e703d207ac00480070016475c624801b002a0d244ed89c7191204c450c8391038e06aa1c8c1ed03ce27940f589c703d2276c1d583a5075e0e740b58a1b028a327460e8ca923b6088c5d843738b6e0de40e643499912475c67c8c49003633046248015184a07ac0f38b1f148e07a451891d7189223a4061801b001600241d583a5035606a41a48587026a29c416c82ab14ee0dcc1c8834d050206ec3c5879102b61cfc0e685d302090e460f581e7163e291c5388c4907560e9400d82d9055629dc1b991d703d228c447480c3073a29740588a8309360e442db86c515090d261e187f30ff61d243bb803f027a0a141a481f714ba02c4541858b093606ec626810491d3006c00a8cdb03d607a451888e91a8632f409a8c94997b07ac4748d430e461d1c8b791df23ce307c65e82211999479e6a1872322de07b40f48ae503fa10b411e80baa3bf00fc0fd8c1e99b707ac4748d43185233243918747007e086466d4b2d8be617940f681e70bee17b413180c723bd2c7e62480150036475c005800703ce07ac58f8c2902e600c4654816b185205cc65485f3075607a42f683af04622aa4098851909ea2cb28efc0eb177903160f681e704c603140758c12963f0024003800b1892006c00a8b1f0062309258fcb1f075607a41d791db23bd47860a18ca2963f0eac0f483af183e00c458f91df84622aa258fcc1f02e6327401883ab075e04bc8ef8231163d477e0f581e702d20eac0f483a505b20aac0d451dd86d60e528d4d1a90551476e098812f18e5071e2f985ed038d475e00e8c48a2db12a48b6518f87da1a741e1918f0c1d03ce00d8255041503c6078800d01e5474603e81d10bd6048c8e6c1a9195b16540e0425f99ba0bd4656425b84b60e8c12f51c3862a0822218c2890942198a217c42f08621d0a8e0c5cb03b546ee012816ea36f114c3d051b58bba17a4245425384a6093417042518496094417051b3870e465e2e1870e8db70d7c36d518f8ff221728c2c07f090e109a8abc3d922ae2f1c2cb87e2a30314e4354517f8e8e00f28bdc4a70cd145e600d845904aa02e26adc6f30df217742c9870f0d9d24c625481209197232c6ad8930a2ef1bdc344517183e607c4802516d851e038c08e516b89ae34ea362c5bd0d8a1c328b3c5430a7e1f8a6b3c38b1acd45962dc83b50a6e14d43f15157888a17043f185350769454600f83d708522f1c29e85bb0b1e12941da4d618b7235828a4c4350781451e2a9919892bb167c0e0490992ba239c0978908a287166c0e0513f84160c74103513d802e08bc104513987da0f0284ac0f900793f8e258866c8fb7165c1da47c3840e0d6c104446f8f861f6a235c46f0bd211aa77bc74f0ff5359e2e3870e9acb05cc01f4bc58a8a2f126b1c57109a1358629b87109abf11e420e4d5b806223ca6acc44f07f60ed26aac3171aa1354e1c281670b8a076a6a8c29306aa0b826a4c7771051350e1d781f1073a0eac1d28cd49a7734ec1e24d3f885a0f1269dd197233133d61d583a5075e0e7467a4d39868206a269bc01f06be18d436d83d69a5b129c148866c9a4f190c31f84ad0cd9348625886688ffb00943fe4d1b8a6a34562e083b49a1f15c42144d038772457267dc2d305612f6e0f882ed17b533b629c86ae8ecb14d43b24ceb864a1ab2673c15d031133962e183870e1933662288426998b0d8c31d86f699770a740904cb58442183c42f820e996714dc2a2816c9963151c0c44caf8a8e1ab2653c571085200442674ca588ca1e820dfc5910b2e133a022c045037d159e0228566866f011419b4711808a) (ReplayFast.packedGroup 6 0x4a6e8dc8b64a53342143089086a52f1844917529584262e92769c1231da54a4e176820e9dc3048c7705291857207ea7aac1231ea93b760918edca51f048c76f528da0a24a2e30890528c43135c16286209e9f048c7a7528982463d5a608c61120c52c76031806107d6084c58e46318bfe450450987f90fda45bc60883c08c47188c318428389b20b0c14152878c22306a565c2c909b62b2a942c2c702794a0e4149198a487475c9214acb827a2b2c5fe52818f5a2ff293fc53b030d49f6085800f0016316c90bd21700c9496e92d8bfca4f7184483d51f7a41a00e232bc65723ee2ffa93cc21b0446369a390c7210d9949de26c9275844649ce0b983ed24423bdc01f4c11982218c2938c2231ac949be7bd86111ef149b626b84d91e3549ae2a591591a7d46768ce9220a45f17fc91782f29ab7356c59452698a6a13d2933c21b1d2d113603d844d076a11fc213522b8c2a48aa932c297053a02e222bc007004e115a931c4850899498619086aca4bf0fb41118c72a4bb07a40f680b488af0d741ad845707460d741ad811f0169496e3a687aa8f4f185474c46258da61af2311c7ed0f4d188631286210c4546268c484bc832b065405e4a15942a1ee222bc0bd095e02d2226c44d08ad496634e8882a4af1b0c1ac86f4a4ab3a4c929c6191d3534562158c7f1a29493e89a814702792ebe2ee85df09f92bae2f485ef09f929be5d78aeb028a29ba577d24f15de050c53a525186320622927c149028e2912902c4cd249e1342754c28f023d39760fd92051cba3aa2927c58f09f930560fd87a9982a1ea2925c5930de1397616282c91cb948de2169236a49312f48d18150a48f0edc30a922b1151491609682b2987b17fc3e287f9187a0f142088868a4871eac0fd52418432083a91fc58f0b2e10a291dc21b1cc948e617291fa9ccb0bd41078b6b0f7139867308e651d89398626b8e60a46f152c57e4d0f8ae2343c91acbbf085530ee408841a8e5f0f14208919889f70b1461d44f989f6179c27c462d8c2a10cc5414623878a1fec3fb87ad0fe2188c0fe462583de0edc8b987c515061fc43d6867b0c5a07f2209c40f08261cba310c6250c4207f45c587f10f5148ce1318bfea463154c30d82f2a45f152c3fc8d3f9a7e10a222bc4570769398626f8e60a45b01ec2b88d0f2296115c5935229884e10ac216854b1a75489e2a59215885a10a28dfc3eb15c9399626b84d91cc92f7649b8bdc956b078c55a4c1b83e6306a449c6111125220e0f98882942f0eec50b4ae5876e2b923eac7190fa907260f281c89aab078c6aa4ca983e64852561c61115852fbe0038bee808b01e40224281850246fa613c1e3184d300e03d8c0298b312446544b1f963e31626acc3f91ab145468a88426a4030edc39551d783de1cca141c3b70505470e2519200a2f30c5c8e14a3188a228c23fec0150ff9316e00a8c5a8cc314cc8eb42378942198211ac237075208d2673c07b22f11d9618c8ce68d4316e43b2404983d601221eec02707b90d862c686a081670d84059467f8a7e19fa11dc02d047529c603f8a7097cb0e345f251c1871a4702912c54319d532be1938cae997712d465d5223825a1332658c32719611b161c086c4998b167466240ad8b3602b2910c3ed0785487e00980630246485e1918188a42712a408e521186c6483e2cc86f6a4171144183520583f60b141618e64a40312941e951ff899a47f600583d4a3f7049415951f989b60bca8fbc8250f6547c62c986f4a3cf0a2c13551df8536307a8edc01b04aa081a8ecc28d070609aa8ebc3130d4546fe0478246a36300bc11c51af87560ebc11c483d8bee0ebc33641c9851212840e447d5894220f43ea5193a2fa083a5cac7e90cf52bf603d842881e3098c0784a2183da079c57e8a21018e2e528b5c3af073a09aa330c2890cc12ad62998ab4a2bb1bf434c514b80f6116421446558f9e19526b5c6fd0da626ea2e9c6130ba53556189853323b135060f381e9035934de01580ea9a371be43664cf591221a9262fc5b718bd297603f8a5c984f1c5c1898533184e1a8a38ec73f0e39300e229801d180610a464f83d299b70c5418149b1826a0f124cac9b113291cbe3979198999f04a419982b4999b008c9034a9d83c207940ef89d500b62a72664c31f197b15040c64ca98a4616b42ed40b38166257233fc3210cfe1ab264ec295024113c627784f10769325e2288428992b07c40024c178c3201cc60b46238c4619ea640c1870a7615042644c7f8852128c2154c658dc21b32626c01907a1312e36f853b02be0e640c44c398b2211b2614c7eb0f49307e253866c983b095407984650c8234dc3214c17877211e48ae4c0f801600249084be58b961c324f7c01d13dd2f5e2ef85e1080e0fa25e8c37b041635541044bcd87f60f525dfc4a3037e134468d84ce965b13941ea4b1589b24662570c61114252b2e3b987a8958b00548a54aaba33246fc35e4a83876e312a535c3630b32167437683d710e246c2518ccd90b7610a2449d141104a47b2179c3bb232503161b6833105e60732061c54b0bda179451884b9018615e450c80c500da07a40f6801d016a08f405b8465085a00040018cff1a2618546858bbf1a310c160949212818b07b40f381e900da0c1405a800b003606a4195833f19f2330467980c519110c1603681e903ce))))) (q (q (q (ReplayFast.packedGroup 6 0x15842144b9b885a190241cc1f308751ef630b8f808c5f1fe4910462d8c5a186c30b8f9c8c5b3e8c30c8faa8c4714fc27a46218c4607e221dc4d910710af609582bd08764ad215ec12b057a18841db843b05864cf4655928720f910ee21d84090c420af40f784d9107218443108ef5213110ee31082bd076e1ef421d8d3f25ba4ce45cd86150c5a137c85f862f025242e269fc2c319564cac60d4cab85da0bc48204b9b8252406a3d4c7a9254d10ee3de8621057a07bc26c8b9b0c5a4d3421d934a9737188426c82bd03de0edc161924f085a10fc2198b9b0586002c00887770f5a1f4c09f81fd226a06d411e82ed017a386a3dec7bd26792e6e98687c48f7b0af431081ef248e4b52310d2f3057a0edc31081ef25da4aa478a4621a5ae3c7415e81ef076e18843de8b9b25da03125cdc50705e23c1c784861117364ba23dec1ef25a23b849478edd0c2218bc31688390f79031628382ef03de460c3e285ff22e6306c39a87810e72209c2f182bf16ca2a5426086990b56033435b80c49737306c44184d313a518be0f7821b0c5d20e600883b7245d182e410882922761f4c1078b7117090dde3088b9a857b4cbc41c82bd09b2182c7a78fd71f5e18440f892e906ed182e26c8011076e07cc923860b1df2184450982f325d245642a58d3f25b1182e00883b71fe64a5c80042bd90724cbc7698611057a0ddc99a843b8c22136400883b7248e284c17992e922b2152c69f92de86ef4cd426c8011076e491c50982f324d64d3215eced30c224cbc41c84d9001e00441db81f317e2491c8a0884f1426285c17983eb104a1fac8ac84ff0b4a152c1e283e9085a10ec23984291df64ba49ad865d1126194c1bb87130dfa1a4c34685571836182c091883b05820af413d8cab0be93bee00590352682048c7d04ed39da607c48084ed3a65e20e426c90991df6491c9458ed2a59b2d9454a80cd00093bee84c932f10723be626c81f3248e3b4c77ac61300224b3484d93570aee141c214842d10a93b4e00883b71426285c17991590a0e152c1e2842d08524d7241cd32f076e4dac9998ef51da64bd47728ef90c22141c178918322e60cac8c885e31072457477d4ee382463b8a999d33326d707cc9795333876e4cbc976884f22764b4c999850725d2134c26b92f30016463417888831e12306c4e9c69b13a54cce0058f0b26664bca9b4c77d02a54d9e0918f5aa6cb45cc2f1915ca6c7135c3ee536182463d929afc1231eb94d760918f9ca6b7048c7cc4b9b8cba2e6a7ebc1291fad3ebe0948faea6b3048c7a6535782463dea9aac61321354d4e0948f6ea6a304a482b534f82e60ae409e534d825242d29a5c12921654d261f58d64a68f0fb411092211dee35929a1c1f126854d1634392110d094d0e00583b723194d060f9918da31a4cca99fc6c726770e04387532f82564cd4997812b1f82402c1db87c526764cf60918f74a6771ce4005933325694ce609490bca66f01cc74a42d785ae082a99ac12922e14cce1768c1b16e2083a998c6890d060c84676532f8c2241f2996c1f120154cae30a906aa653185483b532787d60fa2992c2b90d114c8e36888e8a2ab0bb48aa53218f961fa450e531f89b2488443487faa61307bc10d9308a5bf04a496f4f4f82523d3a7acc1231eb118c61db843f048618c2154c32b055128361768a0ca3530bb48d4531d87da2b9298dc2c7183547b630891ec8caf184432b531989be488298bc6190f894c560b9813ca6270fb46b253118c32425a987d30320dd4c3630a92cca6170ed42b384eb099149c61f69270a61345145f953078912120c1da53058aee452a397c7f9104e1cba90fd21f00c94c0e30c908ea60318642ff52ff8aee10a213ac61704e92fee1318bfaa51704a494552fda44e2c5297dc7b7041d4be61db843f00de467a97bc6151e21498e08580b6889b498c2b5855f08994bd60948ee8a5e704a478652f1876e467a954d2a91df9493e42a83c50ff61ddc3e9924e8fbb141c17887dd0f714bbe4138884a4c710ac9318428a5db184478c52eb8d3a141c44152e98a0e285a570c0110ff2209c430c3c5244e466240ec2ed230d1a2e30890108c5f134c1db8ae110c21f948b7865d1586182c0fd83bf0d360ae4345862e88f7207423d468b8da21a2a973c2f122b94b961218896a5c7136c8cc52e18cd6348414e829b00c94b7e0918f849f0704a40918f829f0f04ac7c34f8982463e2232bc65d0cad4b7609490aca5b7048c7a852d982463d4a96bced7024e3c4a96ac1231ee54b4e0918ed6a5a3048c76a52cf8e321c5c305517da2fa0aa2966c61120e12fc60f984d917e13cfe0958f3ea59707840f1813699c704ac7774ce1825641ea3dec1231db508a6670822919c61ef42ed52c989ae137c78952c785863c427c3c12302523e1a962d29304361ebc8b792a6a58704ac78952c18252048c7b752bf8eda1f2a95ec06300ce4aee14c92129c0b048c70252b9858637da95bc2c505863c6a3add00f0486385a27dc4fb22fa4a4a068c75b01a14ad6094904ca17f04a485f4c5b8a7a150462d52b38fa20a9a958c21917c32f849534bf98cba08845fc860ca55f184439a52ad8f5a4a9a955c57708554aa68c69292a54f0b0c0fd52a585da4a8e10c92a197c207ea94fc4e709911d7e3af867aa53b086c0fd4c1198224182949c21b2525) (ReplayFast.packedGroup 6 0xf528f1c071086a106a353c6a70a8e05b40b5838505f944be6b0844f088a10aa661c3d71ac2133a60ac5bb07691f6e1ea83d30a6a1f6a421d22b10852f9e8318267200d2b860f8806f225d087e1339052819b4c941db80cd17b6088410981f10e661edc50682b90e6a087417692cd1b722b8430b807f090e21449558f1e819b0874036932505da10bc0668bc90026009c570873910c2136410f4ae1963644dc6ba82671b71087e1db81f11e32360c10f822107da1dac5618f16819b4c941768017003603346c1821f06d70fb458d91850f6e10b45f340cd89b20334166d3471b79087e96f8dea843b0edc99282ed03e22b845068005234e3b4c5ed81f3068a1df410d821d043e0dac9358081198647bc43091e309ae13641664ae180da4c9457084fb09ae48a4430848725b12b86997806d076e4c9425c83bd03e24ccc3e286170c222b8477380cd1f952b86176821b258a305478d8f1f15c23c5a999d3250e724a4c773885125b14cbe9928fc7258a3c62995c4872555039e07381b2a64b422c78a80cd876e033298fc0af12b9033626c80cca5b31ce496c52e583de4b9298bc1f1263d4c0e1dc93169a7f020469f530187724c02654c3bb19511f560f287d483931c640e44bef80162fba22bc02b08ad21a60f88868a5ff1854981484b8032212a97ac08125fd4aae04092aa80cb0054085802300c92f260158bc8a5df01bc74e52ed8656070c0d952df80de396a90ac06d242910ee105843b040d455637086c683e707cc8aa52dd9636204c91052d99cee20747e352d78dc21a0a3b5c2ed0ed54b460118bc8941b07cc50652cd802e0822430c8290ff62182954c6e10c853e260948f88a52f15040334195801600440ca4b6d8e722db2947c6d1047a190a61ec3b718794a2e3ec8330a50f07840f18138a4d7077c0f1814a8e2b1c4c38a86baa49f1e0439c92cc9737196c5cd52499d9e186475e46258c2618928d1c473107110be25c842ea31b1b8431e46b98dfa1ae265cc5071971433630c861b219921562168642885f04a421780c5076e45c4829900520ae0bd4283865320b2141c8b883b700224bcc26c885525d210b420992ff209506568a5845904aa06528c4c299023d3d9e2e1870899730bd465c4ce189b205cc9244caba34612f238dcc650d92349c1cd871a97e307c47ae4b818c323dea44ac61920a51f2e30d8f80885f4b04062c7cb018a07cc15e83b70016004444a8b811956338483c92c51f8210bc3b5918d1c523bec160806f20d63a542bb82a49703031499e4ae185721b843114ad98d0a44f47b34895818a402a3e5c0c525851dae07991db08770ae4109876a885f07cc1db800b15b2469a160c61920f9031606284d9087610bc1db82c1019a3f2c962908a85831364007800b00224d6416182c105de2e1444a87d10f9608f43ba87f922de04fc09e83c507864a9c0da809102e210b41f582130432086c05e80671ae10b06160821b21150b0626c81f3076e0a0c95387ab22de209c5708a13162a103c83a40cd85da07cc28384bd104220a43bd913b10fe1f4c0028b6502a22a541078699170a2e3c0ef836d02ea033413d871306e60b045494ac182463dfa062c43b018a2b0244cc31705f90e361c6870e818b0edc78e82ef25a6141c44c80c51e223c5478d929304361edc3d787b515c245bc2f184d303f6274c34b40c59e3218640624ac1885e3b9a44cc50709ae462456046238d121a1491f86229007134c992460b8c2e200a21dc42f26be3bf421d8fad202a4044806860b20111fce17885071131194e30b93648c170b0c26c81f3076e186498b8a8305e62fc48a08a1718361eb420588250d264a9c3028652885f10bc30587f302820a8421d82ed00161364702909906020af41de80112686214441c861704de3a7c24290932142099c2bb8b81245e13e221dc1f3057a0044806843b107242fc242900f202a15dc9b1922f2025182e3f9842f1dfa3c6415e800b00223c5478e934326c6141c30586171e36130478f854b08563c5c242922e8fe7048c3f9522f8dc24cfc632483989b220e4213485189b2121c8c28839885610b42a588508fe74b4c26c842f00223d7441c8f7b0c2e3dfc7c082ef0aee10a4215842d090e0f1473587f32276461a8d4c6e10d1145161779186a25f45148c3510580de37fa785c1231eed10be0058f0b085e402483a8e0509b23c42217cf0b085e1864808800b2132381426c8f189e1710bc78592d49ecf14fc357485190a22c52785c61926ad382630c8f18885f0edc005842f2682382426c81f325d24052704cf0b1e0a141c17881f3076e4ba49758c1b1106134c15c869b0d0e3c2256cd16915b22f6a702c507097a182e176860a9973154c8ae92ef098132de0b98150885f4b4c26c81f3057a0edc00785ff0f8a2fc450b82f30ff21f4c1f5852309fe0f141f492d5085a16940058553086a3d9c2178b8505720b1c10491df02463de4079863d1c121b84702442f8a1e20c40918cb7197210ba7b3c1231ece37f412a91db23be1902880c1231f4d3db60918f6ca17f405c30b9010a037185c6df4fd7842635926a4cd4909793ebe95f91349f571db43d74efba106185c83e4ef9a0d6186c8414ef5a0ee185c8384ee19dc2186c30c912e9dc3441430b91009dbb10a46a0845507693b4e0f991a89a7f11fc24283b508aa)) (q (ReplayFast.packedGroup 6 0x3eb40298d9f002e4cb401380fe844f07c48069171265a04b480a8921122d014e1cd81f1201a07bc7d6802f02e608e446d8725116200d447380531d1203e470b91db201e19bc465865d202108965c682b480a7236c39288b1006a239c0f8900d044a089c1cd839706ce334c0f78fad19ae4cb48b880c111ae020c00d91db1762403c2ad866f202623ec46586d70e3a014a46bc397265a45c4515935711ad28ae8b881b5067201f49a5472583e24034017839b03de3eb48b8932d025a1c940158b37024232ec51547258e4a047c515c8f30966181447349ed9132062247fc01f2452354410548e391c623dc34788fe93d705cc77e455b8de61be42ad89e98b3240924e6c07f01e924863578ced0a7e133248bc69d124122b618f9244913314ec2a084cc9057197483d46b38286245a331d1711a864ce2322c2990241111e29a85990769102e1af86f4840700940b4419987a613d20b3c40b0afe058e39d882b0aad055e3258663115a1c12059c07b002502a615a82fa814f17a40e0409b896a4cfa021c1e503be010c68286451942009404d84d30246029c223815d190e136467b801907aa0fac02d8a9d13d6004c25d819913d9029e0218d050c8a328404d84d303c607840ee8c8709b233dc00c83d507ae100c20280a702ce02a451a84bb146e16fc38840a983ba167c0ea83b4814f078c0f081e503be28ac4df859f015202cc02e814f040e290451f8a4503ee32fa04dc6451942048c04d8c47008634141018645194200941dd81e103ca0b940538cbf03de334c64392870ee21dcc3b68757103e46640098d0900da086c04a813b22e631a4207807f19f904ee64792fa814f080c09d81e303c20774172809f19e2029c15c91350d66321a053c2030136311c3228ca1004a07840f2820b047a004c0368c87250e024c3ab8770813f0b4c99a409b8c8a328404d8cf119a6049410180250086341464381f107764a1c3b9801300da469a04dc2030c8a328401281e103ca077c1728cd3014e055c0ae8c87139a32fc009843b0136027c4ea40a799a60a841018645194200940f181e103be0b9444c8c87139a32fc21d80a7013628ac0b180129133078c0f281df137e01841c28898939b0b0c7d792868407010c6828009003200546438cf7188e4a1c3b987770fee0f1421a886119f904ee0218d051a3a080c00b8c87197e136c164813b1a45080e68e80431a0a080c26d8c8689e70a5410342039a3a348c27982030572321c09dc1e303c204ec3ba887b143a3422279c6451942010c0f081e503be13cc0ae818113aa28e44f444f38c8a3284012804303c607840f28063137a273429e859b109613ca101c64519422e9c69180250086080c65f8a3d1a3a34140f181e1190e0b245658a73145e084c2cd81af00cd28f668e86451942010c0f081df02ba060464382c915362bb451cc59b09ed080e09282f905ee07840ee81df04060b845bb8d291472057402c8aa3245213e251cc1e303c2077c515816717ca28d451e868d0d5628e2694cb8905692e9e68e82e519e22e9c6434203852a0a641014ba783c607844fd82c70d671f443ba813a8c8b010c68282e5190e49ac3bc876d250e134c26c8ab919ed092626987e3197d010e172804319e2191412486b31942321c1618cbf002e0824669821324d61df43da820e8d670924322804319e245c40f081e5024e009464382c3197e005c009820b00da08f407f8081188e33f404983b9174d09261728043049233c2322c04319e20b9415c8249990e078c0f08faf026d053e1ae81c08087010c15c8c87025a078c0f081df05ca4b2c3b7877b0492133481284ff088e15740a78d291942059c5154249990e0b9402182b925961dbc3bd86b3188e1dc43ab81e103ba079412485730ad215742ba8cfd0db601c40498095047a10b421a843719ee344400c84e50c8a0f4c25883b48d67078c0ef86b29a53078c0ef835d03821ace3fe814b19410926643804305724b2c3b7877b0556078c0ef82e50db213fc0a78ca10ffa059c0d681a786ba450a0cdcc47158a31a2021cb21025a078c0f081e503be2194694819b0492069c0d1934d1456275402180128493078c0f081dd03ca077c36c902519ca111c29a89bd14561acc6a985c50b32044c1da419b990e2c8466782491942078c0ef82e503361b6481284ff09a6053c3bc876d250d09263fe8249269e4d349abc1c1195a166c81244eb89d6133a9a7c16703461b629a6c1e303c207940ef8a2b009e2752124c02503c607840ef82490326067c0d38a2b088e1b6255bc69d07da32d251dc319156d1ace0f181e1146e28ec3598a3ca6270eec399520d963608849069312a47f4914590820904160bdc17c8d50956f14ec55b4aef825a28448d382e50ee64d3c1594a6f95de29ba492c58f0b7a0ed248bc91712421a3c4925229803e0822812c12d099d336e91f922890130b4c10247cf817e336c590439f90121f3c1cf4b7996f2407c81284db1dfd2de69a68b791e054d3626f84d9207d4d2e09481a9268f0e1415b5343868a0c2c323533f853a047299ec00f000e0b4c99cc2b3266b2f4415a5333801e13340038cc2a65f150c35453258d121a0c2a183210d5d4b7e0168513031a05a296cc6410c7a0d8c966c5990de948d627684cca45748d421452298a6a34528f7c58f0a6a16e41da4cc39986) (q (ReplayFast.packedGroup 6 0x1120c9c42f1a0d062e1a08129008901a656e8069140a033c4f2406983da079c3b0405380a60e941d7825908b233fa029c5ed0bee0ef42048469014202c42338255085a07b40f383af073a09b469b83ab075e330402982310bca17dc204848b075e0e7413683ab074a34646128cd518d611e413382191625014e11e802703da07ac58e400183e207bc8b8800100a63eb40c582e500d20b3c18b82f7063648a45f890150cc6401c2838ce11b3d01a60f881ef1f5a0ac4034819309a607c40f78fad0562007c80a818b000245c46a185fd0c120b4c04f8bb10d0a082c09286d1047a0a4c5f886b30a0e2f1c25e842d0c76208c446900e8c1307c480a90130c121a748064609832607c40f78fad0562007c80a8001097245c435a8bc70c12165c4d184f70a0e17bc2ef854117e20494016816b00260fa421080e509151ad60f890130326134c0f78fad0562007c80a818b05ca014c00084b922e214f40d783fd031a47cc2cd8599201a23dc4d4890f136a04bc4b18a1d055621dc4ba887f0d6a1a54557901683270ac40f8901503de3eb4029800122e24034034871d2026136c0c942b1800207c4803842f00a613640c581ef1f5a45c46a1900d05620b4c15a8bd1002e367c1f6872517aa1c7c29f89768e4b07c40f78fad22e20b4c0c58d430002401c21782b517a2006c02984b90d0a1c742cc835909ea07042a0853d12110ac60f8900d202a1aac158418b831607c40f78fad00a600048b8872509a6136426d90072026007c3f182d31762082c1fe83250ee30a4c11c4725831607c40f78fad000245c439282d30566002c2178bb1200e0c9403447259012062c34d8053000212e48b881f1113e401c27c842f12d6266415982b90ee221ec3ba813d02e2051c3928bf0913f07c40f78fad000212e48b3889f0fc613cc5e3489fa2ce489493092289013062c34d800109fe12f440f87e90ee245c43fac12905651dc60f881ef1f5a45c415c82d30cf2404a0c5c1f103de3eb400091710316401c2178b3f03e2062c3b890148cc700040f89007085e07bc7d680170cc61dc6158900c8cc707c40f78fad22e20b4c33142b180a600040f8900709b212e480984f903271a744cd418b83e207bc7d6805322e20ac4167913d1b3e062c0b9819317e1062e0f8901522e207bc7d682b1059e48a4191900d03160e648cb88e2832747ec8b8418b800245c40c581928e4b00b40b6419383e207bc7d6801f00a645c46a189a312c223c434e812f2026243499e819319f51ace1fe82388c1307c40f78fad000212e43f18609178d0ac60f8901500a600048b8900d0e4a404c26d869d13360ac415c8a1d10f61dd4413813d097a05c427f818b8a0e2fc4016818a856325bc0f881ef1f5a45c46a191fb056223fc5f88b7506fe0e0435988f68e4b07c40f78fad003e45c46a182d319f62ec4342820b11fe0a4c19d8239198a0c1a36bc32305951b0e2178fbc8c6f15040c346098a6a13ce2cb84f6831704940b64069a2ce1aba029c1f11df900068b8932d03e207bc7d68001059e49148bc8001265a45c40f881ef1f5a0b3c922831b06324054806805320261a7447b82f717e2005c4f58d9e80a707c40f78fad22e20004167932d248a0c5c914900705ee2fc418c831b07420ea48068b390e3a1a14404913d1dfa006c269825d1b3e18dc0b992730dae23da000c1f1201a07bc7d69171265a04b4000806909a6014c80982d30cc613b42738b21248a005c8038bd51b3e1a1491087f5237a09f4368832b03e217f42a586c30d7a405a029c06909a6014c0f8900d03de3eb499691711a8619c40c582b905a219fc66a8efd202a1a7450e887710f61fac3ba813d09e6401c00f84e90e4a25ec3078609078e084c4c1820704a6227c807862713691c960b881f103de3eb41f582271b3e00cc01b88cf053224d2279c18b057207c48b881ef1f5a3bf403484d3201a000480a8a1d10f61dd409e81710ff2014c1688cd5078648841f58d9f002e00941168066831719c4034800103e240340f78fad22e24cb409684f3202a2484803869d03161b64392858f002e13f46cf853d07da25ea392c00122e24cb40f881ef1f5a350c91f418b8a324cb2034c00122e24cb428c92228003014c0f881ef1f5a45c4996812d0e4a491415c82d305a233544f6800103e2404c77e900709be403403483eb07861fdc3f88a1d202901a65f881f1201a07bc7d6818b1b3e005c034400183e245c40f78fad265a491477e82b917e204b400085fd003e22c436c84cd0a9647cc26984e511960fe45e38227085a11246cf9009262a106c8d087709197350c2b483b4916307c40f78fad003e45c477e82d320264cb40968d43198619fc46583c711620c1c6cf48b183e222c480648cb83e240340f78fad044e367c458c17311ee1a7480a472580a60c0a38ec2d30d0d1b5e30188f289e707c40f78fad00a64cb48b88d4311fe2c82113c01f00d308b42798068831705cc1f688e680a745c4996812d00a6062c17c89ec83174cb48b8812d00a622641b389ed031a14648dd4053a2e2014c5f8802d0315014e0f881ef1f5a4cb477e8053044e367c337c023002e48221b3c12d06fe4d1a113c39b03e240340f78fad22e24cb40968e8906ce0ce415a82b705a60e0c1c29013202a2484113869d12aa031c06788cf2426263a1b3c1f103de) (ReplayFast.packedGroup 6 0x7b41d781eb004a006411949f598d623ec1d7839d04d617b42fb808308d2014c2f2848b069125de091823b03ce07a40d588fb00a6048c11d8d4103ce07ac004800d12ee05a4155820a93d72c444f9803314a123ee11d81e703d2020447d49b584da0d3a11dc23b136927963b6862293bb07c43db49b583d6079c4bb8125136a13fc016816a936b341c061854b0f0b0eec4da434983da079c0f483490f0a27745a3808b1561277606380cb15f127660f681e9085a0d2405d8c4892ef25dc67949c78ae615dc12c49b592ea13024d4c1f1140d268e02980ba8f530b0c3d4499b80120f524ccc45107a508361e684ce81a7034c8e5820c931f086492142a9995207c42a587d1055235024bdc97b1a0d260e5ef866292ef048c4bb497b885e33e24bbc2a1177925d6002882884b3079c0f483a5073a09641a08081035125be1db83b91a7925ae0028c3a92c710d409d425f877210dc12f8418869307b40f3834912c625ac04889e3019e27f24b5c1ed03ce07a44ec80cf13a9258e0f381e9011e03240468a988693258c046834892c707b40f48a010122277235ad1a10d69258603e81aa92ab097c20e4935985a05cc648491798c6245c609489d8a0e2272490ca7f14f61a3454049178d663182487c69d196924363dc89098bc60f9a47fc33f0aea350247dc12303551e5e01b803513891d9e0a3814914850d260f381e91566031c550425fa3421822029c0531a31028667c842f014109662f283a50bda0e741a085791a8102de2a5876080c3018403e8c6a80d3079c0f483a5073a04ac62e8d3880a701a403e805318d501a6029806180c20ebc1ce826d03da079c0758c6a80c300ac63540538bee0ebc029866d016d014e2f285f70182122c1d7839d04da079c0f5802d0476048c0b48bbd05ca014c0b584ff056a01843b3833f00d2461c66e8cdf0aa633ba034c7b50bc634948ae8d2a80c317942f6833f0af1014e02981ed03d608040ff806100d102de1ce85e50e1e02dc2fb80c109160ebc13683ab03ce07ac181825f14d22b7c8f08b7e816f0eac1d283af073a23fa034c5e50bee030424583af073a09b41d583a519fe309466a847904ce23ea029c5e5075607b40f381e9074a17dc1d7839d03d6096412b8053038e01a400e8ca5016e003403b916b069208c41ef83db02d619b43878c6b1a3223fc2f983ab0d5e097c47d8b9716262e643018c3284bf0eac1ce830303da079c23c87971a9a097c5c348ff84ce335247dc1ed03d629a4504803116250d261fe8ca4838f07b40f4801114ad01a667c8053075e0e9412b83ab03da07a40f581c7016e003403b8069046708cc03040698be617dc203916b0bca17dc2458c6b069201a23b3c1ed03ce1d9c51041c7875e0e9412b801519f2020c2f985f7080e0d240e348f787760ee46a2405380a60e941d78259138e095a09dc3b709be213a000c001027523ce0008c8e91e3000498948e780022bba421c0011085238e0008c3c91b7000492746538002194a46bc00118e1233e0008c349197000491848b180024c7244fc00125d1225e000930291270004957488d80024be243bc001260118c6000863090a700048a6484f8002467a426c001233921260009246901300048fc45d38002174a209c001082518ce00086328e6b000439a47c58002305a179c00105e51e3600088928ec30004681475380022132399c00115851cb60008a1684eb000413a472b80021cb2393c00117591c960008b04834b00040d2472380021e3238fc001141d1ad600092008d670004508466380021c9a311c0010e451826000872a8bff00048d345fd80021f121f3c00122e50dd60008a12856300048a041c9800217fa0c5c001109d00160008004812f000444b4053877a079c0f485f70bda014c2348097083e10840d5842f0256341a04bc0970316014c11e842d03da079c0e4801101da0edc63580011892225c61241c9812e0e941d7805304ba18ec2f685f7077a11a412b81c9249a002410083bd0756188c49086848393025c0f681e705620024076839d23ce0e941d7805304ba17b42fb83bd08d2062c31c863b0c3a17cc1d584070d5a07241a4cc2507da342a158c0970bda17dc1de8053249a11a20e4c3ab075e08e415881c8812f10b402985ed0bee0ef4234809707ca003421580c306910ac61ce91e700d2319c63d8221182501a60f681e700d1025e1d283af00a609740c583bd0be617dc21685ed08d218ec158800f047a00ac1f3920500020edc53b87230ea62c7c8cf8e6124da025c61741c983da079c0f481eb166229545648aa9166a2ccc4fa8b110e320a24189858d06a212841ba8ab5039216ac2da8853083e2caa1a4c00115c90ac6003800d075e0e9412b825d077a17cc0f381e90bda46bc5d882b109ea31742f984d3001a17941d285f7073a0d0476e80c303dd0ac62f983ab03271abc341418b80a6064c216818a832707b40f383af073a01b453b802304da03aa0c5c001075e0e9412b91bf002e07b40f5884881430314699405380a60284058842d03ce07a40c982b118ba35042f985e503ce0e942fb839d03150ac612a8001077a0d242b880c3076e0eac1d283af073a344c66a8d2b0c26453a0f8c0010e6507be00092f0832707bc0c9801283df000400783b70be617941d581e7074a17dc1d7839d1a0e322c26c919f0186)))) (q (q (ReplayFast.packedGroup 6 0x33ca048c1e703d201142a581ab0256002c6248061085a02d403481ed03d611440488d4f10962974617813b18f203e44598663012e4b943a4823d1996287c01c409183ce07a4022854b035604a41dd81e703d201142a581ad065602d40f887d1130633cc5c78d2480c331240f5806903da212c61280450a96030c0298061130603e40488173191102460f681eb04be024412c40c381024bd40f381e9074a0e744b781ac816b079c0f4806d018606ac007800b03da02d4076848702ed02d60f381e900da030c0d580b5038e29da05ac0b500a602d4061806d00d20e941d78c9708a6097205ac0c303ce07a403681ab001607b405a8a7682ef07b40f489b5143104ee0958983192605cc6174101820200744da4045808a13fc1a04045808a01a40f481ed020229c453b8785027501160ee81ed03ce07a4022834900fa28641828c5d11ee0014408802b01da11cc0bb8ca91a8a0b0420e41779a5e225420e404583ba291c0228177148e1e146494177930615d447f8c911a8232341dc8c9b065607c43e88b8e808b014c0ee806903da07ac0bb83b911ee212c0958575008905de1568a4700d2260c0bb81ed03d6212c186891718de0bc463e430d99fe1f1468c4045930624d402242ad9306291c0ee806903da07ac47f921d05ca1acc4258785185d07760ee82ad19fd01162f985e503da079c0f485f703d6011451b89d114c6022c62a42ad948e0ee4002881100a60ebc1ce8c6b1a56186c20e841b08e609ac4ec41dd855a04ac034898303da079c0f5807d069a030c0ee884b005624d40768a1b05ff0ee44aa41dd855a04ac4f8834d00fa030403485f3075607b40f381dd03d20e942f681eb005603b407586c505fe48d451a8a4b139e2a4437a86ad241234b4389837906e62a3c546801f1516056c1a882e3051229d4186864685ff01f40f681e700560f8c07642ad8bca17b42bc8d41130605dc2f985e5075607b40f381e90bee0e740f5851d14462a245808abd02862f2c17f82ad055601145db8053025e2dbc0458c3e8873114466c800907a50d26034801d00ee014c92e4341875e0eac0f5806903da212c11c83ab073a05dc18185e5075e1c3c136883d069210e435a85030c9a0d0221cc5f307561abc1ce85e50e1e260c21c8a8517062f3c591864d0c06355a21cc5f307561abc1ce85e50e1e079c21c8adb15ea2bcc326868d1ad110e62f983ab0d5e260c0f5814512c2248452986031ab90d264c181e703d610e45788b028683260c0f381eb06820d22281c9830a0633a235ac98303ce07ac5428149028e293a281c2f51ad110e64c181e703d62c0c0a4814714990d064c181e703d61d9a106d30d261d064e00680628143002c1064069814204a40f381e900d2020418289e319f104ee4f08d06814302844e38068814301a44f080a0826f05cc2ff8773026d01a603480c30a0501a667c8069027610b44b540698bda17dc09d846903ce07a403c8193060a01a468f419399fe140c061854b027610b40c9841b0c3634aa0c9c50319f2030c35a40698bda17dc09d846900f210e40f381e9035217cc1d2839d00d20d0427a85f70bda04ec23385f307561b840c9496f97b206aa281c13b0be617940f681e703d217dc2f6846900a6011400591ea887b18440e4443983da07a400589b486932b8c0a18a6c8553184c0e440918122270a12cc1ed03d207ac12f8a2d011e26f209dccf904b24bd44d189db076e096435889830be607742f6813b086a10fc21c843d181632446a3805306924aa400284fd1a9620a45dd84df1a8a12f458a85b10a06058a09dc259130604ec029825f069205140a183b703ce07a403e8c5d060a341c1548cf2869327544b7425f83d207ac4e48a328277322412c8c6b0276014c12f92a91a3d097e67f8d1300a60ebc1ce861504be11cc1358348939307b40f58a5f011627224eac1ed03ce07a44ea8a9f0116279a4eac1ed03ce07a4048808f13a925ae09d8c8884b333e412c81e703d227e44b589a383da07a44d18c4892d7096404189fd12d633fc67c8435143228042a589fd19fe33e421a8d2b0c36020c50c86b50835280681284d303dd25ae67f8a191a56341c2a9896a93fb33e412c81e703d227e6094808113c706ac0618d2b1a32185c46b497b8a0e1e124b7c1ed03ce07a456a8a99011a278a4b5c96f19f234ac4b58c4892ab11cc4aa425993f225ec12c49f9874a0e741a081e703d204ac0d489c700f231244b78d410186152c67c8d2b12d733fc21a861b12d5278609589e093eb1eb42fe49c783ce07a404089c7035527860f381e913c127c60f381e913e127ce09888e093e301f40d449e18ae602040d549c187d61f8a4dac05323d5260e0bb8ca292ef04a4903496194fe05145e748fba276062a1c8c3b900e207c211dc21903f508ce00383d4846313fc3c2417782ee17dc2f2823b0be6079c091804482ef31240f681e7075e0e740bb89b502ee08c40f5802912ee0eac0f683af001208ca1a6c1e703d22582118c1e703d623ec0918177005205a41728083143225dc1d583a5075e0e7467f8cd5184a33041dc8219130505de63589f512ee23ec029823b02820eac0f681e703ba07a41d283af073a07ac1358231181233546128cc1043203e44fc89d7138227844f989f10b020d342d5827904ca0e440e58177152527d64fa89770756) (ReplayFast.packedGroup 6 0xd0c5ac852b0e76176c8e382450372031c50d409b86c60d641af8b5106da0d94556871703c20d0c1d1839516b6052404d878b238e229c0ad880b039a030406489ff023e00bc28b8b590a561cf439d8a5b0922016c5a9451786c60d641af8b5106da1e142238b5d0b862d8c0e7c6b70e0a11e42ab414986be0d8c1ca8b5b06ca2ab42c381490a6a2d6204dc35f06c60e545ad835916a20db41b28aad0e2e07841d083430372145c5ac8a1b0a560b2c06381410136073c4ff451786be0d8c1ca8b5b06b22d441b68365155a1c5c1d083430b321e1429a844716ba170c5b186350a66296c16581410a2e1cc231ac36306b20d7c5a886b706da0d9455681e106860e8c38389c70e0a2d5432583f596be18d48fa439586c60d641af8b5106da0d94556871703c20e841d1852507ea056c41887370926123c1ca431186222d52418c3a307420d7c1b18365155a0d645a8836d07ea1e6c4188525072e161c2c08b5916ba05242ef854114b60514287868d11572d8c3cfc6c10e1905261b1835f06ca2ab42c08b5d0af605241a443f58a4a1c5c0f081cd039603040648141028a27fc52d811f00b200bc02d8b0d16a6181c24883f50fce1d442c38b7516b11c1e0f088ab115e471c3cf88470376073424a80830182287a0a4c36306b20d7c5a8836d0b7216f45ad8b630d1a288c38388af0f3e072c0a08149028a2d3c9288a5a94470d8c1af83a30c9619b45af450d8692168c0a081d515a60db40e5879b0f3e20c44578a2b16ae288c25c8517024e2d6c26885250a1a20f43468b629457168c2e385bb0b822d8c5ae8b5b0d6e1a343814a238692168c0e5879f115e1cc42c08b5d0f0a20f45ad8b630d1a1c1c32591f516bd1cc60e58799238e056c38b81e1037613d439887370a5e14cc5a98a5b078e06345aa805b011a27fa398c491091e2d4c1e38b548d5b19f435646a382820d8c1ac835f16a20db40e58799238e056c2468365155a07841a1858b037602344ff84b509662d7c5a987190e6e14bc2988b61030b296c33e8cae81370d0c3cc91c70376020c122815b06c60d7c09a84d314360e841d181850312063402d804f16a614a435185db0e322d7c42b809a8d470d8c1af83a3092e12741cacb5516be0c4631a8b7c830b17bc2a385450a7604845b08b5316b6016438b8b0d18b20c445ab864722da09ec5a240c796a20db40ef83a106860e8c0e581cd028203040c4818519620b2c2f7851f0a8a2d845ad8b530e2e05245a780c713fe016408e8b0d01060c4430381bb0f1e14243ca91e5072a3164351827b16ae1a345a28d6716c5031e38b80c116a20db40ef8343018e127c5a2873b238e06ec07d8731062247645864a21892e1cec8e381bb0106023450fc11d13fd286e50d8a5b02622d6250dc135025e298250cc2fd17660c0a0e7c1df092a03242da81ce814f028c053818d0bce17bc0e083a30241029e1d483a1014e04821bfc37f03b5285e02a91d282ab05545ba4a13981e215a508c59709560d22507c597078e12ac1a4851524d128263498702828728240a18a590292294a0a1c143028a2c8a504cacd147e051c56349b583c614cc42344a1894226d20bdc14502f5281e2a9872a8c43186412184370cba18821ceccd9192e0e744cc4a0389ca0d22500c453076923fe27688fe8d7f1afc1f349fd915e1e7c1b949f99b4236a41628d9293e33e7c7a982c51f09279e10d8d8093c711941eb49e187721cd24cac9951fbe3fec26f8eee93b70b246f649d98abe10a24ead2c920ba136c78749d1a4da41921aac35504ad273e79282c51e912726145826c902b20b440a49c78b4e123c0b349c3938603840718ad093872b5c06f8b48937b09fc8ee49b58512041a4d1c5bb17ad260e2dd858f09ca0d241ce8a9680c305ac0b7854100c125be01481d102d50246014809092d70bb489b91b902a5258630b8c0c92ab1f344108a02873f185c23c839f0839195632e8655031524d6276892487630ec49948ee0924b2494266409f8442463a022c045013d24960228cc28fb701143ed4447808a111a490c04519b5245e0228d1491ff011499948f7808a48aa41ec04512491e1602291ee8ecf01148974711808a34fa362c04526151ad60229306889b011422645f9808a343a278c04509e117de0228c0284a301141284253808a094a2f9c0451ac117b602291568bcb01145df4567808a3542281c04522c911160228d58876b01148a843af808a159a19bc045066d0eae0228710874b0114222439d808a327a1bcc04524050d3602285f8869301141da42e1808a0b821a0c07300090ab622482ad061b002421342ad87f211241e9425f808a00ac03f83e923de10aa12cc045090a0ed42cc81ea83db011422883d7079e00241fd83f91462325c1da859303d718f432182971fc507a62438cd883cf2b3c36741dd849a0a6c10341c780fe28c20bbc07d03ae2ee209dc3b702030f14061d15906e902d600a8afe812307441b8806982d6018618c818c80a70114093801907fa14641f4862907aa09f40df84a309ca3052022c06903d207b40808045010233fc02986191a31014e022807d18d602d41dc800510220184216841908f23462022c045012202d40f381e90a9606ac09588f703e21f4403481ad0656260c02980c3171e3b4c15382b910b233441618c828187079c0f481ab0252)) (q (ReplayFast.packedGroup 6 0x2d441a183a300b62d5404d805d0e262d8c2e585bd0359017624b85a303c228842ed80c1048a145c56985bf0b9617245ae8b6316ae1adc0b3405b86be0d8c1ac8b5106ca2ab42d1804716a607841a183a300b627fc02e8ad300be026c05e85db093a0fd205ec35f06c60e8c38c83f48137177c1b1835f074214a42978b59010b1ab45b0405f86860e8c3ca82450376145c04180c1023901760f0808480b70d7c1b1835916a20d94556804716a607841d08343093e016c02e8a5b0a62017c56980858b7e172c2e485c516ba2d8c5ab8b5b0d6e1c4c1b78c590fbe0cc202fc5df0b4617741b6805f01922d5c1bc85c116c62d6c3898145160d017e0e6879d02b61cfc39b8393020d01761b2836306be2ab41ac8b51008e2d4c1d0805b093e168c0f083a300be2b4c063805d0135017e2ef85a30b7e172c2e2876516ba2d8c5ad8b4f0d6e1c4c1b7852310f2282202ec49f0bbe168c2ee81e10192031c5ab815b06f217045b18b5b0e26148c39b405b8bbe01460178033031a296a023c36506c60d7c556835907420d0c02d804713fe01441a4805d037206ec041808d16aa017c017818d14360f1c5d786ef08e1017e1a1835f06c60d645a88365155a078402d804713fe01441a4805d037602140468b5501fa168c1d1805f16c6172c569836d039a026e05e879c80bf0d0c1af836306b22d441b28aad03c2016c02389ff00a20d2402e81bb010a02345aa80fd0b461c4c02f85bf0b7617cc5698b5716b60dcc04d849502b62d8439b85210a4e06145ac405f86860d7c1b1835916a20d9455681e100b6011c4ff8051069201740dd8085011a2d5407e80830b462d7435b805f01b22d6c2e281ac80bf0d8c1af83a31076063c02f40fd81060d242d1893f01fa047c56985bf0b9617145ae8b6316b60dbc35b80d910761f843ef88af065e28244d4411f8692168c1b680c916ae0e941bc85bb16b62d8c5ae87130d6e036441d880b0fc2091439b88af0396141438140d98aaa155c25d84090f7e2d6202ecb510692168c3c588a702b6202c02e80d915a60db406481cb16ae0e941bc85bb16b62d8c5ae86b70e06141c2aa40d98b4616fc2e585c916ba2d8c5ab836f039d01763c5880b02b6229c3ca8b51155a168c0f0854f16b6145c56985bf0b9617245ae8b6316ae1c4c1b786b70e0612542aa85010bb501461af8363008e27fc1b28aad06860e8c1cb85df0a3e150c29b854502ea2d845ad8a5b062601740608051150e05f4046878716aa02f639f805f89420fd202ec1b90f1e13140bc834b0282076c569405186be0d8c1d083a30a8a296c01891b11619011e1b2836306be2ab40f0835916a20d0c1d1805f14b6011c28f85430a6e05d45b08b5b0e2e0c4c028802f0242047c04181bd0f1e14243ca84c506962b4c06f80e1168a2d5c4de85ad16be176c247831080a30c4c2c4404786be0d8c02f8a5b00b60d94556835906860e8c1a480470dba0484060802f00ba2c3418780bd00a2286a05ecaad0b1206e4293878b16b6056c2a7405186c60d7c1d1804702420174586802f00b6017c52d8051017a0ff427e40bd86be0d64590805b06920d941b18aad03c22d441d0834307460e5c377867d09da2d84238850d16aa14cc38b830f0b4647d45af8499050e180c17d8229184e0ba45a74051861e016c1a485a306c60d7c1d184f5035e0f1c33886ef0cfa2d548fa8b6116be1c5c3018533093226d467a404780b60d7c1b1805f14b60d94556834301060a14017804700a20174586830f01b22d6405a8079025648f405e428580b60d7c1b1805f06ca0d641d083430746047c142802b00ee03041a48aad002646b4052817b16aa14542a784f50f32471c1ca428580b60d2403b80c10106168c1af836314b60d94556835916a20d0c005800f017a0a145ac8a1b0a5a06f43c5878f02b620b42a78b5b02f60ef423284e309c219c425d86f116ba1b042df8b6315a60dbc0e6454f8b462d442e28ad30a2f0db40e64285941e0f1c0bdc48917ad017e1d0854502f5016e1b2836306be2ab41ac83a106860e8c2f3859d0dd616642c98b55072a1e3c3c891c7098a1cfc02d817b155a2d6452d805f0242047c03b80bd001606c202fc02f00ba160c586405b955a2d5402d8b5d16b2078405d89ff011a126c02f8a5b1bf63104296873b0a9e15446f98c051be1017e0c6802f00be04241428b0c80b7286c0c68bc5005e016c58689ff011a126c1428108872b06ec0dc808d143627fc0bdc05b031905d629e85451435038e1b1835f01f6026c5ab835916a20db41b28aad0e2e07841a183a30af6175c2c3858116b22d742dd878506922d6c2a0853d14b62d4c0a2831303961e6c0ad84c50c8e05ec0178033006e27fc586811f01c62d1413f91df16bd03ee1b1835906be2d441b68365155a0e5c2f085ef01f6162c2c08b5516ba0eac25784ad09462d4c4ff8b5f16ae180406481cd0f3a21bc218864b115503ee246836306b20d7c1b28aad0e2e07841d086d1029203ec0ad87370a5e14942998b5316b6296c25582cb0d462d5207dc48d0bd22d441b6871703c2073407d91c70e7614bc2928b5316b60e942598b57019227fa07dcb5106da07340e5848d0292134c38b893f068606ec0dc806f018e07c452d887b156a14cc0ba89b501f622444ff84b509662d7c5a986010cf61a920a4c71703c2) (q (ReplayFast.packedGroup 6 0x176025804706be0d8c1b28aad06b22d441d0834300ba017c2ea809b16a612ac25284b116aa2d5c5af808d0b6616b42d3828916c62d6c5ae86c119da33945b08b4f06120da40db409b86860e841b2835f06c60d64023804b00ba017c556805116b2161c24681b90f1e1e44416881701762d7c05e8b570946026c5aa808d077e0e3c27084430c3e15340398760817b011c2f0835f06c6016e1cb805a81770d0c1b2836306be2ab40258b590b0e0d64023805d03721e4440b878f105a0e8402f8051094e12b45ab8b550b66169c04683bf16c62d741c784e30d821874338924a80b716cc2d3805b16c5026e25184a716aa2d7c0468c4f05b5017e556805116b2161c2f7805f031a296c04d871918322d7c01984b116a5026e24681e1023d017e5568b590b0e12340f0805f16be1c6408f405f81ee2d6455684b1095a2d4c6268b5501760efc0468dee80bb03dc1a183a1155a01445ac85870bde12340f08a1b0312063402f8b5f0962129c2568b53189a2d5c5aa80bb077e02140468c5100ba176a02fca1b074217bc0c6802f031205041a1805116b2161c24681e10e32017c0468b550956128c5a98b57010a1cdc3a8815b105e1f9c0638ad302be2d6c1f984d90a1502162d685b516b6057c569405f85122d642c3848d02121d8c8e381ba80a32d642f7852b0d5e2d82025c0470bde0d8c1af83a100962d7c2588b53010a0d941b1835f155a011c0258b5f095a2d542c584b513fe02342588b530bde12341d0834300a2017402f8805077a0fca02fc34306be0d8c1b28aad008e12340258b5f096a27fc2568b55011a162c2f784b116a601742538b570bd2078457584f50cfa2d8438b85db18b2169c5ad84c316b901763ca81ba80970d8c1af804b16ba011c02f84a316ae169c2558b53095e27fc1b28aad0b021c642f785e1091a17a40f0839700ba2d842978601108e1cdc439880b0862192c5b1870d0d621b9404d40858a5e021202fc36306be0d94556804b16ba1604023848d06860e5c5aa805f0b4a169c2d58b5b16ae2b4c25484a513fe2d4c04682890376315c3c880c10e7e1b7c084803314b5017e1b1835f16aa0d94556804b16ba160438c8047091a07841a1805d16c203ec569805f13fe023405e81bb23d22d6a02fc39706be0d8c1b28aad008e178438c804b16ba017c5b181e1096612a45a98b570a5e271c358870c817b1c640f0808d0376315c8e380c10e76312c2998a5a8153002c1e9405f86c60d7c0258b5d008e17bc1d0805f0109026e2aa84b909ed017e2d4836306b20d7c5a886b706de0d9455685810e32011c24681e1074203ec569805f115e211c4da852514b603645ad405f8e061c14346868f0c9619345ad8b4f16ae2d140748d528097011c2f785e906ca0d8c1af8aad06b22d4402e8b6100961ac437486e50d822d8c1b7805f16aa162c04d8b5b098613da02fc48d095e12ac25189ff16a62d5c14486010b66055a025c36306be01745b08047009612ac5a98601095e27fc14484a316ae17842468365155a07841ac8b5107420d0c1cb870d16c60dbc2d9864b01f64714569830906262d3c52d815d02aa02a2025c36306be01745b080470bde17842f48365155a0e841cb8b550b16017c05e84c30af202043868b6301c61744297853301f62d4c52d8ad3009605540af8a170025038e204836506c60d7c5568b550b161c64023848d03c211fc5ab85b30c9611ea05ec6ef06c60d7c5b080470bc20e5c5ad809b0e1a2d8a04dc5250e32011c24685e906ca0d8c1af8aad03c20d645a8836f0d1a16bc08391c90c02192c5a984a516ad017e1b1865b008e17a432086f080bb011c2f783a10d59011e1af836306ca2ab41d080470b0e2d6402e8b610a7e1ab202ec36306b20d7c02e8b6306ca2ab4023858116ba161c5ac87850b162d542ec85cf0af60d0c1d1839701c62b4c2df83490a7a150452d83f516a62d6c3468b5106de18046aa828904fe27fc5a280df04e10176023839706c60d7c1b28aad0b022d742de879e80b71c343608b5c808f0d8c1af804716c6016c585404786c60d7c02e8b5f00b6011c5a9809b0692017c29f8b610c0203f202fc05b01360d2428f836306be011c5a9805d16be127402f8365155a0d641a1816716c2180405e861d0dd205242d78b5b0a76296c50d8f450dfe1c04330888f0cbd052630e81e107460e5c42381490faa21cc4ff865f0fde192c5a289c304e1059e28f81e10a72151c5ad8a1b0b5e047e2ed87950371026e02f836306be011c5a98365155a0d645a88343074616742cc859316aa2d645ae8529013502f61b1835f008e2d4c297805b00be0d94556835916a20d0c1d180bd069216742c98b5501362d7205ec36306be03f45ac835916a20dbc0238b530a5e01745af849d00be0d9455681e106860e8c2f3810716b614ec52d8a1b023e16cc2db8b5715a602f45a7868f0cc222248e381b8823f0c4c0f08743156a065c2628289010605f44ff802f0241041e2d7868d108e22bc44887030d3e1ac433886f081fb0d8c1af804716a601745af849d00b61664223834916b615042d7868d184e296a06cc15f059502f66a980e113fe00cc39e409b892e078435b89c70b5228845ab85db01821e54122851703762b4c04680e113fd017e1af83630e322d7c02ec3a30cd9016e1b1835f008e2d4c1b28aad06b2) (ReplayFast.packedGroup 6 0x71e0e3807f09e2120466c4357967e2f5438e4203a03636e20f1c07f0bf1066e0968519005a0184911415d89a2133c0a6c515027313a41a44107820e287206ac4db05923212053c25508be4aa2049c4a5096603b2020c54b05e500ee01d80431a0a010401383fd00a60fa46508cd308e62ae46918d1709d2139417a86b501aa31a2020ccd3008232846118139014e0b94049413980863414093803b0999029e0208ca10076010c6828127005a05b46118d09044248d468e81e303ca134c6648c87248a33c401c81392509010661181e303be01043bc814b19a60bd46914041990e00ec0218d050e8e1db40209287014e134c9118cf08077078c0f2803b184605740a687790e8e00e20a6c0431a0a146465084ff03c6077c0a6415d80760574611403b807633dc00c80270336010c682812b249a33f41dc82028337010c682812b007633dc28c8ca11a4613fc0f181df000605343be835718460ff40cd83691a120d4465f8cd3247634721abc1e30086341428c8ca109fe077c0a687790e8e00ec67b804106ca31a4037807306ad0d960218d05025600ac1b28c4700e2063c67e436580863414095803b111633da1abcc47236e33f21a8c4ed079e02841ea403b876e010c68285191942348c27f81e303be00ec611814d0efa1ed4095836919a632fc17a820f04363422101c0431a0a14641018ca08077010c6828519194213fc0f181e503be05343bc874700760fb4684419b808634142b98cfd00e201cc0cd420389fe080a124c07b002a4652101c1e303be0d920fbca130bd60d5c0e041e1842648a20cfc7fd029d064603d8a0082c300a48d641398e921dba021c35119ee078c0ef8043194204e41fe8c2300821d2c3be814d0a0e348a09cc1391846010c650835119ee077c6698d230a0e2d9417a81610efa1f8c3da9241197d058626981e303be058209cc139190d0586655814c82730d4467b80431942078c0f081df19a62ae426981390ede1dec5b28d228087048c02140a7a5964a1c16182488083078c0f283eb02ba0102049cd0903c60794669822123ee2c6a021c0a706a233dc049804304060064016801310960ff40e8888b17a6057e25783068127057c643802d03a231a4049816082bf321c053802d06a233dc0f181e503be26fc4458c47197629340c88cfd00e2057a0c8c1df03c6029c016835119ee0eec9268081012631a468b8487139a07a49558a4904c634441d68d090c9619520b0c01300da057e61183bb03c607943318749007205760ae8d08814f029c678802d06a233dc0af8191234a067c6918161190e308c96f831f064648a465f805b19a5067e643802d02de0b940218319184601840c683fb0fc6334c9588cbe8323057c016835119ee002403e80790322010c51d831900c22f340c64191990e00b41a88cf702de13fc289851b0322134c68483d507ae0fe40cf859f069106460f181e11a9204e20afcc87005a0d4467b815f03a207546348d090126222c0098191033e0fa48e18834833f07840f283f907fa2f1408d8c2313ae05761108cd281270d4467b801f003a32fc623806f0125029e016835119ee222c62380a702ba0744634806f190e067c009801f012632fa0cfc19f056d029e016835119ee029c65f801f008a004c68e806d0776078c0f08c8709b6279409c40a7805a0d4467b888b188e07840ef81f700da01bc038801318d233f400c8a5d03d2029c65d8d171a22342432e8aa483ef321c016835119ee222c623809386a233dc1dd81e303c2079433186090c461d243ab876d01264b2c94381f709a600e455c8c2286a3321c26c83510ee61fdc1dd83c50bfe01b421683510eda207c3bb84d9119e4664207854b085233f21b4c017004e004c03685fe86cb198c3bd814c86a31364943434b8e8e1de206ac1e503be099c8c391cb01a90d0e3c08886865f36c4189c6151b6d0c462578640861f04b40224309873608e217dc0730c32357a068c06f01f2034433142a580fe0a9216dc617039104160828c010a2d0b2e2a285410bde179c1ea8468855701ec22642878e6e20bc28542858b76128c1a4427f8b821f6a138c37b0416082418b856684d725d425e42458a3612141f44229858e4c845c241cf85e2002c89a81cd0f9a134c3a4934907a9073689a92bf2629072e4f6854124a222b20dec2bd22c106ee30983e7076618920dcc01f10b2081c15c8213262a359426989c0836f002c008839c832f06cc0d5835712b9063e040857311ed062613583990471061623c8619086a486a0bec2ab165105d614c811882cf0bbc58d415b82e200ea0abc3ed023d05560d5837f03610526614860e823f0bbc48741098cf2041e3f4837481fb14647d040fb8ae2133a071c6d91242409206cc025018f048c92640bd87320e5c0c481c10ffa063205dc33b0d9e0e1c15b409b8b1a0d440dd408584ce1bf44a3897307161c2a02fc5bb091501762748ae680b7086402cc2ef17c101160228b3e80a301c4427404b85363f8a023c36306be0d941d08aad03c2011c24685ef00962d642c3805100ba27fc25a84b3095212bc5af8b5316ae2d5438c83bf00b6286c0c4818d010a00bc02c8751161a1f9c30283f680b70d8c1af804700ba27fc0258b59096a2d7c38c834307420d9455680510b0e12340f0811f06c60d7c023805d13fe12a45ab85e100b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39047f48f3121d640ac879821b00b224b449590ad06e624dc3008933197622e43e3808f17f603ba045c7df011602344a047df9216023c48147c787720eec7208dcb01f23aca3c2c1ed08a20ab43c28c97084600241ec89988f3f01741a4414f933e04cc0988967029e244a0a4c69d02911a5e22d840323550d0e50a89fa82a305441a186968f330d7c1eb887100160b7c1719025062a16ac15b43f78f3214d429b83cf08a20f5400c800b0012329429d85390bbe17bc1dc83bb0a22144c7988dcb21e63e5c0b988f90f8e1f541fb879f21e11f560e181968f8f14e429d83bb0f3214dc29a83d5079e11441dc85111e62144c7cb80191b9605cc47c90f311b21f1c878824f21ea2f9448087cd8dfa43ba3e3c3b907761e7e34e90ea8f3b0eec82e479b87760edc82e4799876e0eec288905c8ec71454879452b8c2a2782157c12503a201f42f581a9055e0d7465644818a5612043b1822320411e5e2cb84f48f2b0b8c1594793a1061b4c83f4791836a02523c7c813227119962b286648f1b115422583488f1713640f7478785ea48323bcc2f50ef22a523bdc2f517461de65b586988edf137c09d47659d2a033473547638432120233ac2210c190d868278dad188a40120e3c07f08a2145c64b83d723e6071c27b409b86c219d404d475187aa13cc1e9474b802e081a3a1c3bb0772433a3a0c3b706ea17f48b7873903f6083c15c82e524891cfe34487b68e7b0ad415b87cf062a0e5c17145598aca156450192228e77141c135468987721a222adc61b1c4d0cd6096855b06be0cd2214c00b00120cfc43292f50aee10a40d84737805648220d3d02502562c840d381b08e63020409585f88e57186c30c912c8b5b005405941898056009c0c440ab81561d02143c5ad0a460a1a38dc07d01e91c3618b831d24891c1e257811a8e0b0fb484a47039b3639f432e8e13023603e446688928e031a7448486948dff10bc7e046efa5ce221443f877f12aa05421e8c45307a11bae3d5877526291b960a18a6f0446086c4fc46df8c361cd2364c3b90d910d061a088968dab088c284446388c60f42364d1d710ed1ade10d86b7254d1b064fa92a68caf19e432b46b989b61cb235bd1d70f551ab61dc81f110ed1a96177821b23262992351c2ef25451a7e1dc86150bf91a3e2ff877326291a2603981f08d0308845f9467d93d61e5c502803114cd19e65f38e908ccb15641a4466189a6093c2214635858a18d232fc6850d1214fc5ea45b78a7a20f2140c62b050105ee2db83c7005605ea32dc2b504e20aca32ac071086a22c231ac22303f5189609388f68c3f0ee4421460f87764baa2edc317060508a626d8228873f01cc1cf45d98c36281a048c1230121097e243825e82ef17840bb45d7876e21322eac6170d71101600c840486130e64184418f8256063a2e8c3392695173e2768ae6848b00b412245bd824625ba0f4c07f03d1014e013805283bb007c0ee4457801a115a2dbc53d142116ae2c99256871b172c1c645a980863412209c3b90825169e091816a8b3f3294232825523b6012c320426b877609aa2c6d2d10026018c03d8bd28aaf003c005801101ea03b42c68557176912ce259811a8b1b003c00880931771162e2578bb48b1310bc8034037a2761dec0a88037041d12761218aa687e3127430286650daa0fc22c3c389070605a2194c2df0651160e4fe8c5e8b0316843214311896a0c422b7c2ef05e23da2194c2350651159e1c4826c8a1b0bb43d444318a1a10c44ed8e0c8aaf12bc1e94555a516191a2a8c0732095151e1dd88f117d914c61d784d0849f14c412791a90dc21a0c19085468a9f170c99d435ba2aa170c917428589460a141bc915485b305f4594837b05f9093e370863d23521a0c19086af264a093c1ad92ab05b10d6e37091a902fa4872127c6e1264a46a434183210d5e18f412786cd083e0b64594921c85b346a4298835b0dc21a0c19085430a9a095416c424f849e1b8434191a906421abc2ef933a849f1b8434191a906421abc992863d22aa1b8436491a90a620d6c34183210aee0cfc19b8543049e15362f385ef08d10a5e14b866c8a8f0a5c33685ef0d5d15162c885b9069112663c989cb137e033c4e2445f88be126477345438fc60b62298c6e10e360cfc95491a90dc21a0c31f853106a60c8416c854322ce1644256866d0536476c2bb84688a874aa42c886e10c7e12b4299c56f069114c619086af0bbe48ba295c4811b8a086c6d1452982ba149e2b48348880b10143f1854100c514962ba8bbb10ca0cfc340451f8ae2108a28bc45118a62662286c2a108620b1c1628de88a170ee421b87248a1319741f58d2112661cca06ac0d5251e22843e340dd80f6006c8ed819501ba339a282cbf703f5140603884350e45138e176920c898b0a341c1826c8977007c9a044a18dc21b8c236449f8022002449a44998432088c78241938012064a246c2211b2912066cb8fe104423ec222fcd8713ce35fa193c547064e1aba226c219043636d2221c9d513a241fa218ce15257238f2214c35d263d103e094804487ef16442bc92d718710fd6038872a877f0b2450e821b250221f21cec07113c10e56241802b07f20fa21c9c44906910e3e9978b2d0d510dfe10d92a086e714fc33f8bd505650dbe1dd837486d3099c3c6436589da133a156c47f0559) (ReplayFast.packedGroup 6 0x436427f811682bf45bc4fb411787720edc80e90d50dfa1dea019c52f0a2214641a1814d0dae00cc0af884a806714bc2888343029a0fe428c86d706aa0d4427684e90de2045c1dc81750696173c28f8581006611f40b991810b1a23e434e91110da6440a019c8fd006625fa2cec00707a516061dc83511bae0d546e786d31baa46042c08dcc8a3f0ee446988b308fa05cc6eb86d31b9d11f67cd86d31f450d2e1dc8eb91ba639142cc80f911650d0e29785150a32144408b821306a20d541dc84ff157205d430283eb07f20d242c9932f08fa17cc2ce90250dae0d0c6e98e451e72166432288b28687147c2e783b906960d0c6e6434b877219147018e47069638e21a1cdd51b22370417883428c8b0ee407c8ebb1cda3a941a5c2f10695147e28f88c68b9f0ee479a8f3d1be2361472f84638da6118a23ec6050a5e145428883f90692164c9978117157205d428c8593077204c47998f3b1be2361472f8f390d3a11f22c9d3310b3a164c2e746059572170e3f182348b333e7c6e981731e71163687f90f70da643ea2bdc3b911fa26dc469897f135e00cc3008dcc88c703e446941178a5e16642bd80670a22146428a83fd08c60d2408b86d7109515ee29783b9076e370c28885150af616322dac45d178d1666297802f0a2214541ef80670b1b118c1a4845d178e08d2231c01d09d2118a2bdc5150a220fe42bd83488b031a744db457b89d227ba1a5ccb7069635922a7c8850efe32da297c3df07720eec87582130a5e0eec1dc90f321d60edc3a1835521da0d4487a823521de3d9c59e85428a5f0edc3a183bb077243cc1aa90ed06a243d427f8019060e40ac297851b0fb612b48778f670a87197437e89b28a5f0eec1dc90f31f2e1f343bd437390be19d21a8c3bb07720dcc1a8906a8a5b14b44d6897d0c0a24da296c52d12561804499452d8c0e180c4bc435186e60ee41db905b06a213a45dd451f91a219cc46944a1a3821b2a1e8d0f71fd6090c721435186aa0d4428a857508e10dce1a8835506e60f4428a857108e32c9c2a78b1687a30dcc1a883550f360ab41e883490b72170c59343d186e61e6c99584a1055a0d541a885370a6a14ec8fe84e108e200741e844718cd20eec08d8471096a25e447a88cd0066378434e8dde88e30eec88a8ebf1c96376407c847089c3009c00c858c896b126425a865d0d3a447225ad1230d3a444a250c3730f360ab425083490b824aaa250c3bb06aa1e6c1568351230219a44d6849909fe14dc29a853b0a261f8c4be88f9094217dc55c811b11a200cc6ed865d1bb112861dd912322263e947fc923b2079126688f91250cba445a23ec0f911a111c646386770ce622fc59288d288c30cac55743738abe0dcc1f9c6c70a9e1b321b9c55f07760edc2ce859913b2108c65383d913364172023c0470df10d461a8846106e6170c1aa83b9076e0f8c1ef91b30e1e153c1c6839707320e6c1c580bf19da19ac23890d321a20fcc86a447189da150c34343f387720edc32e8979123e254c4d6898d0a5e16d43038491019e24cc23e8239103600bc40083f286e7118414a435186e60d44238857100f60f8c215448f82e62392238c3b9076e416c1a8837309da00744f78b1907aa117429b851506910d461b9835109da2eea1a8c06706e60d441f1851e86a30dcc2b883510d8e1b8c1aa847109461d121a8c49f0b9e1d9c1a84373876e0dcc2f785370a7214d4230874317861a0c25083ce88c30f8c955437386e61704955829488ab36cc7898e951eea05cc24c437386e60a54220c79b0727113c1c943f7843601621b9c3b9077641ac1b984230d8e11fc371834886e70edc1dd855f06920ab482e435587ee00dc0a8c08102a20204388842682a311542258545122d037e37e8900806f00dc033c3b9076e416a01bc3f707720eec27f878501be10b4230846508b615141a485c50ec6145428d8f9706aa43c41ef83bb07723904001902b05ea019c006800f004e00ac6e5811b0f8e230401b81ab0eaa1e42033c3bb077240ac17a90eb0d3a48ec73281511fd2084c1108171003e019c6e5435587720eec1fb80df08b611841a485150f0a146c7cb87630b86151427f915521ea0f7c81582f521de43ac37e898112e61dec5ea86071371037e3c283f70c3a0c1c1f180df079e0fe41aa85190a2a0d240a486ed266105262bd927f079e0ee41db83bb265e04c479c8f3b1e661a744c88985133a23e4247852d088220542704131879e4cbc93f83d7003a0fac43883b9029204c425a83b9044643ec7cc82c902e623bc47c88e10ce61e6447e4131877236646ea8dd31b9a0b2434e899d11f2259409882df12221654812414987720dcc6cc8dd51ba605246e6437387720dcc25acff11fd63d4c7f983f18d3a05cc47c437387720dcc1f88f9f1f3205260a48bfc87e30ee40b98d6511d623743a486450f4a22cc0fc8bfd011e39121b9c3b901fa443492d8d6481bf0fdc06f83d307f205341aac785052b0ee41dd906a81bf0f8c183878507ee0024003800b003a0f2c00f8235011a146428a84e9098613b41a480ad01be098c2618155036203bc188829506a9037e354861d076e055406f80ef125225244ab84b50a5e0fc44a940df82aa06ac06f84b70cce0dca2b3cdf11c22390c70d8e47077e3912056c0ad0b010dce077856701d9023611a83b90776)) (q (ReplayFast.packedGroup 6 0xd2e2d18669077641e408d826f088211ec22c85bf0b960d2a23dc3bb1d2911661dd882b131a247c06488cc88830eec83e434b9356267c4d38997136623542be8521092a1c642e181e508f5077e1a1806b0842077c2df80810855077e1a1806b04660f241fe84530a8a0d0c03584210df617342b5823307fa177c2248451077619a4227845320f2046c38181df0696331437b835f10b1077e1dd81df08b10d2e1dd853911a61bb472741df8882077c4c4834b118d077e22085850a42077a1a5c1e50192246c48f85850a420d2a220c8c91316032448e41df83be263446281e50881077e24788cd116e077c1a5448f83ca0324220891e88b33b0c76486fd1d8d11061dd84990696262c349868d12d22f544c8434b8e26124c1a5423384660fa2210c393088a0fa40038bcc883f0d7c37b434b8b66192c23d421191ea240432688de829f1bf40a7406b883e0d0c242834b00d61114108839280d7107c210834b0c4a0d0c0358485076e11047c786b10e121b641db90e1214a438c37e82f1060225ca220c34b090a107c25183430882116420f84210696189403583b708e60d0c32c848f1f26363c7af82670d0217143d98e01104a452c8f68f90891f1b641db848f214e371c26483b709a6139c8738f2b20460b1c17681cc891f1b6424284c90a7e150435883b70e120c0433a90271b923cb485482ed091d19d637e86e3134e1a444b9414f829e240232cc3b7090e3a4222cc459090e18061db867888b30d0c1a58459083e10843128487090a180222cc027090e1214210841f08b21e3420088f70992002c2a092bc8c031b648bd860108020c04264853f04de19d2300c4a308830d242cb84c886971214220806b0d62121c24283bb076e0d2c86d8eab203e099c86e86fd04de1c244ad45c5800603e411080d28697179c03586b1090e121421084a308e6114c228844522f6171408d87550fc6459c27786f10695118e46688c10c0223421a5c4630d620eec38486c70cb2392c6ec911701f20d2a32cc52d04261962231c3bb223637748918e4f08c63b0a32cc6b107761b1c32c9041207e35ac81d46c787763b147608d6b1d8d19661dd85fb04ce2fcc3d988250cb247b436345c5897e47f42a083dd2576212a035c487090a108420f84a3068601ac2298451088a0e4c10885c50e221f8c25f875588e6000c1dd917b0e063afc7259113207237647fb82670e8703e410c80d28e0708d408d87550776046c11a87031bb63b0481d87431c991d561dd8ddd207a393c761874381f2088445c470380060eec381865d24f224ca388c5c500d610841e686f987ca004a371c9b9134a1a4c4b846d79372255c32689ac88ab0eec3878399073608e422a45c58686107c0358485088a0e4c108844f08a247f48bd853f09de1714593870f072e0e0468d45c5877644848939119225630dc894421189ca47f4265406b890e0edc210841f08e60d0c3cd86d90c4a17145cf8eb121563e54814800305da01ac108812b25d919d61db894912a2255c4a389530c021a4487145c5890e19e229cc675135d0d0e1dd83b70a720d0c82e45578dfa1de229cc44904fd0c9e110902a84ff0f7c29c853504fe114c0a6829484ff14e41e6859706aa11b429a83490b8a05d41dd814d0a3619a413f83dd064e1156296907884ff0d543348535029a09fc22a811b0a8b155c5e44455877605d452e826f20f214b419384548a7314e48fe87e302ea0d545e08c39099e0ee41dd8fe921da43ac8158e410436090c12d89268a7318ac22787e30a7215144cd89168a7314ec29c817506a20d541dd83dd1ece19a429691191bb23fdc889911720721bf410c893a8d970ee47fa8f531b323fc4776817311fa1b4c7f646778592241c4f9895e8a5f14d409c41758a5e05d233ac9bb0c96264a2e1c64b0b8518ae28885150726181428a8511072611fc1ec814d079d18161568665084505d61dd835121060eec0ba8f7520fa084c27f90810dfa1dec805426187f211245e3417582ea00cc03f86050a26146c2438393084d05d630280330bee0d541a880330c0a144c28d839307763d9c33a86e31c9e00cc1aa83510c0a144c28d83930cee3d9c33a86e30d961b5c18383bb223605d437688c30c56189c45d88d3052648441b1887104c11b8e36583bb0cee1b1c37e86e28daf0eec18381750dae233437e86ed9d8603e46ee46cb877619dc76384990bee394418386cb1bc11b8e1dd91190cba17dc18386d78776394c7648de30d9705d407c88cc8d8f447c37e91208ceb0eec33b8987136619d476083071bb617dc0ba8e4d01f2235233bc29b0cd519d63158627128626ec14983630de629ac37b40b3803602ca302c52f0f35170e327895a8a5f00cc1a1c3e30e8900ce033852f0a2214bc01984e907be0d0a06fc3b901bd0d0e8fe81bf079d00ce019852f068614541a483f90b850d0e3028033068614bc109835106aa0ee427f84ed0de205341fc823519d62f1c59e84af0af61634322867301bf16641dc910d06a2443c7b380df220d19ce33986d32222399481b4673a2063994817464588fa3e7a302c5190a5d00ce01985f3803214dc29a83d4806700cc1a184030a5e053455c44038032008c201811300c50d0e29785190dad00ce01983b7077214bc86b85191f1a084c1a1447b877211ea1a5c6fd11a90d0e1dc83b706a2) (ReplayFast.packedGroup 6 0xcc035804b178e0c1c11a406b80ce022c03583cb006634841aa81ed15d20a52035c08b00660234186848700ce00dc01983bb00d609fa046c0670116006400e8cbb003e002c003800904c600cc14e80ef07d20d541e7808d0cd613a428a851909860e8c0e08154853b022c00583b90776129c14e805f09160e3c2e084d120550e3e01b83b904ce3a4a14ec06700660a541e780c909d21ad2097cc1f087219aa045c06700660f4c0338033077212c41eb84d30a7a0ff46908fe3052e0d541d183a9053a07741c7829509da13a41718cbd077e49940e08567011622e445a88b3117e04bc22f43bf802214c437a8642871f019c01b803307760214190c1e904ff402c1338e9480cf18040338033230908ce0938728806f00dc1db9062833314f429b9222822f17742ef84f680d317bc0cc4037888201a41fe83f907d600cc06480850772032c57b811710e213a41a4818921f2441c8848dd1206200dc7ce4117806601a406480850772045c83641db95ee4cba08bc03307d60fe41fe80cb15ee032404283b9022e134c7f7910722123cdc1df90308313049c01680610b7e09f208bc03301962ba207ec4692211032e01980c9010a0ee42fd81750a2a1464297834910e2164c09891811e663cec79c845f0d3a2f72034c0330192021403483b9178e0c1c1e784ed0d5208d429690f8819313941fd83ce810b0ab43028665090a1e7a034c033088201a4035c62b055a2ba43348233036e1342034c3b920e10126034816e806f0bd448740338892045c01984ab04fe0f1a019c033022e00dc03583b900920d541a881750a22125422e84ad095e05640648eb91c8a460404240c98bd213b420f4049806604ac08b806b246a0122042d0fb1ba603e42314049877241ca019c11700920f1c019404982ea1162019c12b022e03f424984e50a52045c0358493079a04ac07e8b9f00660a8433880370772128c22d845d095a12bc1f4828d0de20e3c01685cf0c6e147c2bd830107e211f42c6852d04260624339804911da032c46f4049877205cc0a38da51baa37440428dd6806719c40958117006e01ac1dc832100662e7c07e83c70926139424c85e10946116c25684af07d20a343788ceb005a01242bd83f108fa12d438682390736076c23380c8896b42dc36990b0878f04ac07e84ab078d0c86338812b022e12d422c80fd09920c841e3c3c707f6149c26543218256116407e81170ce212d4264845500d60ee485a9019216242bc34e83210a5a24dc31c821b18863f42190c12b08b203f408b8671096a132422a83b900d63c848588465071e32bc355801f079a0e841908fd1038219da264c11700d60ee42f7845b095612b4354852d21ed1166338806b07720d541a8849508b212ac25691810a5a163225ac67100d60ee425a852106a2125425584ad23021322290c12b022e01ac1dc8b9f01fa124c85b83cd078e1154256838f099314b487f44b58c3a19c4095811700d61ac4369845901fa1bc424983cd078e126425184ad095e0fa4146838f0af600b431b4499822e124c272812b01fa14a2249c12b09991166338811700d6124c24a85e9095612bc55c86f112fe234c22c8580892b09fc08b44938a32144408b806b0b2e0f1c0a686f1095a12bc0ac91810c6e15ea247c3b91f42077c37144678772120423380cf8d3a033a233c467134912066e681731e65077e7d08f990d3a3e7a067cdd502e63cea064c03711da236406480cf1166077c46f43f1806e01ac1dc8e5f1af23ad475d8e6d07e23ae2235c147028a2462234d0f91ba242cc883811f2061019602f827c806f0edc1dc8065006e1124234859709ca1ad2234c0370892128c13f91ff09120fec1d584c888cf05144914037806e1126035829487930ebc2644037806e045c1a583c90e6d107e20f86af07420c848bb441f8d0e107c341414f805217c207ec5910b2e132a01bc519006e0d441aa811700d60ee40a780fd1f463e6c28a827f1f3212b438485431f3900de1a88355022e00dc03583b9216242dc28a90b504fe42bc25690b30e12150a0a7c17506a20d5408b806b077200ac28a851104fe17a422e84ab095a12bc0ac8709030e053c27686a90de206fe2968468829f0d4427f83b907aa002407680ef0386098c4b59035206e3c040a7903082f705cc46e411787720edc032c06b20b500de035812d006e488c1a587bf158a05ea01bc3b9076e01ac01b90d7005604b40df84ff06aa0d440ba851908ce11ac86c8f8d0956019459b8481022d00de01b807d08920e5401587370a3203bc07680a1071211ee0d187ce8893112439b44698b1a15ea22cc035127100de09681bf00d612bc22c846900ee11b401b9223078e0d2a234c4af025a06fc22c844900561f0222cc4af00d611a4052916088ab1b6491185691405112609681bf00d631b41e680372445108600c8c06869700ac1f443438ca2193c4d940c991b2032447641df895e3aa2035c1df00d61d12146c02707d1077e1db81df0f390626146818883bf01ac1a1845308a211240ef83c707d20034215834b0ada0e4a1a5c3e9001a10ac11980270056046c33485df09de14fc22a83bb04de41e4231844108f61b5c25a898d0196254a119c4e50cc9077e03583430842077c2b284c883bf0d0c0358453084208cc1fe83c908b2112422881df0695116615285bf0a89))) (q (q (ReplayFast.packedGroup 6 0x150429e8062819745f410740c9a42e018a05fc2ef05da3e82046c0030f05022e8e681b2810b000c5fa405f885e0af406290ba80bb45542e3922e8097000c39a4047a2c239aa01bc37d04d900c67e0827d1e99000e1dc83b70062000c82d40359132061a019c1190dba484c1464003806600c401a804b060e03241dc8003008e00dc1aa851500ba05341a48871079e164c0a481311e6e361477686d51e6501761fc8033178e17a401b835106aa13fc01a80c90062012c1838003030e0ee41e784ed01be1bc4354817b0b021b2c04282230ce624e201bc047006600dc1fc859d07d100de0198035009600c418380030192061c57b86a9008e017401b826f06962ba427483cb0692022c02f838b07060234247405f806e00d413683a307520c0c171924500bd023601a8397073207641c182e3248a0232045cc4324521f0c145826d07320e0c1be80bf05b900de0188037077224a44ab895311be077c301848080bf00c40bd852d07d60ee418080fd011602341c6805f134223d40a3896c80bf017c32589910c0624ba02fc1db12750176019803515ee00dc334866d07360e8c1d4829103ba0c0c171895111be251c92281470115011e01a8033008e13a45748047006600d427483d9079d011e0198035019200c402583070006061c1dc804700ba0d541a8851507b21bc41a484a9094e1aa40df405d806600d402380c90d6a00c400186a900ba0d241bc805f0b921b64019803501921aa4018804b060e000c0c380370602123c046801f24521f0c5c982dd073209cc4a888df028a2452046c14300620ee416f817b08be1b945378ff1058e3f4202ec033006a0324018804b060e061c1fc84a7178e14b40bd4003806600c401a804b060e032401b83b9000614640468af70d52023c23985c900ba0d2435a834d094e2f1c29687a11b9a3ad48168e430e863faa02ec03500660324018804b060e0234047851915ee00dc2f484e9236a0174438922301d2326416f8929129e2514482813508bd023e01681270a320fa413e83f90b7e04e4266408d8a32049c0168048809700cc183804b0469022e01883b913e2077c4b2408580620ee40ef8645136d012e0198871006a03245e383f909d204ac2944035852a00c6019918501160ab413080310bee046a018c08b0bee00cc01883bb006a05d413780370116098411a8bc70096254c4388951011e251c4a688bd055a021421185b712b6170c34986ed1cad00d613083bb010a00dc065826f117a24a4108811e8063022c130803100660232018c26f0196022c1308033055a0eec0428037117a24a42fb80cf006200d43aa88df129207b42a0825884c3022c0198306842317dc045408f8066022c183808e83b7180c4dc408f811600cc0ed8bc70bee12cc04780ca83b709bc0458085006e0eec2fb82ad046a046c49488bd023f0a7406780f91c3a088472540cf9b4e376410d8d9a8197022c0ac83bb010a00dc019887118860984914826f052e19fc6648929117a254c4ab88df0c0600c46ec408f8116032c1db80370066131418b8307129622f424d8239046a09dc14981f510e2216449e86db011e20644ac40cb80664bd2045c3bb076e4174042c033180901ae1ac920e80cf129c2588438808f13b457b83a5079d00de03380370776011c0358321052a01ae023806b006618f403380cb07f200cc064804706aa047c1eb84e906920214131803707720b2404585310022003c314838f0066019c0238355060e01ac06480cb07f2047c1eb84e90692062413181db0db20c040c38af7010a00dc1dc8211019e1204247408b8066019c0238355060e032406583f9023e0f5c27483490312022c0ed82c90db20c040c38af7010a1bd41cb87c30e16033c0bd42c98066019c0238355060e032403580cb07f2047c1eb84e9069206240c381db15ee0214131803707720ebc4c1883d0b7e47c42d5840b06861b5c1088397074228644c5846b03bd047e1e58ae8819700cc033804706aa0214064803707720f4c1e7800709d20fa435a81ce808f019c035808b00660ee4186811f01920c1c0658bc707a60f3c00e84e909da1aa4296902d21ee43ec7998dcd1fd60f4410c82c9008e24cc49686271271032e18683b920da00cc033811f04c60fac186830707f2032c0ed8af7019200dc1dc8ae9079613a41a48189030e0c9c26886d90022003c18080cf0b8e0e3e2e580f5039d033e035803704c60ee410886d7091e033c2cc43278066019c08f80c900d600dc4c1883d0686265c326898c82f70ee48168f331fd637347cc821902f5047e186806700660c1c08f430d80ce00cc0428033230a00dc1dd827e823f01ac045803707720eec08f90eb1b960c9c499429d9d1a35ec1108ebe823f0ee41dd90eb0cba43b2045c08b006e00ac1dc811f039f3a4c1339008823f022c0158067006e00cc1dd827f010b0324042408b8066019c1838037077608d45e383fb01164614042827e81170a54045801100ce00cc0ba8307046a2f1c1fd83f910e201ac01b8263077213a45e283490312047c6d28f011ec205cc10885b702b9047e01b8267077201f4749408b80ce00cc0ba8307046a2f1c1f5808b04260ee4009829515ee1f0409381cf20ea36c48369073023e412a0e7c3b91b4a40d481990191e023d8416381ce811b08d41ed8bc68117007c11a406b80ce) (ReplayFast.packedGroup 6 0x26497a8453260a02bc7489049043a304424f40af81624bd42bb92ab004a01ec217848502aa02bc1f2924c816300943fe823502461ff497a8453085a4aac2398577260a01ec22682ab107e00b4289826f22f602c405280af053e06c419b818302da0b9418d820f0f6e1fe4139905f20c2195c831427387820f141f584d30a91046e21792da804b4cac08d802525564bd4239845106d1046e9958025010212e473b8e0b1f7a3f1c03785fe820f08645f140e7825215dc955807f08520cfc073897681a72194139921c804b4cac0124099810215dc9558129020e1712012c025063e4bd422892ab0946020415080990b3a09bc25f811b01a637fc7168e2f0bba35b204cd2f508a210b495584a3010215dc15084850b3a09bc25f811b01a605540da80991d3635d42e08e98813301bc1db87570132025412180f91b6d034e04092f5255612141c984bf088a1144227825b094615dc0168513002619a411a8197079a0a7c1c680d28b87048c435431f804a4aac2bb8081063e17142e18e228b3b4bd49558485088a113c22884a30aee47f4278859d164d170e747905300de1124827431fa5ea113c22892ab094602042bb8123020e21ac12d811b005a12141378013072611140cb83cd0a260e343348235053e034e59386cf0d4e0cdc2a4831f0d0d009601285c301a63dc48318e911c4a0bb4233421d9ee2207483140d38b86009410e8e6b01a637fa2e1c0250b86171a2e2c1290b89171e04085772556171c0948f831d4638dc85390a905ea119a2e3d0490b8b0cfc0b285c70d9d170e21792ab010215dc24281651c46034c7474165a43a0cfc4ef81b281a74bd421680d2804b009495592f50aee11cc04081231d22389403783b70cf21d743ea80d6804b009497a842d02ca034c6f58283043638aa0b2ce5b24ce0a0a069c4b900de11ac0f787ab09b219842e24025804a034c04081411f06041c82440d3810210bc9558473020e36b47478e23043203e4037821f01a5041e2bb8429243a0cfc0098165036500960408025020e05047c1801308524122083c42f0026041c2148f0d1d1e13642e14107a5ea10a421684b90cc23a3c71183c500de041a300c06f00090eae20083aa86d33f1c7e18e7706d23f122ffc00510c2136422085fb8bf63bca2fec46705de3f2a07ecfc31b2a03f47e245fb89a6093c4ca45dd84321772085c10b019d17c678984b320f11776176861102f5174e16185cf85de12022e2cf150b8a3c5a2dfc5bf1c6117362598f0e8b93198478b45c5843627da2e1ce23111a41422e0c61103b516fe1278e2c898b13148cc45b78c2218c21f8c3ed07e116ce83c821b0b5b420402c8f12851742041458db28b4715c4155922d22962bf42ef859c885715c42d1842b18fe0f8c24286c48b47144494f459d8e1e0e5c1c087208b3312d4107459185de119a2c6c0270b59147e10d851f056d0e7e133839e8b0b0cac0d24555868e15522c0c2b905ca0dfa042c473264e02122bdc2f106a915b62838bea8ad7136c001454f8aa61f122a2c0730095150e15c80028a7322040c5453783e21eaa298c06d009514be31a87ad071d14b617684388a4f2ff43d688968a43099c046451f85ca05ea139c2e504e513de8d083b6899707c495944c98586051a262d1910749130e1619134897745641ba44b583e21eda083c0050ff5000e00181068967000c35b44b18006490a256c0030e010da600183688953000c360449f800623ea24ec0030d1d0d0600183408937000c92c44998006243209bc003026d125600184ba85b7000c16d443d800610f20ddc0030375034600180d080a3000c028449380061afa247c00312c1120600189a88553000c15440018006000223ec00311cd11ae00188f283e7000c0f9446980062832233c00315c1118e00188da88bb000c329445980064d02224c0032611110600188928873000c98d44178006214a209c0030c65102e0018bda87f7000c3a943f180061cca1f3c003110509d6001827487b7000c5f443d980061c920d2c00303490f46001871e878f000c64a43bf80061aca1ddc0030cc50ee60018622876f000c30443a5800617fa1c7c0030bf90e2e00183e686eb000c1ba42b180060ac20e4c0030391062e001818a800b000c00240978006025a026c00300990de6001883686ab000c3eb43518006460a061c0030c2a135c0618866869b0bbc1a5c22102f50d0e001898e864f136416441df8436077a0f8c00303e10c8621a83f517522a0a186c6d110050b26471841303de105c69d429d80060b141778c1a852b0bd40bd4291843605ea146c43503dd0a2e10c82ef02f509de10c817a84e70ae495142718a0e098e2a7915c84c30ad4159865f06561b4435d416b8006174c369842d144a19ea072c02500320ff455c83070ea2144c2028541051a0274113816b01ca484a0efc00303bd084628382f5196e46e45d141df82f617f417287ad25220aca0edc00313ea12720ecc00305de26a40f882b90f6e4a5410441bf8c9218320bdc0030ffd0406001843f020105d6001821903160dd489d916f041e2fdc11d41498006086436041478006306a0a2c8ff093e1f02084c0030211050e00189dd230d04e69108813188904d635a83e8826349141388b20823f0ebc0ae4119857a067207ec3ed17f103a600186de81bf000c30a83e6819f)) (q (ReplayFast.packedGroup 6 0x10c012837e8087058c01d91630086105c141821b015e00ec060822b00e237ac02c8e328457086c25881f105760afc3d587b710ba21dc0fc8bff041e09e41758269045612fa20bc0af0506086c01283439e22016483a428382c602bc01d802520da0a0c8b18f1505860d0c0388e2a850700ec0578163004a41b43dd806d0a8e18648434163850610ac10d8163015e3c3c25e84a8850710ac0b18283097200ec193841707da187c2a4442ba0be174c0b143938586136492f42838506418c0b180710d590a0e05781630726086c21a82831e32086c0578435050612e430c85b70b922a0a1c9c5d320bd058e05782a109720094358816284e738ac5628db4815f02bc139803b004a0e4c827904b0436050401591ad0856388a1c9c0af07260c1401d802b235a38ac038807d10ca1eec15c8343868636d21c9c0af007600941c9806d0f761482057c581088a02bc139803b2092169421492771e19169610d8141085701c40f887b708551606057904e888b1114057c273060a16a401d88650572417c0578e2b158a3c542268db509b21bac0fd40afa0be01c40578f14888b0094825430590ca160490e427384e60c1401d802520963dbc0b08e2300e22254434838e84e70c1413984448aab01f43dd4273807600ac8d68273089200ea139cf7704e637fa222c305007600942248f72860b0c1482484b90076009482d8f7120be169410d844520c2198425e82f2888b185434f81750f5a36bc4fb8444860b1554012830509b20b2482545a9804a41b22d2c54b067e17aa182c4d905920c122bfd29d1eed0c1601d80251ee641b41828e27158a36c492f8bf725b90c16041830484e701c413945558aaa034c7864429885236b22aacf0d0076155420bc4171b05155601d8083060a3b5a29bc7c904d1042e085927c8a47031482e44bd8c32418a24bc619113d12160da82ed16d231721e6c071079911be17790748893058418240af8a6e02ba222cac51c4910a65628e2282c716a482d904b20d634040b18f10882f2b146f54305867e219403e81d123a20d7418243cd800a204421a91e3175207ba1a3c4d905e50cc66c68ac51bfd00ee0fe803b0252048c7478e5b1cd64b1474b403b804a07f401d812b20d601cc1988346807700940fe83cd024600ec0398265a0da3c449628f72807700940fe83cd024610bc01d8264879b048c094837f0d121edc1e643b780de389a01dc03b076d0f36827821b08550dfe094904a868f04ac95a4331825617c2132c5cd1f1e10a4794424784360bb40bd4217804e360a0fec37f088a085c0fe837f007701cc34487b70fa200ec1a0909880771ac417785cf174a45d489b82bf042a086c1328331007634343ec9342842f07f41bf8025076e01bc0128e27003a4b1c22441fd83fa085c748837f048e0d1c6f38e951d2e01c42ba821b081609f47354247879a01e474b819d1aea0b241f684d309ae187c1238e9c879b0dfc6f38e97086a086c1418e5a868f01e472d819d058635d43518e9e848f093c74c4217890a07f601283cd06fe07f4039821705860d0c2e78246842f1a243db82170bba4a4c78a421780e6020c35884b90d1200143e8821705861a7c2a441fd83fa3c42123c079033a36f210bc005082e12c424082a70d3e08541758347048e11bc19841fd858607f46d886a320e907f603c819c82c70b0c26c81630f561f4495381fd042e085424b41638ff2209c1e283c3097a058c8cc4497a26a0a9c1758554889301e441f819d1ee64a946d843cd86fe0f3424b807309661a243d582c3004a417c22480af886a07f40f7824309a613645dd80ae892f0dfc1e680250586112423587ab253a41b20b1c5a50afe148c24b81628893389c7158073089238ba1e6cdeb079a0dfa2eecf131dae0f9628c8b9e879b01bc1f283cc8a933c3c78b8f130cc20b221bfc37f0a923a3a05bc61908f202da2a4c54906fe413c2e3c21f0e7e2ffa1bfc549243a0b9443282b906fe171c74b45d3864e3c522e3d21d05ca219415c837f00e6050c84345c582fa170637086e905c5168e8ad83c4866b15d42928865243a0cfc366831505c61ba419a4549804a3a4c0129071004a412c90e82e50286119c0368e27033a14860698db0897f4b3c32344b5a5362e8a24fc4790c32486a242c0251d25113e92a804a888b3a5c72d83f71d3d10ae82b8ba31edd0e4e1c9904a88530b0c23443e5877644ec1779145174a120410d82c31e810f3684584b31e390f068a28f7e876f0eec89d83b704362e942598f3a876f3ccc2e990fc872709cc83643698f622e8a18fc6190e450aae10d852084e707c43db8272833b00540ce4273843609ca14fc4b502cd0a2e1fb8e5e84e7083c10ecbf7096107ce30c85208307061430c91a107b502be330907a804b00940958025010217e2012c0af004a3f020aac26703e502c68bf83b8815f4aac24380b1015e01ec21585a2815f009405892f508a6417401280b1015e4c14062858d20fa49ec14540b1804a02c495592f50aee02640aa8e95209a38a47ba82ed08d61edc1f0907882ab04ac2f240b1804a048c2bb92ab25ea179474a8e2920fa41e40378448815f02648264025a556121c057802525ea114c7de80af013202c47dd80fd819a3d32058c025015e4bd42298fbd004a1ff405793051cee3f1c13380fc815f4aac24380250162) (q (ReplayFast.packedGroup 6 0x14a425f852900e602dc22485450c320f941ed8fa90a4e432a1edc61908d20f6c7c544698c320bbc5c08073081611a4109868905721edc84382091636005c6dc452785da050c84c43db85ea0f6a0f0c40b03c211a21edc6890f6e0f6a1e4c01f163213b43f18bcd09560f7c1e4451f84121dc410544b184fa068c0cd409d804e0ff4183884b002612bc04e8bd280cb04b428c802d24464814575853d00ca0fa2024c02d024e146400f805309a20124492441da28a3dea1e0c3c11ef50f0e25d83c283c30ae40f043ff8816084c10482b908d10f6e10f913683bf132402540b78892077c01d8e7703be0cd405b415580763f1a05bc44903be00ec039815507b63d6c80080b704f90f6e01d8fbb00e60bbc1ed41558892077c01d807302aa0bd41edc1431f8d05567ec815520010d1601d8e7686170d14185853683f7186c83441df87b639dc1ed8e9f07b607ec2bf83ff03be07ec28c922309a609f42a5812d246a00b414e844902ea16042588ead1d623abc2c2851e83bf0a74224812d03be39ba1ffc29d089204b415881752342149c28c802d04fa488c2a584d30b1e15a42c0841d096211cc1f4819906920fe41ff8d768b0313ac3fe8d748a4f11247378e711ce6086c2938e588aff0f6c14e84490a930bd4933817a8a5313242a243db87b61514290c6190c3644ca1edc44903f613242908233825a0f6c17282f505660adc15c8233071e1eb42bf45219f8e14847e6423384fa068c11944c98c32186c84d43db831605ec89d821b230e421a14ec4090a5107ee0fd8e8f0b0207ee0fd8449053a13247428e811d0e169437e82ef07b6062c22e91bd10fe13fc34a869b028e0ae4342812b0da213442a585d489931124264821b0a921eb439c92a7174a399a264c72b1d9a0bbc2648e62853b11242c1829d0b5112ce1778142853b01cc10d84b3009607cc30d8f4683f711240fd90cd071e1eb414e8ea71cf2086c72e429d8b0207ee2248593053a15240fd8e851d023a0c74385a505de12420fdc7390f5a112410d81fb058a2e94768429d9d9a39fc765872b0539164e2c185930b5315142d2c6190c36400a2c9c073043607cc025861b22661a9489845838e5615122c0d0cd0a89158e31781c88a93225c1c7861b1d9d151e0748f808a53186c924452188f2099c13a45099b7211746df44eb80e201cc6f344e180e63a4225fc575173e0cfc90e91b30d9d12d622d83ce89631d841ba847322b230841f444a5a2f20c0a1e6c12d079901264c184e5011e0122248c6fd095903fe00d80fe890b433402544499d120d04808428789220a1a222c07112c50a0e150828288570ff4270442988a24b620c4c5190311105e2768592824b0494224414d89ca0532097cfe3025d072e09681ca817b166c05e43d18b72268a073c4510c8502660738098807707d401d4259894a096206ac4db01a90b6618a82d8877318742844051886a014216dc12b05b50dfe30d8619208d0d0e7c08f7b08ba3dfa182c26f1b4619e433e42ff9f4e3d0c1df8de485b714a42ae815c845704ac11542838586273a115c55d09d507360f882da81b7033c06d83e8823708f41ec40c188be05ea021c03b008600947df404380763b9c021803b039a03040698283023600ec115801126ce4a242e182ef028639a2141c42f05060aee01d8fbc8507003c00580110076009455c830707fa165c9b385c30452042c7ac84ef243e1ad408983e909e211b42dc835a84d718647e3422b80e6048c73440c1839a00ec069826b018208aa135c1cd01a610bc021803b045601c47de814115720ff4705810b801e002c085422b807604cc7e541cd807604a47dd40c180e639da021c04300763b9a021c043018104ce28382ed08d20f44099826a818300ec6ca40438076010c06081cd0236034a0e6c03b09c63ef2060c043046a00ec060935881a700ec7e040c1854208840a082ed02e62c6c3db874d1aca0fac8fe86370602294a021c03b1e9e088401d8043042204a47ec4043807604a47e9403b804a010c8368043018200ec069807d0aea2eec09584d31e2a09f41618f7704560bb403881cd04e5034e02180d284570e943be83b90eda2eec2698b9f09fe0b0c2e7813f090a3e9a021c22b07ca010a115c22b02c63b5a021c22b00863c4a134c2c1073908ae11580c104364a9c3d5877507ee0b0c0b1803b0aea2eec269813f036a284c7bf422b808603040cfc3f72101058e0b180c125261ed48b487b70efe0bb4962804300763c4c2ba8b9f09fe054c0e1921906562e3c78e416381824b1402192c281830304095819f045503060cf8163018200ec13484291c46458400e8f0d2092483417a905684d3067c0b180c1004a1694825422b808641320cfc30502c7413c19a80d3808641e2060c0431f0e0302057c54b015d030606083350aea09f47b740c18086413401d807d0086219419f8f7503a217ac06981a90ac6067c6d940afa40a066417f83e880b342b41f28f84808702bc060805900860bb40b1821b258a38240bd4163a1160bb42178f1520be0b0c5f087f315761132060c0af008600ec06086b102c6086c11593510a0e1dec2c184b48457010c02c80af02c604a410d8619052a415a0b1c0430252413a057c059008602bc0b1821b02464b4c5c084a882c73c2c02140afa582010a02cc059004a16a410d834280b3) (ReplayFast.packedGroup 6 0x5c1554085a0be41a4042906480cb01240159209173e1cc401d84ff03de08cc30c906d00ca005c7df42339776134c5cf84ff00760bc41f3835507160f0c0bd832b22d2178c30382331f8507361789013201a07345cf873109fe402430c849a839b073480b43ab845a1d2a0f3c04903ce078c1adc27d090e1d120f1c12b173e15d40f1835b0419079e024802b04ca079c0c783ab202a41d417680fe875704ac17883c907560bc407fc18b009605ec89d8071089a107c58d8e2b01fe3f0a20fcd6d01fe36521e4d00d1b3e401c80b83ed07862e8422e41e7973e15d45dd84ff09a6079c80a908b20ce36f417692dc83cf0bc42bd838b0656178c0f34265809200ac904812b016a005c0c783c9201209947df43c98792012c0388e2b1bd64b1470543c9a00e385c1908fac875741b41a58db0865b412c095888b073a388a182d09d1c66111478e423380fa04ac5cf857501fe06c427f85a104650aae178838f028e1f4c95b8ee713f63f2213ec6191de908ce1788b8f08c21a620f7c1ef0c32416a10ad0751b7a422c32a8e3283df113c82441cd8c2e403480a84912025066e1e3838e82c70fa42b283aa816f41640e6905280eb009c00b924c8093063c024405783de014e0378e16806b04b401a40498b0601d40298057009202dc7b94075816e41d40cd805300ae01d405b801f028a04b449284d302620ae477a8162833712fc03a4163871e1ce40b182f50335058e8198003205901d602b816300a6007c05b80752222442485a861708b240d20b1c0b720ea02dc196904b016e0bd402b819b0f6a45a402983c902c507f678882c720e5073e037804a80af015c2c2419ba30e41c20c4d2f71e69058e83989fb1e21035e8368065a09641cc0ab8db080b3005c1874057816e0cb402c8065025a014c77a80d707160ecc83b8f7320e21bf402b4065816e0cb402c904b05de41dc247907080b312fc05b84b900ea016419682ef00c9023e00481d880eb02dc825832d05ea019602980b720e2461c3db87b5227645a40c59135041a0ae407981ce80af0194169826080a7063c2c1818f03fa063c18280b700a600ec88890fd04360a2c8844053816e01d4182803b00ae04b40b1851900a609f4911855d09ca066c258823308aa023c15a83b1094e128c36d863c82c700ec0b18f9d1f3218b415541638076035e838816320ed015e182803b00ea02dc10a8519024e00b40299235099a134c27484e500c206241a481c3011e222c23984a70946159c96c806f0762072402b80d704ce41c210ac03b0256105c2a48f851f3a08547d1441789da48d420b85110a2a0f7c1a484b5083d15262a48163216643e427d91068a9300ec87f90b709f6443a256c2ad0c56156436c40858dfa185c256407580ea0214071c5730102038a0e7c46b1c4d021603a812d016e152413e854b010a3fbc73d8ff31f660cd47fa81a51452123a042c075016e021486a903121f200ec10d8ef50e81021603a85490a32488c26980b7005a0cd40e7905b20ee41d430b808504e9152603a80b70a923fbc73d8f531f663fcc19a81631fe915262a48585816e41d22a4c0b700ea0cd42c28eb71cda3a2c75e86170a91161605b858520e202dc2da85a91ec116d605b907702c640222c2d0d51f1a161480e45a98c5a1d0410d8f988b273bd4025458582c643622c1c0b71d2516062698571a0b614c66d884aba5ba41b2145c2670c2e023203ac18f00ea02dc8254075831e01d405b907080eb01d473b8075031e02dc75d8eb505163a2a23fc6171d4101d603a818f03fb02dc7df407580ea002c18281fd031e099c05b847f0c2e123c04682ef043643f223fc0b72222451489d8ef503150c160c7832c842b0bbc2474075831e01d207dc531002501d609580b700ea03ec7f78fd11c2239ec7d985911fe503ee07d80b7042a02dc74980b700ea03ec18290710c2e02dc1c78739065a099c8a28bff21f90cb605b9008860b40dc8858e490b22444203ac0b71f7e03ec05b8075042b406485b90b31d4a185c133808d043642ba0b1c2f5091d01d607d8075016e3bd4025806d002600b47b94075810603ec05b81631d1631dc63a8ebd1d6e0bb430b814706aa012c0bd832d00ea08549a1416381f602dc83b900920e20bb424740fb8256058c2b8827d004a03ec6b185f909a6144428a83f3001a01b4223847f084610b425584af019208d464081ef0609058e2c080b7024e058c7a9803b1ec1058e05b8fbf2012058c8364581816e3efc0fe90088aff0adc6a981ac8ad30fe42da454586061e522a1c12d0e7914de08e83a905322dd41ee4529858e3ee2162cee5058a3c22293c61508b1138630a9060889f417c832849b20cd112617783e582f62dc40a343db85de10ea14ec0ab087505967e1834b1b2902de0b283db1cd6113c05b812700da00b4224801282cb05041f2812d053a113c0368575173e14540b2444f88120f6c227429d87ca04b405b8527053a0114224c01b09d50a7605b852708920f6c14e84e109d63a7c8ed82f5042605ea270c3db016e0f94293829d025a1382293c3db053a012a270c4e1003e24940988e9709a63a7c2a18e9c89c307243fc84e11d32396c5978e9c87cb11241ed80b707ca3a3c2938409089d0f961ed8e8f08920f6c3d380b700960f9427545278ed613aa234c2f506950f9600d845887b7))))) (q (q (q (ReplayFast.packedGroup 6 0x4022049cf5301d63d82018c05900ca04b4024802b006a46b425c809300fa0cd407f84c90a860ccc19c8545075209b405284ff07c603d40e181a3015e090c6c68175006102be0388264814b0124911839509ca0b6a049c065025a01240158035235a0cd407f85431c2e0ccc19c85450752095c049900f1a4e1bd42d589e8812710dc0f3405980ca0124015803515720ff427484e503961ad4201814d07d100d60528065025a01240158035166e024c833818f042900d60498059006a02948458f1d1b7a3dfc84e8fcb09be49d2049c18f014a41d40328035014a01640968049158a0c1202cc0a520cd00d602c818f00ca02940968049005600d459b830f05a62cfc0048b2105ca0dec181822b0636024c38e84d309ce1ad40bb819309fe419c057810f81b641d2057c2ff25ba36f2049d027208640d46d586551c4100d60528f7f014a063c02c9067042a012403b8065025a029402c901520ce08d401a802b1f96422c78e8dbd089a02bc90683ed02e6134c1728a55204a0adc0cc84070346024a057d08b059a3c7202cc06500b202ba06dc0711c6502be032812d00922b140c780a5202a419c7e59075007601940528521079a38ca052c10f01b6044c03284bf031e0c2c0528ef5071e0dd40c5873922b221fc0578d911f323b6c98c8f9e815f0bd415582c50f7241b2052c0a5009200ac032812d166e12fc08984c9015e0f346ff40af80ca0294024802b025a2cdc25f810f09920c2c06d811303ea09ec13984ff015e1b6213dc2f500e209ec20f920d1c5509ce08980490056019409680a5166e036c17a82728617043c052818f00ca04b406d82d3167e2c84172837b06060c6c38e84d30ae20194052804900fa08ac015812d166e043c59f80db05a62c841bd830306361c7427386b502ee064c27f84bf075209b438d81c305ca044c0fa834302ca01c420f8e2b241a37aa162c4ff0b02488a155d0fb1636374a13dcd831e362adc78a4273879a09ec1df827284fb077c2c942739bea12646fb426380e2385a06dc0db031e402206dc065014a0124015812d166e036c0898d9f201a195470b40db82260124032812d014a005c06d8bc920120124015812d166e0dfc1e68e1684870bd40b2d3690749044e089818f20b5044e7b880490056019409680a5166e044c0f781fb00fa043c0b284ff0db2152c2ae83d10ec2064c239920503320fa20f7c0711c49064e91186d9009200ac16984e716421ad41a481a301260fa20b2c10f0226401c17a8262822712fc032410f809219bc05240db809200ac03280170f820c3c0968131059e27b40879223240a066406d410f802e04c4167812d16ee012401587c10a220f7c081819305c2044c1d780ba81d705d46c840a583de0594155818f048601940968049005609f4226827309fe1b64911858f00fa4824010810f0a8613f419c8333034606642a283e90752307c13680eb014a4b641d88175052a3632139c273099205d46c682f50a11090e1218164855707bc0b2803b048609f67738d951f861e1c7a642438576090a131d0691e1e418c7b882631b5d043e032804900561b6491183d109ce0d2435a810f01da0d9c23d427b9ae612646b841659f5a063c7ae81ef200e09ec6cf900906fe403477e816524e109ee19a806484e741dc7b9823320e1099671a8dff1c5e08ce17a845c83df07bc032812d00922b14119818f04ca382c7df826b0799099601d818f00ca04b40248ac5005e099413e80a104e61f2c838427385ea01940968049158a063c01d827307c21edc13d861b1de909ee1c8907684e7156c71a4265825a0e3c39c826506423dcc584906c84cb37fc5848272846707bc1198243a0be41a47b88fbd04360bd40bd861720c508ce15d81ef831e402403281ef200e0cd41bf83cc83df0124032812d158a385a0f3c1e7201a0f6480841e784863eb20f1c78f16350736110808c82cb1d240c541639c1e01c47ee415386fe054a0abc2f1028e274c1f34153a062185c81b4115873a385a07fc12b082d035e242904a815b0b14161852881431cac836408585da0d4429c817b0392051c0c587170efe44ec0a9913706da09ec1854065810a0194024802b20a6063c05080d70659021603280a10256105c024802b2412007c210818f010a02b484c90710ade132407f40ad81ae02b417682ab02ca422c84e852f1b7902b67be8f771e9a14bc6c6408580ca0124015818f0256222c904801f010a4042050c0490056482400f807d025610844458301173e15d45dd85110a2a49fc0a680a106ca13a41e586a90d6a0ca423880ad03620cdc3338115096d02168048e171f5a01c4364406580ca3dbc032905300ca0214024802b2412413c82b82f502ae083c39c818f112e412a0abc221043636b400b8fba810b4014032c0651ef601947bf8065010a012401592090256063c7b88f771ee6186444b873902ce3634198801706423d32042cf5d00cb0194024802b20c6404484c9087010a425c27d81571f8e36e400b8459039a121c5e49185054a131c0b141cda0e208343b58e2f088a3c62042d0632132404417680490056063c83880850992099407f408583c608ca032c049005648240f38065202a419c845909d09f63f2c00b8f1d09c636f2032c1e7039a019404280d786b60122042c2f1010a0124015920903de03fc0c780d683df) (ReplayFast.packedGroup 6 0x38dc706803b1c7e186c2a983471bd902fe01890a30062009c05a8f23217200c47e9821b0076430c30d8e3b086a34d469890bd2182140444b83f503922a0c23b84750f5a1ce42be87f909ba07e45d19149048208fc14382e908b902f6217904880c30044802405980624134008c027009202f400b80e107fa1f8c5e384d30b2e016407f80db0022048c0648061017e0a74081810b01f641d483692d50fba41ca06dc049017a036c02c40e1817a012402c803101b6031482d40db802e009c05a801300da01f47138e9308de0002067c4db023d02f60248fbf0092016483a80aba0da0fdc7884059a012012602480ab0032215c02c8049019e02ac1fe87e3178e10b42698019004e00c409185c3013a01b4072818102fe02f202cc0490156016400c88570062170c036907d210212cc74a40ab8092033c02c80e107fa1f8c5e38597085a134c0188019004e044430c80ab020601f46668061021603ec3a885f30a820fa41ee84730426036c7bf8f771dae08a47be40db85da083c3db880f104e10645d580da82233dec702909881570ff45e3842d015639ac7bf841d239e127a055c3fd178e10b43f184d300320bb421d80ab02b2084c10787b7101e209c24f8bab1d3d038602480cf00b200c41608f7500321162067c0490222033c2e1806d0032215c09183fd004e00c41ea8307013a134c216818102fe1d4405ec0bd09e21a5c97f8064819f044402c804900320ff4013813100fa004c05491fd021610b42cb806109a6032423681131196038431685a50a421fcc0678282822700c48fe80a90076010c0898fff1eaa3ff477882ef1139038618084d3071e019439687d300e213fc1f484890d6a0384278854105be10c45c28a6f1c0d04c608a801907fa186c30c83d509a605543168ecf226601cc39d411580320ff401383d5060e134c21688cb00ca01cc1a28ea0817b048c05e411180b200c47899079033e3f02067c027003201f41fe84ef243e044407d40c9819e487a02cc04900aa016406440fb80fa13bc27886b503ae0fa407a86a104da0e5c1be9143035901661fe8bc7085a1f8c269802700b201c401a8065822a1c8a02cc3fd0fc6134c0138065024601647108e1f092e37f202cc4d30b3e3d7402c889f202902f628d81d507d205bc2dd82fd06f602f40d640c980923bf401a8fad058600641fe81c909521dd410983dd02e20f54269813c812700641fe802709de0324257853680cb02d470b40618bde12bc90f404980c2012403280fb0c36024a07dc0270062031405a81c9101e0c9c78f8deb010b154c8f14061804e00c402480c5016a04c40308017002601f407d4061809200c401380c5016a38a4030839c80cb00c402480c50262009c0328017002601f409980850c3218549298031018a009c00b8013016a01b416484d309ae16fc00082ef213104ce01880c5004e005c009807d016a03ee74a8e290062060c83e4085804e00c4062801701f501960988049007600c4062802701a602d40328071059213646f440658062034c01d804b0c2a0b2426c85fa809305140988065002e04d402481ef20d204cc42b80851d2104ce7878f710266419a042c55320ce0e7c8314065828a07ec0328131071645a47f090e31e520b0c5c24065826205140a681650316072489d80650096058c038821b095237ba032c7fd02ba3d440328cc71fca32e428386890109059630d806482bb086c94984a91db105360188fdf21be086c30d838f255a3c9a0a2c13100920aec09a81ef002e009c833814500263c3c09181331ee1051683382ef057604d40f78e25002e01f40008e90826b005c3fe8f710ed6149c8304131a00e01540138031018a02d470b8efd086a136401a813a824f1364465412183de012a08fc2c7000504565a1872c8227165c27782850dc213c41f485b907e500060008b71090103fe018906a81e311e418f406180c23be2075c7d316d902be30a907a814b00c47894093864e3c7a030c06101a63ed2030c03b00ab00c48054049a0ba00c603080310a32024c36c92230b1e00c428c80490056215c2de818100aa04d2049c093009200ac018851903a201f442b85bd06e20c6417e839b07060dec07a834f17de120c0904093809200c428c81d100fa215c2de837102fe013c17e8383069d019679790e921ca0fdc7f340618062049c28c8049005613340e8806080b3186430a9044806b1864808403180ca00d42568031003e0164057804900561f04036859280b300d40328031025a007c49281310572134c024802b0f8201b402c80931efe36f424e8f1c8127019401a8031015e1324096801f124a04c415c84d3009200ac3e0806d028a024c0cd80a4815f01940968035003e24942728131028a012408f83f9072a2f1c350845b144e0fca052cf6500063daa049c065025a00d42568031003e2494272804909d21ad401587c100da46b4049815d075e077a049c3f9072a2f1c27f845b095e083408a82f503e205943db81c301e244da018c065006a12b4018907500620164032812d009200ac01a91ad01b601f419a80a501fe13fc28882db0906150c19983390a8a0ea413680f5034640942698f7f1b7a11f478e403180b201940968049005600d4256803100fa0cd405280ff09fe144416d84831dea150c19983390a8a0ea413680f503860e3c3c08093157e)) (q (ReplayFast.packedGroup 6 0x66e29e82588333141c2ab4197867e08920c9c86910524b8a097c6130201019e0f68429025e019c1d192cc831f003c7ab4185a66e07c2099d0630c2e41a2033d18b00ce04ca0c1ce270c3238ba0c0d0610c2641a20bfc47f1d3502be057906a82f3138482d4177912a412a092ce350c2e38ba043c2f1024900f61f6874d0ff200f40439138816301bc058416f803a278a058c0f90161059622892f482c70b1c436416180de38a20aec47901f5056e21a85a3030905663de8f7a82ab0434829414fa142185c84c414da13e185c84b40ed875a03b20a2c4bb2271050e0079000827b12f482d40d58a96035209cc0bf1e2104d60388e228267039c14b918a826349ec83e411f8656047a092c50708b9047e83e81a521010446866904a821b185c82c410b89923bd207fc22307e103de0078fc681eb0ecc13040eda6aa423a064c4ef079d028e1298640812306cc5c481aa806f01fc07a80ed0b161092007c0311f820244085800f0146024401b8fad1cee3efc03988a30285028e015800f014600644bb40a39f82028c7738fad1f863f2c6ca8f4d015b088410840a98bc217bc28e83948147003c09280368123032401b406585ea1c9a01bcfc1006e03dc01b8ee71f9a39dc7d68fbf0102099c0328fbd01223f2a032cfad1f9a3efc01b8e77011a36540328fc28123468c13a403781d2003c01b8fcd1f5a02440868f4c81233f342a98ee7081200ac0948fcb01223ef458a8823234246f48f1860b1c160cac56280a881233f342a984090aaa46b407f80a304620242054c1d100fa00ac2f581a907a202a2051c5e70bbe044201bc00f1f9a3eb47df80371e9a3f2c2838232806f121c09480370145003e018800e80c30b7c27c80ad16f5003e007806101920042030c061023e0d0473b411f801e3efc064c0251f5901867dd800f26560324030810b9dce047c7df40c99b2a003c995802b1f7e3eb47e180431116382c03881f10f6e0322007c031001d01860308fe881fb0bb41a5400f801e03f402cc40900b103f600780fd02163f4c7ed854f1cf1042e03080f79f9a154c07b40fd801e03f47dd810b00c1047e1938fbc81fb003c7dd802b00c23f346ca8fad01fa01c470591ad26b2043665c8fca81fb0eec7e1913b0193059c7e540a98b2a15e2027c3fd15720ab412f400f801e3efc027808d010203a40868e77033a073c705408d804e020415680190b860ff42fb801323fa02a40648093023a1d4414c854107b9013e0278ee71f8236547d68fbd1cee136413381391f85013e7dd8fad1cee17f42fb8e0a801f003c7df802b090e03f40278fbd011a3eea027c12310ae0e9c0a7828f009e161c13640fd9f760434243807d22be008401b8fbd011b3f0407e8fac801f3efc08f800f036e121c1568669011a0ff412f8ab8823f1554015848703d20ab4334808c81a7034c1d3408d846a36540748fc51f863eb432e822116760ee4046865107d23d9c5a0411582b605a2089c2f10ddd04462bc81f681f701bc07d410d8dfe3ef2085cfbd064e3b9a081c08125ea15dc0cb40a3805207444e6814f051e09b419c8383055d00de014885703a202044e6814f0146043401b81a881ff01cc0388e7702c2382a07dc0f918620eea07bc7c51ced03c609c885d037d03a67e686171f8d039617281e281a72ed40a740a186e62c6a032c22105150126032803b0142186c850861b00760bbc02482190f523c7a024c03b08120a840248dbe8143019406980a1005600b402580731d9a091c73a40a181a60194050840905420124025806d00e2039410c80e91caa222c7a1850d220103a614884a905da3b8c009801d1bf103966f2821b09523622069c06505de09dc0328409054201246da83f71b050306178827080cb3bf403280350952088c80640bf80e237aa050c0d30076018407280a1017e0c9c7a582c909aa0c9c10c861b0aa60dbc13b81c9071602343a3916f05d60bb41738827076608ec5538beb057e0a8c13c84930e2a16bc28788330f1217d40bc81e5007102fe20482a100920c9c6c440a185de00ec20480c104321a8c13b8ba5057e186430a87b70f5e1d343fc916f0fca02fc05040c185de00ec0308409054201241938d8b0c360302072c0d300760394874861b08120a840248dc9043212a479640e581a61024150804905de00ec0fd82771b5d038623980f7029d036e178872681a701840329007201a0e4c77e40bf84460fb44529139007a183414081c5046d02f60388d6c80cb102415080491b3d01860188fc10062402c01882a1081201246d982190b590046008904b00b3019405e806107fa1f8c269801100b22254960889f20ad019605e8019004e004c036806107fa2f1c2168011199a414c0788e8e80c3018405f80310022034c0328f891faa431c862803b19724322032c0310022018405e80bf01a60ff48fe84d3015210b40138043219a038403288cb00e2036a070c3fd23fa048c085811481a73f4c7c380d321724304866821b0529036e706803b1c7d02fe0088061017a009c00c801300fa3eec82785c71d1d02f600880bd00624124217904c817b004405e8017004e004c0368895009502f600880bf017a016205fc01100c2036c03880bf01c210d42ec843500e2039401d878b1dd1039621a80710f163c92070c0db00e23f3c01d80e92155036e05f8027016a) (q (ReplayFast.packedGroup 6 0x154c15a832b10d220a444d81bb228d0716018905d0886232c82d41bb89a64c8c35e40b5825202d2019c2cf2279008e08b80230062007c0199073183a3c4483584db038e0ae4094865a8067008c00f81d70b25008e018801f0376009c1fe8ab90ea217bc20285410a6a008c113802b006506ee0ef801f03e230741d882a1038a3c6c78f8d831e2a3c5c2a9834b03760b9419592f3056d07160e2804b00e600ac75041c58056154c0f28073038907c60ef801f03ae07c412b804a83e3075c01581e51d420d0484d41e58aa6064c74e87c5212d07864048dba83bf00c4841801f03be307483d8031055200ac0c241df80623be400f81d70095045e00f840e8047009c1fe8ab90ea2045c011853509160fa20ebc129046100ae0158976838b202474e41a7a28625741eb412d825a0cfc5dd8575173e069c8a181c4838f41cc83b818120dd071603e857e837f10d43b741ab85a2333a0c0c6d30c262e541ba416785c2094c1d5415d84ba2d2c10341218036077a089c2e104a20eaa03bc07722a503be00080310022023407740fd848a13c2077c001002203f40188017018e4cac08980ef07fd03f60008011006203f405ec0bd00e903f60008011002e03f40188f0f018e074207ec001002200c40138017009601b40098113018a148c831906901fa419a089c031002e01d40638064821f021c72d40ef842a08ac3b280cd02c102f6099842f1df501960fb8f70800b0434954400180ca36b4032800501de36bc6b6801f000236c49958dbd03ae35d2000cd6d003e02f400040ef806201946c18dbf000a36bc00f8db301de02f46d880c71b7236f46c680fd8a0e044a077c065000a36bc6b6801f000307846c688571aea00041778dbc81834a3402540bf9c6a01bc75040b7a5de38c2047c1ef20b5021e42b8ed680cb021c0478e2300ca01c4037904b26563a3a032c087011e07c43db8065265606aa032c08f20a6388c002904920960194747821f02b90196018904d1e1a007c42b8f6f00ca415a047c087000a023c00f80b700da02fc2ce86f9255502fe00f8031017d02de0f887b7003e07640f08f7f10ae0822047c08f042a07bc995905a811f07c43db8166810f001404790491c46007c05b808700e201bc946904b1d1e2f2482792c108d24d42047c121021e023c036803d01da030471982ef069638aa060c10f011e01b401e80ed055a007c018806f01fa0f6c64e80ef1d42396c74a8e9b018e030473540ef8056121c52e80ef0712272207ec06f003e03f40e280c7805a031a07ecbc9211603f4560408f821e007c0f881d90f6e023c01881c70411043e00f803104fa02fe0e58857021e060405f80711c5237fc0568e2a830341ac7888f73015a41b2090cf0f0242060483382ef0696417a090d06900624174090906302ce1edc0f88215090e034c7b880c120cd059e82f816720cd048682d81fb024103c6367838d0359023e076804a810f01b4038803d209501fe370824f021a4aa48c682010d0a14fc27a85e9052d00f622883b4800b00146d68005006236cc6c18d6d007a36e46de803705de119c6ba403d806236cc6c184d91ada36c403884351b7a079409d403780fe2142002c0051e1a388c018904d09b2414c827822107da4c5c01e80f10ac5001601b8031037e00146f58e291c66136417792dd1c550016018825f000a01b4037808f1e320964043843c811f136441c8861090e1ce474b8167041100160f887b7000a3c540b38f1c800b001426c931710c2023c845425f8062420412f907905de0daa12fd07d2102164474a41bf806206fc6f58e29064e389a0dfc1bf04be01c40878f1105de1364255425f837e00c41de804b04be3c440c486610519097e26c9317051a41b20dfc031077a41ac038828d00961984098410d8a9a1e5a01bc0371bd600c471484d9024a158c7154037806e043482c8f0d209601c4018904d000a13642a99282821b00c401b810d04f9021678f80851e210436038906b1e22136483a82ef095500de0188037209a3c3482984d9021a158c8274037806e07c43db804b1df606fc30b8f19262e421a12cce5b03a23c5c24380d2806f01bc036803704b2185c23f8efb10a23c7a12cd07d1e3220e4243817e810f01bc036803d1e2a41e44288e96806f0e3c0e48739007a00dc84581bf1eee41e4043908683a33c4c0668ed6806f00f4413806f1e2a41e474b8b150056121c0e8854b006d00f6110803c84af3c7c30d8f1081a70204213844b01a507ee0fd905a81970bb40654199a0ce3dc4834819920c5091e8418e95051641f2121c02d016509060168f7c847f0da42b6423787da1c1477b914884671634008423180da457c0e5422ba20a39aa112c3c11cd50856712806f1d2108268458dbd1d3e1a0484c402983a200a40b441f7885e3dd20f3d06d0c2a42120ebc2ef03ad06ae0d58e8e83cb079430c9087053e36e20f2cdb1053e41b20efc46504aa476c89f864103ba08e20ebc06f0001075614d8238839713ac1db8e92838b116473540eba11603ac82741bfa142416484681671b7d06ae10f836082d70fec14587f10426082410382b9047a05aa0d4c4951ee9065e0948196811b013c046409d803202720c4d1d5031102a601880a8834b01dc93141a384c640220cfc2ad085501260fa80488047008c62d405f8062017a062c0310189) (ReplayFast.packedGroup 6 0xe005804500a200ac018803316ee059c19d80bb056a0adc2a582b902fa1b442218003190a0bcc988907280a30144022825523b603cc5a5829b0c8210b414c802b0062110c005921d05ca01148ed821301e60ae412a801b041e1edc04587f9078a3c3a048c54b09890146048802b0062110c005921d10ca0cfc172817d0b4203c42a582f3030604f40288530812300ac01884430121022e90e91eb05ca06d41078fab027d018e094808a8057002c0228031003e00ac22881b7016a02dc8f986e70176094c073402b808a007c01880bf0d2e167c1838ab907fa009c279854100c6089c015811c800741ac840907f20f20b0400140bf808a0484005801f006204a40d5921d10ca0cfc05b81a702fa010407886e7016a18ec621801f025202dc90e830900d61292051d06b04d238a2035c01f23e62ddc035802d05c2004c0ee81a10146169c22d850281170cfc5bb91d100fa022a05bc2cf22f20aca022c00b0132011204fc4d903bd0246840907920fe36cc04f905c81172ddc90e8865067e022c167838506050116005887500160114432406b86760be4420404580160b3c02282d10122044c035921c8123083404882b9016e3c44839906d0ad641d205bc20d01220114094804b00da072c3dd80be8123011400b82b9006202bc840907f20f641e483e865d0d3a000c0c584d308861fac3d183d4808b034c005921d05ca01140c480b6808b083406980c3008a0b3c005921d05ca01e4094801b02f607241098221104e081c84492e3049609442a583850121034e6c1800b243a0b9419780c30036011415c804b1b6236ec6da8db703c236e426d82b106ea05ec20881090fda1f9430383768187002c90e82e5018636c48368221041a05ea061c00b008a034c106804b017f01c40f78e31018638b205bc34b1e29011601880af0252011400d9161108a41ac018807905724cdc6d980b70ba206d478981371ee902de03c801b00164874172833f02520b3c168803104a20b8410382130532083c05c87b7085a289c40780b70a9612840d940458016487417280311b66034c02290f121d63cc405f90ce808b41740228435037d034e19f921d05a2007c0ae839b1ab502fe26f92dc816f4cdc20d406b870e065a022cd6f1c96393421981e2808333240c682cb07ad002e020800b002e103a005c04105a6002c018806b01e6011405b842f167e10bc15a832b05ca197c36880bf01a63c7c78c8f150c2e0d2a069c4d925ba38ac84690870c2e119c555812f1d2d02fe6df82031b7236f41c586fd01e902de8418db320fa185c83c8145039a10b48c2827e808b010416980f30062002c022905d1c4a3c3c6d780e520be419c24382210422034c7b84045803e06dc022406b80820b4c035801b1762082c9a283250a3d021682e8f0f1b5e0844833406b808202fc05b842f167e0b4c15a865f00d60d6438e808506ad02de05f80b7008102fe020811701da02fa072d0631d2219e42339239033102fe6d7905f06960b940948b3e816f00c46d9907b1c520af421f907901ca2cfa020c00b016e0104094858c808302dc005804100ef006c0ca81a4808301040768031017e110c05b80770016071401880ed017e0e3c39c844320c2419483490631d2206048c3816b82522fda020c03101da02fc22180770082002a097c54b054902fe0058191016d02f62358e5a816f002c0188077016e019c27c8443025e02f405f412f825e3c7c7878f190c2e077a097c12f0266049401b817f00de21a40408860825f077c71290651b5e01041378e910cf2085407c80fb0326282c239854b0e0e108a020c041054902de03b80ed016e002c0188443017f0bcc2a582a50096077c10a40b78062002c011801f016e3c6c78f8f191e2e05ac0158e5a816f007c05b81af025e426c01580bf088102de00f9091212e00ac05b8440835f01dc00f84db025e060415c81ba825f03b4716802b039e3a6203bc00b025e006c03b819501ba069667391db04aa45840eb4077801604bc00d803120fa41fc841907b0f2601dc27c844320ba060415c81bd048e09bc13f8213173a08141b186f280ef00c483f82a90e9a006c789919b08a646dc0b584d3035e0fac74a81810b3601dc15c81a51eea48a47eb8db2825f00c477d907f1e26002c097907b00ce41743b7842d230a3a540b0804a825f00c47149083025e00c483e907f2106007c0b5802b1d2904be221812f20b9077e179813b0096152c90a41d7862246220e2c13b246e0bca0ddc85924520a4c5c883a1047102d61e981af07ad02162f3853f0dee23a2011c027002e0ab41fe804f15721d442028541044e0472005c0230016009c05a40238016005c0eb827c8017002c0dd810b1b6200c48358f1109b2158c836400b8376008c005842f008a006c0e28deb0272095c27b8084838b008c0dd800b085e011400d84d9038a014471a41c589b210bc59f82e5008a005c00d861b0aa6451c4108823227646848f18d6d163638aa005c02300620a84005801b256a0112005c031004606ec7148435081e002c00b8b3f1b660b940dfc1e320f1008e0dd81bf0062008c22182c8837f00c40dd82a11df241fc0df8e29256a006c8b0933711ad06fe01881bf1e2506ee011906903f607140dd801b081d06ee0e2905b006241742a982a1011e06ec7c1897b20cd06ee169803120ba)))) (q (q (ReplayFast.packedGroup 6 0x30418e80f3000202da014c12300510306059800123b602fc05bc00b005e0ea41cc81231c2e42fc13692ab020602dc23981c301a23a2205fc001017300d480440b7874e24c419e40b3841a03b4012868b201d02be64b845101a9009600080248127024c57584ce8127133c2688baf088d002e049800b0002009401d8fbf0126002c000803b04d5002e0188efb0126000407b810b015e024c101842f0b1a049405880ad029e00dc10d83f702fe002c0aa40b19e32185c78f40af8216080c099920b01d902b684386172119027e3988165203d024e6cf90110c321844804900f0126482c80340938126015204dc4d309ae093c8094093a022024c21786192012009c9264093a17e12e41de90110c22403c33086192012002400a88611c2e024c3008e888127404430c9009006e3bf2045c03b010d019e03389990012017e156805e80df0004773400b80de002a043c00101ed02160078fb680e701cc8044077855a019c02fca3109e207b2028c3ed0161011e1b7916f0005008e0008142801708742cc400384361414148400180160004019801b0006008c845904f05de4a641f240238016000401980030046011c018928d0262031406680870165011e011800b000200cc00d8003008e01dc06280b303161164016913b0449011e011800b000201ec019801b000641440238e8f0232087c0e68050808f000c00580010066006c03b402380160004019802303223042011c00b0002008c0c880010036112483340238016000400185f72091000600180ef00063c3400180230016011c000805f010a0e6c013920b002e00c4370824f0116349c56c855f03fe13d4200929680bf024c001800b0062055402f40938006002c023800124164122045d15507023192042c017013602fa02fc09f2099011e05b8003001602149468001002e02bc0e4846b0116017c02340858016008c001800100b30ab41838ab907fa013c07e8092808f4b44747400b810a002c12a801b00b20f6c0238f1c810b011c78880471e2e000c00886150016006c02c80471e2a360c78c822103e611640874059808e000c78640478006011c82580850016016412a801b07b5016604280590016006c1068448810b011c83a4059808e034a028c0031b59011e0288003002200c4011805900da01cc005801b0b3e03cc8ed8255014e2d2c14c80b9107e10b4042876b00ca011a042c111209e41240a28dac80b30164422800a80b30144011800b23b6029c10980590816151a02cc00301ad014606080ad0006004406e8059108a01cc00d80310046000c6da8f7720f23a5c176817300a2417c2b48bc3030e0c0484580eb0a0e20a42608a7b082a17b453c405981ba01cc06080ad00060044422801b018602147bf80591ef1021600183010442006c041803100460bb42718173041e032c21d80850f6e092c2b48bc30e9a1dfc8fa81870072359465b814b14fa0fbc2d882890209030e18980c281bb030400d80ad03b214ac84940c1816e02b6001800b003602b40a0802d018201b49608012815b000c01880111b5a41348279057015a3dba069c0032095029e37080f323b60954053863f05aa0752053c6e123b60954053863f045a19b2061c4591b1902fe12982d702cd02de00180ee815f000c711409b845e2ce202cc6150699008e00180590062008c78680ef0bee3c3c062824303a1008e011803100b2000c07785f70136419483f80c5019a0904059409b80b2008c00180ef006617dc018844301360314059802d015e033493781de815f04c42968f7481370b1c0188c1120ba042421c86b90d22419a011c0030062016482a904d09b6008c019928d0bee07148244023800600c482680590002008c824842f00e9022e0019048810f00b4937407780be458202cc00b00ee0164001904b04aa006c1ed907480ef000c02c904b03fa3c44018906b041a01da02cc0590062110c0438f0f05923c4a043c0590062110c001800b0106022c30e80f323b6095415c831d05ba0d7c043861b0c8610b4057809b059241fa04dc3c50ff61ddc09f87f70fe2026c33d40af810e016425e4087801601640188003011603cc8ed831d05ba0d7c221808704aa215409d4087801601640188003011603cc8ed80870ed60c7416e835d06a641747b890651012152c03c81230361022e02c8031088602bc05b80590062110c1ba81c922b202fc433808a817f01640e480b70d123a4205bc0590062110c05b80af815e0b240bc40b780b200c4043800b00360dd422c9159016e424483288a920fd02de1c59169058e0a9c19580511ee2417442d880881171a2474c408780b2000c78690552092137c01882c920990166005859f0006016482581fd20e63c44018906b00ee41d411481e680ef41cc26d81c706f220241c5832b0a961fc43af4059800601640058121041a01dc005801b08b20e3c42280871cd601cc1e3408780ee002c00180590242006c045818908b2021a045c00b00060164090820d0016006c42b800b003600c41c587f100ee11648b081a91efa3ddc0b18ac080ef002c0018059024200c400d8f0d20aa4a348268dad20a2037c404838f0ee6012c3a7883f08223dbc0dc904f0236414a028c0c522c101161d48b930a3d002e00180110001000e0058875000500ce06e80768007002c04c8129000500ae714843520d5) (ReplayFast.packedGroup 6 0x3f0a007c01b007a005c0048001258a1234000803d0012005c962800f003600346ce8211004500f6028801700120bb401c401b8252003425c801b00790146094800d097200f4000801b08bd00f601e801700120bb4006842f00a202dc7944051807a0004006842f1dd500f600b800905da0004005803c8087005c16192a5001100f6361800c802f04a400b904e8037023400840178252401400b800d09720004021800902523eec82c904b043608fc82b4017801a000421781291f76412410d81b70bee00bc828815f1c450036018800d007a005c805400d803604a4826800905da02dc0068f3e807b3c0c0008ce28037003478140178002005c0188fc0802f00c40064015985600ba006d2b520160b0c00482ed00a100260918f5d025200040c78f6f001201247b94009801200047ae400980123d72005c2c300a100269a9800905de2b02004c00b26a606dc01f87d300123d5c2618ede801300fc3e987390016003c8c380ad098639646be85f70011002e09580648013013c18380a9169a2ae2002c08b00be0014802400780a60082002c0310012005402f800d000a00b400587f90aee4bd4152801b085a09bc1e28679000d00160048031002a005c12786e10036001403f810d049a46340f5866d0bd201a200dd2ab0aee017200bc031002a0034004805f202600b43fc800b255615dc97a82a508e610b400d8075002e03640628063013e00f4813401b9d120f1470c8da30cf203ea005c03120120044005901f1b4e02e481c400b805a0084038872f1c31002602f9305201200240248085014e095400d80f3001644fc22b82dc801300c400a8008800b0014127401582ca022c80480150092017c0459004802b022c04280010029018e76a8f6326c203047b6405f80d64874432831500be170416c405f816a21d4000809310ca0ae404c921d013a4024809800d00c6152c74482d90da202ec06182fb00bd030e403880d0fd246449718b8b1dfd02ee80f8e1d02b640f202fcf0700be40f205ac84523b601e4094921d0bb60674184409d867e04a436786cd01761b9c374809d038201e41c681b2813b0cfc0d685cb0e1d024e19f81290a4a15d404986cc80d704a4035833516ee167c096406b90ca487418a833f05b21b84374809902520b8c00f859f016a069c031845b0c7603c40618207059601ac04e83090bb502d605a83d70b1e2bea00ac1650b3e0052064c1352095031e805901309ae0202061d1f30a65018626c813e800f0a845bc80608007001c0014047800e011a060c007019d02fe00381de8173001c2b140b7800e0a42059c00702ad02c60038100815f001c0a440ad800e09da050c00703b5026e0038174812f001c2544087800e478a040c007027501be003860e80bf001c4044057800e104a028c007028d0136003872c8097001c3914045800e0e2a020c007056100fe003838e807b001c44f4015800e068c0254013802a004a01cc00702f500d62a88e8e806745bc017c00706e900b600381c88053001c541922705e50096003804c8043012c003c021006a008485f800701320092005c0790ed1001e01480210062402c003800b200a3d7480a80db1df900a60109009016600b4982802d004200a2016c021217d00a6029932b1d1100968048021804a00ec01080b0804b01bc010c087000e008401d8158804300c401d8efb00160864108803b029d0036269824f16f100262c4900a800f002c017800d000e02cc982800902ca00840634007801642fc014817f004a0864003823d154e1e9489d8bf30e9200cc172800d024602cc01680ad007205c40b6851302a100e600580b3007200fc07c83eb07da38bc6528132805300940068007047a02cc85f803305ca00a41b8853b02a100ce083800a804b002407b400d801203dc05c803b0215001e003800d011602e2006c10b000f00cc00481230166002c04080f7001a059466c8451192e28c460286410162158477d84a7058602bc85f83492546053428b82e50192001c659400d816600f4012873125ea4c14006403d8066002c09980311df602b41c980b080670024019803d02aa038c77d80e9010202cc0208133016202bc02f814c80830024019803d01d2055485f80e31df6048c056800b043202cc1f6804105660b940508b9b03c5010615c8c7309b202c201ec02501324012019c0090166042c0bb8865243a0bdc2e24009801202fc0598033000200f485f873125ea003621690072016026c99580571d110026000808100824014005815300da003400480510166048c017851f0572120426582e5065601141278c65197a06840b440458a3e011416e82390f85010602080010102002c0a9807900da048c5bb8875025a402c5bc813d0592175c8164041800202040a98079001201440598123001600bc28f82b90082025c19f8b7700d6069c078409780020204802800b00f201b4265832b09020b940a9800d001201440598123005e147c02081690342074c6328253008a08e4621405180a2048c03c800922f2003489f823d00fa020403680011d12402470b800b01f20eec04b8749085a10d4206900701a20f4c0e183eb0229014600081230166002c0608213063a0c5c19180f3005202dc74480511c2e403411b80c3200d014605980f30002002c70d902d0186014480e40c3803e00b400940b78166)) (q (ReplayFast.packedGroup 5 0x41b2007c031000a003c84082f5016e41e2007c031002a029400e904d058600140078e950056013c02d8db2805700c400580a2803b00c400a800f1d2a01240288db2802b00c47ba800f1d2a001401d9083001638a482e8015007e00bc3ac87ad22b241e494e82b9003a00ac83580a5136201c402580e10129007601882a510c6152c08f40178006001200ac031209a16cc002400f8062002c0b080208017002c00e80050076005c00a8f1f1e2a396c10d800e802b002c00e8017000a0054029844d012e00842fb8034802b0084002806d009a1134002803902d60052007c28b1e31002e01880050016420401f87ad0e72003c01e80431b65003e018800b210200b483580451b66003c0c240458062001401f87390f5a010e10c80ad04762e9417282b90fea4132005c0050076002c83490a1005a010c004907720b21a241778ea1015a017a021c005007601ec0208f1e80170064022800b1e3a0114002803d1b7a08640029099006e0a2c74f400b80f6002c0208005007e3c340248d83001e010c72d84631dad0126011800480170014066800b05de02b40318ed6808b0014004804520ea02ac82540458012049c0248f0c80130014004800320d900261938008806700146f580a11e2d009e0028e231b5a0284828401b817a37aa00cc0051e1e417c10d80b7012e0054172904905721fd2002c02100aa01148c88019201e001480b801b2012068c2a988cb09a63bf40b78b15200d006e0368019201e001400d8077200d006e02a806d00d100660358e17201a07d430e825b0eb6015c80390110cba00646cf8235044618845879009055a19a200cc06b1c2e4034808865d03ea187412d875b00ae401c00c83fd004e4b845b380330a1607e4804860700b2006c6578b7280d7015c803801d002e3a2401685f70d12402202bc03100ae402480588491df9015e02b8e17007a40446cf80ff2019015e041861d006210fc3ad80c7087e0094058830d00ad01a60208efc80cb0c9c26c80bf20110106022919109b24bf4040402b806200aa004cefd00020294773803b00463c7c0208d830aa646840438deb00f2085c00440638086360a02fc00f1b7d01760578db080b7086400a40139bd635b402d8e3280170bbc0054003807e1eb400140098012004a001c0090005011e004804680a70024119405180121552026c0090339010e0048248807b00242c640238012026a00dc009033d005e0049160801f0024562400d801201f48af40098012003c80a4009801e008c00b800d001201bc00d90128047003c806401b801200342838017009a134c059400f807a008c021800f003636d2011c00f0002) (q (ReplayFast.packedGroup 3 0x2e0098009001e1364036802880130044007800b011e002406440138022003c00580210026023c01f877702720c9c1618e27004a02240304013804201b400780110016004c10a802d0082006a009c031001e00440028487007e006439c803703a20e9c9198f148023005400b80110042002c00a80170192001409c805d0016005400b80c9000a01c40094017802a008c02781e9003a005a011c0050076003c011845100ee019c0f6806d0336134c0488422804700c400a800b005a006c046801d800a002c2268097004d005e00580331b05005600b8005001638ac016846b1d2e008c6da804f001e0014023802100e2) (ReplayFast.packedGroup 2 0x60004002800700ca3bf2001c00301ed001e01880031f8200048054005800a000c7de8001200d001600180f7000a007c000800d1d11001600080050bee001a002c0730041000e01080110032004c004806d001e000c0208f0c8007001400580031e29)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34300 : (runProg 6 (evenMask 217) (s34300,get4 s34300 0) p34300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h35 h50 h51 h57 h74 h77 h85 h99 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have good : Claims4 f s34300 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3654,(R (R Z7562 u119 119) u123 123),(R u1 Z13 1)⟩,⟨Z926,Z4805,Z926,Z926⟩,⟨(R u99 Z1853 99),Z5865,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2645,Z6922,Z2645,Z2645⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z3854,(R (R (R Z7671 u21 21) u85 85) u123 123),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u32 Z1215 32),Z5001,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2007,(R Z6178 u74 74),Z2007,Z2007⟩,⟨Z2991,(R Z7091 u119 119),Z2991,Z2991⟩⟩,⟨⟨Z366,Z4119,(R Z7808 u119 119),Z366⟩,⟨(R (R Z1410 u83 83) u123 123),Z5298,(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨Z2192,(R (R Z6463 u21 21) u85 85),Z2192,Z2192⟩,⟨Z3225,(R (R Z7219 u74 74) u83 83),Z3225,Z3225⟩⟩,⟨⟨Z600,Z4587,Z600,Z600⟩,⟨(R u96 Z1602 96),Z5525,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),(R (R Z6751 u74 74) u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3430,(R (R Z7342 u21 21) u85 85),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3699,(R (R Z7591 u83 83) u116 116),(R Z87 u74 74)⟩,⟨Z999,Z4878,Z999,Z999⟩,⟨Z1901,(R Z5980 u83 83),Z1901,Z1901⟩,⟨Z2742,(R (R Z6969 u83 83) u123 123),Z2742,Z2742⟩⟩,⟨⟨Z283,Z3875,(R (R (R Z7687 u21 21) u85 85) u123 123),Z283⟩,⟨Z1254,Z5065,Z1254,Z1254⟩,⟨(R u48 Z2050 48),(R (R Z6245 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3075,(R (R Z7117 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z405,Z4241,Z7826,Z405⟩,⟨(R u96 Z1452 96),Z5353,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7240 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u77 Z659 77),Z4679,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1648 96),Z5574,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),(R Z6807 u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3467,(R Z7375 u123 123),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3759,(R (R Z7616 u83 83) u123 123),(R Z166 u3 3)⟩,⟨Z1112,Z4922,Z1112,Z1112⟩,⟨Z1945,(R Z6035 u74 74),Z1945,Z1945⟩,⟨(R (R Z2783 u114 114) u117 117),Z7009,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z300,Z4011,(R Z7716 u123 123),Z300⟩,⟨Z1313,Z5189,Z1313,Z1313⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6354 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3134,Z7153,Z3134,Z3134⟩⟩,⟨⟨Z512,Z4335,Z512,Z512⟩,⟨(R Z1514 u85 85),Z5414,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2281 112),(R Z6554 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3337,(R (R (R Z7279 u74 74) u116 116) u119 119),Z3337,Z3337⟩⟩,⟨⟨(R Z723 u74 74),Z4735,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5669,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2432 112),Z6831,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3528,(R (R Z7505 u21 21) u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z188,Z3810,(R (R Z7647 u21 21) u85 85),Z188⟩,⟨Z1147,Z4959,Z1147,Z1147⟩,⟨Z1967,(R Z6102 u74 74),Z1967,Z1967⟩,⟨Z2864,(R Z7046 u74 74),Z2864,Z2864⟩⟩,⟨⟨Z335,Z4071,(R (R Z7755 u116 116) u119 119),Z335⟩,⟨(R Z1358 u74 74),Z5228,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2158,(R (R Z6425 u83 83) u116 116),Z2158,Z2158⟩,⟨Z3189,(R Z7185 u74 74),Z3189,Z3189⟩⟩,⟨⟨Z548,Z4445,Z548,Z548⟩,⟨(R u96 Z1559 96),Z5440,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u77 Z2330 77),(R Z6672 u116 116),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3392,(R Z7324 u83 83),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4768,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u115 (R u99 Z1801 99) 115),Z5778,(R u115 (R u99 Z1801 99) 115),(R u115 (R u99 Z1801 99) 115)⟩,⟨(R u112 Z2474 112),(R Z6867 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3613,(R Z7525 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R (R (R Z7570 u21 21) u83 83) u85 85),(R u65 Z20 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z4818,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1871,(R (R Z5907 u21 21) u85 85),Z1871,Z1871⟩,⟨(R (R Z2649 u50 50) u51 51),Z6931,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z255,Z3859,(R (R (R Z7675 u21 21) u85 85) u116 116),Z255⟩,⟨(R u32 Z1221 32),Z5042,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u99 Z2021 99),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R (R Z7095 u21 21) u83 83) u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z379,Z4149,(R (R Z7813 u119 119) u123 123),Z379⟩,⟨(R u32 Z1420 32),Z5311,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2208,(R (R (R Z6469 u21 21) u85 85) u116 116),Z2208,Z2208⟩,⟨(R (R Z3258 u119 119) u123 123),(R (R Z7224 u74 74) u83 83),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨(R Z614 u74 74),Z4623,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1606 96),Z5543,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),(R (R Z6762 u74 74) u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3439,(R Z7347 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3706,(R Z7596 u83 83),(R u65 Z125 65)⟩,⟨Z1014,Z4903,Z1014,Z1014⟩,⟨(R (R Z1922 u97 97) u117 117),Z5990,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2749,(R (R Z6975 u21 21) u85 85),Z2749,Z2749⟩⟩,⟨⟨Z288,Z3881,(R Z7695 u123 123),Z288⟩,⟨(R (R Z1280 u9 9) u57 57),Z5078,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2065 112),Z6254,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3099 u116 116) u123 123),Z7125,(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4259,Z7831,(R u77 (R u65 Z449 65) 77)⟩,⟨Z1463,Z5362,Z1463,Z1463⟩,⟨(R u48 Z2253 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3320,(R (R Z7251 u74 74) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u77 Z665 77),Z4697,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u96 Z1652 96),Z5584,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2404 48),(R Z6815 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3493,(R (R Z7393 u119 119) u123 123),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z175,Z3763,(R (R Z7633 u21 21) u85 85),Z175⟩,⟨Z1121,Z4929,Z1121,Z1121⟩,⟨Z1951,(R (R Z6054 u21 21) u85 85),Z1951,Z1951⟩,⟨Z2791,Z7015,Z2791,Z2791⟩⟩,⟨⟨Z309,Z4027,(R Z7722 u116 116),Z309⟩,⟨Z1327,Z5198,Z1327,Z1327⟩,⟨(R (R Z2130 u97 97) u121 121),Z6362,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7157,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z531,Z4383,Z531,Z531⟩,⟨(R u32 Z1531 32),Z5423,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2292,Z6612,Z2292,Z2292⟩,⟨Z3352,(R Z7291 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R Z746 u13 13),Z4742,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1751,Z5692,Z1751,Z1751⟩,⟨(R u112 Z2436 112),(R Z6846 u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3540,(R (R Z7509 u21 21) u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z192,Z3823,(R (R Z7651 u21 21) u85 85),Z192⟩,⟨(R Z1172 u21 21),Z4971,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1972,(R (R Z6121 u21 21) u85 85),Z1972,Z1972⟩,⟨(R (R Z2887 u116 116) u119 119),Z7054,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z346,Z4083,(R Z7768 u123 123),Z346⟩,⟨Z1369,Z5234,Z1369,Z1369⟩,⟨Z2167,(R (R Z6434 u83 83) u119 119),Z2167,Z2167⟩,⟨Z3193,(R Z7204 u74 74),Z3193,Z3193⟩⟩,⟨⟨Z559,Z4483,Z559,Z559⟩,⟨(R u32 Z1573 32),Z5473,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u77 Z2334 77),(R (R Z6694 u119 119) u123 123),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3397,(R (R Z7328 u83 83) u119 119),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4777,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5794,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u112 Z2478 112),(R Z6903 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3617,Z7539,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,(R (R (R (R Z7574 u21 21) u83 83) u85 85) u119 119),(R u65 Z28 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z4822,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1880,Z5956,Z1880,Z1880⟩,⟨(R u49 Z2682 49),Z6951,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,Z3863,(R (R Z7679 u21 21) u85 85),Z267⟩,⟨(R u96 Z1236 96),Z5046,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),(R Z6202 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3009,(R (R Z7108 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z385,Z4179,(R Z7817 u123 123),Z385⟩,⟨(R u32 Z1431 32),Z5330,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u99 Z2217 99),(R (R Z6473 u21 21) u85 85),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3264,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u77 Z646 77),Z4639,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1633 32),Z5555,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),Z6771,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3455,Z7357,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z158,Z3719,(R (R Z7608 u83 83) u119 119),Z158⟩,⟨(R Z1036 u83 83),Z4911,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1929,Z6004,Z1929,Z1929⟩,⟨(R Z2757 u50 50),(R (R Z6979 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z292,Z3973,Z7707,Z292⟩,⟨(R (R Z1302 u81 81) u121 121),Z5106,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2073 112),(R Z6272 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3105,Z7136,Z3105,Z3105⟩⟩,⟨⟨Z472,Z4297,(R Z7850 u119 119),Z472⟩,⟨(R (R Z1490 u13 13) u21 21),Z5378,(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨(R u48 Z2260 48),Z6505,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3324,(R Z7265 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u77 Z669 77),Z4717,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u96 Z1656 96),Z5597,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2408 48),(R (R Z6821 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3500,(R Z7491 u83 83),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z180,Z3769,(R (R Z7638 u21 21) u85 85),Z180⟩,⟨Z1138,Z4938,Z1138,Z1138⟩,⟨Z1956,Z6063,Z1956,Z1956⟩,⟨Z2807,(R Z7020 u123 123),Z2807,Z2807⟩⟩,⟨⟨(R Z322 u3 3),Z4039,(R Z7742 u116 116),(R Z322 u3 3)⟩,⟨Z1338,Z5208,Z1338,Z1338⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6394 u123 123),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3158,(R Z7170 u123 123),Z3158,Z3158⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4399,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z5432,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2309,Z6636,Z2309,Z2309⟩,⟨Z3361,Z7310,Z3361,Z3361⟩⟩,⟨⟨(R u77 Z761 77),Z4746,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R Z1760 u97 97),Z5697,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2457 48),(R Z6859 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3560,Z7514,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3830,(R (R (R Z7663 u21 21) u85 85) u119 119),(R u1 Z201 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4981,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1976,Z6130,Z1976,Z1976⟩,⟨Z2946,(R Z7064 u119 119),Z2946,Z2946⟩⟩,⟨⟨Z350,Z4097,Z7800,Z350⟩,⟨Z1376,Z5254,Z1376,Z1376⟩,⟨Z2179,(R (R Z6449 u21 21) u85 85),Z2179,Z2179⟩,⟨Z3205,(R (R Z7209 u74 74) u116 116),Z3205,Z3205⟩⟩,⟨⟨Z565,Z4503,Z565,Z565⟩,⟨(R u32 Z1577 32),Z5498,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,(R Z6725 u116 116),Z2338,Z2338⟩,⟨Z3415,(R (R Z7333 u21 21) u85 85),Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4784,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1839 u35 35),Z5816,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2482 112),(R Z6909 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3632,Z7543,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3677,(R Z7580 u83 83),(R u65 Z65 65)⟩,⟨Z992,Z4861,Z992,Z992⟩,⟨Z1894,(R Z5963 u74 74),Z1894,Z1894⟩,⟨(R u49 Z2693 49),(R Z6961 u83 83),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z272 u2 2),Z3870,(R (R (R (R Z7683 u21 21) u85 85) u119 119) u123 123),(R Z272 u2 2)⟩,⟨(R u96 Z1244 96),Z5058,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),(R Z6224 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7113 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z400,Z4207,(R Z7822 u116 116),Z400⟩,⟨(R u96 Z1445 96),Z5336,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u99 Z2230 99),(R (R (R Z6478 u21 21) u85 85) u119 119),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u77 Z653 77),Z4649,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1644 96),Z5563,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),Z6798,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3462,(R Z7371 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3739,(R (R Z7612 u83 83) u116 116),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1040 u83 83) u116 116),Z4918,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1937,(R Z6014 u119 119),Z1937,Z1937⟩,⟨Z2776,Z6984,Z2776,Z2776⟩⟩,⟨⟨Z296,Z3987,(R Z7712 u116 116),Z296⟩,⟨Z1307,Z5164,Z1307,Z1307⟩,⟨Z2083,(R Z6287 u123 123),Z2083,Z2083⟩,⟨(R Z3126 u57 57),Z7149,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4307,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u77 Z1504 77),Z5389,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2274 112),Z6516,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3328,(R Z7269 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R Z694 u13 13),Z4727,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5642,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2428 112),(R (R (R Z6825 u21 21) u85 85) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3506,(R Z7498 u83 83),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z184,Z3793,(R (R Z7642 u21 21) u85 85),Z184⟩,⟨(R Z1143 u85 85),Z4946,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1960,(R Z6078 u116 116),Z1960,Z1960⟩,⟨(R Z2813 u51 51),(R Z7037 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z329,Z4055,Z7747,Z329⟩,⟨(R Z1354 u74 74),Z5221,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2145,(R (R (R Z6404 u21 21) u83 83) u85 85),Z2145,Z2145⟩,⟨Z3177,(R Z7178 u74 74),Z3177,Z3177⟩⟩,⟨⟨Z542,Z4415,Z542,Z542⟩,⟨(R u96 Z1549 96),Z5436,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2326,(R (R Z6660 u116 116) u119 119),Z2326,Z2326⟩,⟨Z3380,Z7317,Z3380,Z3380⟩⟩,⟨⟨Z770,Z4754,Z770,Z770⟩,⟨(R u99 Z1796 99),Z5707,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u48 Z2463 48),(R Z6863 u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3589,(R Z7520 u123 123),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3847,(R (R (R Z7667 u21 21) u85 85) u116 116),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u32 Z1203 32),Z4994,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1993,Z6142,Z1993,Z1993⟩,⟨(R (R Z2970 u50 50) u57 57),Z7084,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z354,Z4111,(R (R Z7804 u116 116) u119 119),Z354⟩,⟨Z1398,Z5277,Z1398,Z1398⟩,⟨(R Z2186 u74 74),(R (R Z6454 u21 21) u85 85),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3210,(R (R Z7213 u74 74) u123 123),Z3210,Z3210⟩⟩,⟨⟨Z588,Z4575,Z588,Z588⟩,⟨(R u32 Z1582 32),Z5508,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2342,Z6740,Z2342,Z2342⟩,⟨Z3422,(R (R Z7338 u21 21) u85 85),Z3422,Z3422⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4794,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u99 Z1845 99),Z5851,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u112 Z2487 112),(R (R Z6915 u74 74) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3639,(R Z7548 u119 119),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3656,(R Z7563 u119 119),(R u1 Z14 1)⟩,⟨(R Z930 u81 81),Z4812,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1857,Z5870,Z1857,Z1857⟩,⟨Z2646,Z6924,Z2646,Z2646⟩⟩,⟨⟨Z247,Z3855,(R (R Z7672 u21 21) u85 85),Z247⟩,⟨(R u32 Z1216 32),Z5012,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u99 Z2010 99),(R (R Z6182 u74 74) u83 83),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7092,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z375,Z4131,(R Z7810 u123 123),Z375⟩,⟨(R (R Z1411 u83 83) u123 123),Z5299,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2193,(R (R Z6464 u21 21) u85 85),Z2193,Z2193⟩,⟨Z3234,(R (R Z7220 u74 74) u83 83),Z3234,Z3234⟩⟩,⟨⟨Z601,Z4609,Z601,Z601⟩,⟨(R u96 Z1603 96),Z5526,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3433,Z7343,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,(R (R Z7593 u83 83) u119 119),(R u65 Z115 65)⟩,⟨Z1005,Z4889,Z1005,Z1005⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z5981 u21 21) u85 85),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2743,(R (R Z6971 u21 21) u85 85),Z2743,Z2743⟩⟩,⟨⟨Z284,Z3877,Z7690,Z284⟩,⟨Z1255,Z5066,Z1255,Z1255⟩,⟨(R u112 Z2058 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3077,Z7118,Z3077,Z3077⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4243,(R Z7827 u119 119),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u96 Z1456 96),Z5357,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z6485 u21 21) u85 85) u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3317,(R Z7241 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u77 Z660 77),Z4681,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1649 96),Z5576,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,(R Z6808 u83 83),Z2401,Z2401⟩,⟨Z3488,Z7376,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z172,Z3760,(R (R (R Z7621 u83 83) u116 116) u123 123),Z172⟩,⟨Z1114,Z4923,Z1114,Z1114⟩,⟨Z1946,(R Z6036 u74 74),Z1946,Z1946⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7010 u116 116),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z302,Z4015,Z7717,Z302⟩,⟨Z1315,Z5191,Z1315,Z1315⟩,⟨Z2110,(R (R Z6355 u21 21) u85 85),Z2110,Z2110⟩,⟨Z3141,(R Z7154 u119 119),Z3141,Z3141⟩⟩,⟨⟨Z518,Z4367,Z518,Z518⟩,⟨Z1519,Z5416,Z1519,Z1519⟩,⟨(R u112 Z2285 112),Z6560,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3339,(R (R (R Z7281 u74 74) u116 116) u123 123),Z3339,Z3339⟩⟩,⟨⟨Z724,Z4736,Z724,Z724⟩,⟨(R (R Z1736 u2 2) u50 50),Z5671,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2433 112),Z6840,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3531,(R (R (R Z7506 u21 21) u85 85) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z189,Z3813,(R (R (R Z7648 u21 21) u85 85) u119 119),Z189⟩,⟨Z1148,Z4961,Z1148,Z1148⟩,⟨Z1968,Z6106,Z1968,Z1968⟩,⟨Z2865,(R (R Z7047 u74 74) u116 116),Z2865,Z2865⟩⟩,⟨⟨Z336,Z4073,(R (R Z7757 u116 116) u123 123),Z336⟩,⟨(R Z1359 u74 74),Z5229,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2162,(R (R Z6427 u83 83) u116 116),Z2162,Z2162⟩,⟨Z3190,(R (R Z7186 u74 74) u123 123),Z3190,Z3190⟩⟩,⟨⟨Z550,Z4457,Z550,Z550⟩,⟨(R u96 Z1560 96),Z5442,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2331 77),(R Z6676 u119 119),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3393,(R Z7325 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4769,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u115 (R u99 Z1808 99) 115),Z5785,(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,⟨(R u112 Z2475 112),Z6868,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3614,Z7528,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R (R (R Z7571 u21 21) u83 83) u85 85),(R u65 Z21 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z4819,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1873,Z5923,Z1873,Z1873⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6947 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z261,Z3860,(R (R (R (R Z7676 u21 21) u85 85) u116 116) u123 123),Z261⟩,⟨(R u96 Z1229 96),Z5043,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2027 u119 119),(R (R (R Z6188 u21 21) u74 74) u85 85),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2998 u114 114),(R Z7099 u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z380,Z4155,(R Z7814 u119 119),Z380⟩,⟨(R u32 Z1424 32),Z5312,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2211 u35 35),(R (R (R Z6470 u21 21) u85 85) u116 116),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R (R Z3259 u119 119) u123 123),(R (R (R Z7225 u74 74) u83 83) u123 123),(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨Z616,Z4627,Z616,Z616⟩,⟨(R u96 Z1607 96),Z5545,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2363 48),(R Z6763 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3451,(R Z7349 u119 119),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3708,(R Z7605 u83 83),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1015,Z4904,Z1015,Z1015⟩,⟨(R (R Z1923 u97 97) u117 117),Z5992,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2750,(R (R (R Z6976 u21 21) u85 85) u116 116),Z2750,Z2750⟩⟩,⟨⟨Z289,Z3882,Z7696,Z289⟩,⟨Z1281,Z5081,Z1281,Z1281⟩,⟨(R u112 Z2067 112),Z6261,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3100 u116 116) u123 123),Z7130,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4275,(R Z7832 u123 123),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1466,Z5374,Z1466,Z1466⟩,⟨(R u48 Z2254 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3321,(R (R Z7253 u74 74) u119 119),Z3321,Z3321⟩⟩,⟨⟨(R u77 Z666 77),Z4707,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u96 Z1653 96),Z5585,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2405 48),(R (R Z6816 u83 83) u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3495,(R Z7394 u119 119),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z176,Z3764,(R (R Z7635 u21 21) u85 85),Z176⟩,⟨Z1133,Z4931,Z1133,Z1133⟩,⟨Z1953,(R (R Z6056 u21 21) u85 85),Z1953,Z1953⟩,⟨Z2795,(R Z7016 u116 116),Z2795,Z2795⟩⟩,⟨⟨Z310,Z4033,(R (R Z7728 u119 119) u123 123),Z310⟩,⟨Z1329,Z5201,Z1329,Z1329⟩,⟨(R Z2131 u97 97),Z6374,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3155 u117 117),(R Z7160 u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4387,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z5428,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,Z6618,Z2295,Z2295⟩,⟨Z3355,(R (R Z7292 u74 74) u123 123),Z3355,Z3355⟩⟩,⟨⟨(R Z747 u13 13),Z4743,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1753,Z5693,Z1753,Z1753⟩,⟨(R u112 Z2437 112),Z6856,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3553,(R (R (R Z7510 u21 21) u85 85) u123 123),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z193,Z3827,(R (R Z7660 u21 21) u85 85),Z193⟩,⟨(R (R Z1195 u83 83) u85 85),Z4972,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1973,(R (R Z6122 u21 21) u85 85),Z1973,Z1973⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R Z7056 u21 21) u85 85),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z347,Z4087,(R Z7797 u116 116),Z347⟩,⟨Z1371,Z5235,Z1371,Z1371⟩,⟨Z2168,(R Z6440 u83 83),Z2168,Z2168⟩,⟨Z3194,(R Z7205 u74 74),Z3194,Z3194⟩⟩,⟨⟨Z560,Z4485,Z560,Z560⟩,⟨(R u32 Z1574 32),Z5480,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2335,(R Z6698 u119 119),Z2335,Z2335⟩,⟨Z3399,(R Z7329 u83 83),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4778,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,Z5801,Z1818,Z1818⟩,⟨(R u112 Z2479 112),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3618,(R Z7540 u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3672,(R (R (R Z7575 u21 21) u83 83) u85 85),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z989,Z4837,Z989,Z989⟩,⟨Z1881,Z5958,Z1881,Z1881⟩,⟨(R u49 Z2686 49),Z6952,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z268 u2 2),Z3866,(R (R (R Z7680 u21 21) u85 85) u123 123),(R Z268 u2 2)⟩,⟨(R u96 Z1238 96),Z5053,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),(R Z6206 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3018,(R (R Z7110 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z386,Z4187,(R (R Z7819 u116 116) u119 119),Z386⟩,⟨(R u32 Z1432 32),Z5332,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u99 Z2224 99),(R (R Z6474 u21 21) u85 85),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u77 Z650 77),Z4643,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u32 Z1640 32),Z5560,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2377 112),(R Z6793 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3456,(R Z7358 u119 119),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z159,Z3724,(R Z7609 u83 83),Z159⟩,⟨(R (R Z1037 u83 83) u116 116),Z4912,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z1930,(R Z6006 u116 116),Z1930,Z1930⟩,⟨(R Z2759 u50 50),(R (R (R Z6980 u21 21) u85 85) u123 123),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z293,Z3975,(R Z7708 u119 119),Z293⟩,⟨(R (R Z1304 u81 81) u121 121),Z5107,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2074 112),Z6276,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3108,Z7145,Z3108,Z3108⟩⟩,⟨⟨Z475,Z4299,(R (R Z7851 u119 119) u123 123),Z475⟩,⟨(R u77 Z1498 77),Z5379,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2261 48),Z6506,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3325,(R (R Z7266 u74 74) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u77 Z670 77),Z4719,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u96 Z1657 96),Z5624,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2409 48),(R (R Z6822 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3501,(R Z7493 u83 83),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z181,Z3771,(R (R (R Z7639 u21 21) u85 85) u119 119),Z181⟩,⟨Z1139,Z4940,Z1139,Z1139⟩,⟨Z1957,Z6064,Z1957,Z1957⟩,⟨(R Z2808 u51 51),Z7021,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R Z323 u3 3),Z4043,Z7743,(R Z323 u3 3)⟩,⟨Z1342,Z5209,Z1342,Z1342⟩,⟨Z2136,(R (R (R Z6401 u21 21) u83 83) u85 85),Z2136,Z2136⟩,⟨Z3163,(R Z7174 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4407,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z5433,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,Z6644,Z2312,Z2312⟩,⟨Z3372,Z7312,Z3372,Z3372⟩⟩,⟨⟨(R u77 Z762 77),Z4750,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R (R Z1761 u97 97) u114 114),Z5702,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2458 48),Z6860,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3561,Z7515,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3831,(R (R Z7664 u21 21) u85 85),(R u1 Z207 1)⟩,⟨(R (R Z1199 u83 83) u119 119),Z4984,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z1977,Z6132,Z1977,Z1977⟩,⟨Z2958,Z7065,Z2958,Z2958⟩⟩,⟨⟨Z351,Z4105,(R Z7801 u123 123),Z351⟩,⟨Z1378,Z5255,Z1378,Z1378⟩,⟨Z2183,(R (R Z6450 u21 21) u85 85),Z2183,Z2183⟩,⟨Z3206,(R Z7210 u74 74),Z3206,Z3206⟩⟩,⟨⟨Z567,Z4511,Z567,Z567⟩,⟨(R u32 Z1578 32),Z5503,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u77 Z2339 77),Z6728,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3417,(R (R Z7335 u21 21) u85 85),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4785,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1840 u35 35),Z5834,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u112 Z2483 112),(R Z6910 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3633,(R Z7544 u123 123),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3683,(R Z7581 u83 83),(R u65 Z67 65)⟩,⟨Z993,Z4862,Z993,Z993⟩,⟨Z1896,(R Z5964 u74 74),Z1896,Z1896⟩,⟨(R u49 Z2698 49),(R Z6963 u83 83),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z276,Z3872,(R (R (R Z7684 u21 21) u85 85) u119 119),Z276⟩,⟨(R u96 Z1245 96),Z5060,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),(R (R Z6226 u74 74) u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3052,(R (R (R Z7114 u21 21) u85 85) u119 119),Z3052,Z3052⟩⟩,⟨⟨Z401,Z4227,(R Z7823 u119 119),Z401⟩,⟨(R u96 Z1446 96),Z5337,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u99 Z2233 99),(R (R (R Z6480 u21 21) u85 85) u119 119),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u77 Z654 77),Z4661,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1645 96),Z5565,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),Z6799,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3463,Z7372,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3741,(R Z7613 u83 83),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1041 u116 116),Z4919,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1941,Z6020,Z1941,Z1941⟩,⟨Z2780,Z6985,Z2780,Z2780⟩⟩,⟨⟨Z297,Z3991,Z7713,Z297⟩,⟨Z1309,Z5177,Z1309,Z1309⟩,⟨Z2084,(R Z6288 u123 123),Z2084,Z2084⟩,⟨(R Z3127 u57 57),(R Z7150 u123 123),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z482 u9 9),Z4311,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1505,Z5393,Z1505,Z1505⟩,⟨(R u112 Z2275 112),Z6524,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3331,(R (R Z7270 u74 74) u123 123),Z3331,Z3331⟩⟩,⟨⟨(R Z695 u13 13),Z4731,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5649,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2429 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3512,(R (R Z7501 u21 21) u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z185,Z3794,(R (R Z7644 u21 21) u85 85),Z185⟩,⟨(R Z1144 u85 85),Z4953,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1962,(R Z6080 u116 116),Z1962,Z1962⟩,⟨Z2840,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z330,Z4057,(R Z7750 u119 119),Z330⟩,⟨Z1355,Z5223,Z1355,Z1355⟩,⟨Z2146,(R Z6410 u83 83),Z2146,Z2146⟩,⟨Z3181,(R Z7180 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z543,Z4419,Z543,Z543⟩,⟨(R u96 Z1556 96),Z5437,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,(R Z6664 u116 116),Z2327,Z2327⟩,⟨Z3384,(R Z7318 u123 123),Z3384,Z3384⟩⟩,⟨⟨Z775,Z4758,Z775,Z775⟩,⟨(R u115 (R u99 Z1797 99) 115),Z5724,(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,⟨(R u48 Z2471 48),Z6864,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3594,Z7521,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3848,(R (R Z7668 u21 21) u85 85),(R u65 Z227 65)⟩,⟨(R u32 Z1206 32),Z4996,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1998 u35 35),(R Z6146 u116 116),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7087,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z356,Z4113,(R Z7805 u116 116),Z356⟩,⟨(R Z1407 u83 83),Z5284,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R Z2187 u74 74),(R (R Z6456 u21 21) u85 85),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3211,(R Z7214 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z590,Z4577,Z590,Z590⟩,⟨(R u96 Z1599 96),Z5514,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2348,Z6741,Z2348,Z2348⟩,⟨Z3424,(R (R (R Z7339 u21 21) u85 85) u119 119),Z3424,Z3424⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4798,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u99 Z1846 99),Z5859,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u49 Z2500 49),(R Z6916 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3641,Z7549,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3660,(R (R (R Z7567 u21 21) u83 83) u85 85),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R (R Z931 u81 81) u114 114),Z4816,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1859,Z5871,Z1859,Z1859⟩,⟨Z2647,Z6929,Z2647,Z2647⟩⟩,⟨⟨Z249,Z3856,(R (R (R Z7673 u21 21) u85 85) u116 116),Z249⟩,⟨(R u32 Z1218 32),Z5020,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u99 Z2014 99),(R (R Z6184 u74 74) u83 83),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7093 u123 123),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z377,Z4135,Z7811,Z377⟩,⟨(R (R Z1412 u83 83) u123 123),Z5302,(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨Z2199,(R (R Z6465 u21 21) u85 85),Z2199,Z2199⟩,⟨Z3235,(R (R (R Z7221 u74 74) u83 83) u116 116),Z3235,Z3235⟩⟩,⟨⟨(R Z612 u74 74),Z4611,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1604 96),Z5529,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),(R Z6756 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3434,Z7345,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R Z7594 u83 83),(R u65 Z116 65)⟩,⟨Z1008,Z4900,Z1008,Z1008⟩,⟨(R Z1919 u97 97),(R (R Z5982 u21 21) u85 85),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2744,(R (R Z6972 u21 21) u85 85),Z2744,Z2744⟩⟩,⟨⟨Z286,Z3878,(R Z7691 u116 116),Z286⟩,⟨(R (R Z1278 u9 9) u57 57),Z5069,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2061 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3078,Z7120,Z3078,Z3078⟩⟩,⟨⟨(R u65 Z446 65),Z4249,(R (R Z7828 u119 119) u123 123),(R u65 Z446 65)⟩,⟨(R u96 Z1457 96),Z5359,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z6486 u21 21) u85 85) u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3318,(R Z7247 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u77 Z663 77),Z4683,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u96 Z1650 96),Z5581,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2402 48),(R Z6810 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3489,(R Z7379 u119 119),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z173,Z3761,(R (R Z7623 u83 83) u119 119),Z173⟩,⟨(R Z1116 u21 21),Z4924,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1948,Z6040,Z1948,Z1948⟩,⟨(R Z2786 u114 114),Z7013,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z303,Z4019,(R (R Z7719 u116 116) u119 119),Z303⟩,⟨Z1316,Z5194,Z1316,Z1316⟩,⟨Z2113,(R (R Z6356 u21 21) u85 85),Z2113,Z2113⟩,⟨Z3147,Z7155,Z3147,Z3147⟩⟩,⟨⟨Z519,Z4371,Z519,Z519⟩,⟨(R u32 Z1520 32),Z5418,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z6602,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3341,(R (R Z7282 u74 74) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z741,Z4737,Z741,Z741⟩,⟨(R (R Z1737 u2 2) u50 50),Z5679,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2434 112),(R Z6842 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3533,(R (R Z7507 u21 21) u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z190,Z3820,(R (R Z7649 u21 21) u85 85),Z190⟩,⟨Z1165,Z4965,Z1165,Z1165⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,⟨Z2866,(R Z7050 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z341,Z4075,(R Z7758 u116 116),Z341⟩,⟨Z1360,Z5230,Z1360,Z1360⟩,⟨Z2164,(R (R Z6428 u83 83) u116 116),Z2164,Z2164⟩,⟨Z3191,(R (R Z7202 u74 74) u83 83),Z3191,Z3191⟩⟩,⟨⟨Z555,Z4459,Z555,Z555⟩,⟨(R u96 Z1561 96),Z5453,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2332,Z6680,Z2332,Z2332⟩,⟨Z3394,(R (R Z7326 u83 83) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4774,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u115 (R u99 Z1810 99) 115),Z5787,(R u115 (R u99 Z1810 99) 115),(R u115 (R u99 Z1810 99) 115)⟩,⟨(R u112 Z2476 112),(R (R Z6872 u116 116) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3615,(R Z7529 u123 123),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,(R (R (R (R Z7572 u21 21) u83 83) u85 85) u116 116),(R u65 Z24 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z4820,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1874,Z5934,Z1874,Z1874⟩,⟨(R (R Z2651 u50 50) u51 51),Z6948,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z262,Z3861,(R (R (R Z7677 u21 21) u85 85) u116 116),Z262⟩,⟨(R u96 Z1232 96),Z5044,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,(R Z6190 u74 74),Z2030,Z2030⟩,⟨Z3005,(R Z7100 u83 83),Z3005,Z3005⟩⟩,⟨⟨Z382,Z4165,(R Z7815 u123 123),Z382⟩,⟨(R u32 Z1426 32),Z5314,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2212,(R (R (R Z6471 u21 21) u85 85) u116 116),Z2212,Z2212⟩,⟨(R Z3260 u123 123),(R (R (R Z7227 u21 21) u74 74) u85 85),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z617 u74 74),Z4635,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1608 96),Z5547,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),(R (R Z6767 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3452,Z7354,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3710,(R (R Z7606 u83 83) u116 116),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1027,Z4906,Z1027,Z1027⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,⟨Z2754,(R (R Z6977 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨Z290,Z3884,Z7705,Z290⟩,⟨Z1292,Z5089,Z1292,Z1292⟩,⟨(R u112 Z2070 112),Z6262,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3101 u123 123),(R Z7131 u116 116),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R u65 Z452 65),Z4279,(R (R Z7839 u116 116) u119 119),(R u65 Z452 65)⟩,⟨Z1479,Z5375,Z1479,Z1479⟩,⟨(R u48 Z2255 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3322,(R (R Z7255 u74 74) u123 123),Z3322,Z3322⟩⟩,⟨⟨(R u77 Z667 77),Z4711,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u96 Z1654 96),Z5586,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2406 48),(R (R Z6818 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3496,(R (R (R Z7489 u21 21) u83 83) u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z177,Z3765,(R (R Z7636 u21 21) u85 85),Z177⟩,⟨Z1134,Z4933,Z1134,Z1134⟩,⟨Z1954,Z6060,Z1954,Z1954⟩,⟨Z2796,Z7017,Z2796,Z2796⟩⟩,⟨⟨Z314,Z4035,(R Z7729 u119 119),Z314⟩,⟨Z1333,Z5202,Z1333,Z1333⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6378 u116 116),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7161 u116 116) u123 123),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4391,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5430,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2306,(R Z6622 u123 123),Z2306,Z2306⟩,⟨Z3357,(R (R Z7308 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨(R Z748 u13 13),Z4744,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1756,Z5694,Z1756,Z1756⟩,⟨Z2453,(R Z6857 u116 116),Z2453,Z2453⟩,⟨Z3555,(R (R Z7511 u21 21) u85 85),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z194,Z3828,(R (R (R Z7661 u21 21) u85 85) u116 116),Z194⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4973,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z1974,(R (R Z6124 u21 21) u85 85),Z1974,Z1974⟩,⟨(R (R Z2891 u116 116) u119 119),Z7060,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z348,Z4091,Z7798,Z348⟩,⟨Z1374,Z5240,Z1374,Z1374⟩,⟨Z2170,(R (R Z6444 u83 83) u123 123),Z2170,Z2170⟩,⟨Z3201,(R Z7207 u74 74),Z3201,Z3201⟩⟩,⟨⟨Z562,Z4499,Z562,Z562⟩,⟨(R u32 Z1575 32),Z5493,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u77 Z2336 77),(R (R Z6719 u21 21) u85 85),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3412,(R (R Z7330 u83 83) u123 123),Z3412,Z3412⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4779,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1834,Z5813,Z1834,Z1834⟩,⟨(R u112 Z2480 112),(R Z6906 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3619,Z7541,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3674,(R (R (R (R Z7576 u21 21) u83 83) u85 85) u123 123),(R u65 Z62 65)⟩,⟨Z990,Z4848,Z990,Z990⟩,⟨Z1886,Z5960,Z1886,Z1886⟩,⟨(R u49 Z2687 49),Z6956,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z269 u2 2),Z3868,(R (R Z7681 u21 21) u85 85),(R Z269 u2 2)⟩,⟨(R u96 Z1241 96),Z5055,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),(R Z6216 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7111 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z389,Z4199,(R Z7820 u116 116),Z389⟩,⟨(R u96 Z1440 96),Z5333,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u99 Z2226 99),(R (R Z6476 u21 21) u85 85),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u77 Z651 77),Z4645,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u32 Z1642 32),Z5561,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),(R (R Z6794 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3458,Z7361,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z160,Z3733,(R (R Z7610 u83 83) u123 123),Z160⟩,⟨(R (R Z1038 u83 83) u116 116),Z4915,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z1931,(R Z6008 u116 116),Z1931,Z1931⟩,⟨Z2774,(R (R Z6981 u21 21) u85 85),Z2774,Z2774⟩⟩,⟨⟨Z294,Z3979,(R Z7710 u123 123),Z294⟩,⟨(R (R Z1305 u81 81) u121 121),Z5126,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2076 112),Z6284,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3115,(R Z7146 u116 116),Z3115,Z3115⟩⟩,⟨⟨Z478,Z4301,Z478,Z478⟩,⟨Z1499,Z5380,Z1499,Z1499⟩,⟨(R u112 Z2269 112),Z6507,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3326,(R Z7267 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z671,Z4721,Z671,Z671⟩,⟨(R u96 Z1658 96),Z5637,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3503,(R Z7494 u83 83),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z182,Z3773,(R (R Z7640 u21 21) u85 85),Z182⟩,⟨Z1140,Z4942,Z1140,Z1140⟩,⟨Z1958,Z6070,Z1958,Z1958⟩,⟨(R Z2809 u51 51),(R (R Z7025 u116 116) u123 123),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R Z325 u3 3),Z4047,(R Z7744 u119 119),(R Z325 u3 3)⟩,⟨Z1348,Z5213,Z1348,Z1348⟩,⟨Z2138,(R (R (R Z6402 u21 21) u83 83) u85 85),Z2138,Z2138⟩,⟨Z3165,(R (R Z7175 u74 74) u83 83),Z3165,Z3165⟩⟩,⟨⟨Z539,Z4409,Z539,Z539⟩,⟨(R u96 Z1547 96),Z5434,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2318 u13 13),(R Z6656 u116 116),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3373,(R Z7314 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u77 Z763 77),Z4751,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R (R Z1762 u97 97) u114 114),Z5704,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u48 Z2459 48),(R Z6861 u123 123),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3564,(R Z7516 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z218 u13 13) u21 21),Z3842,(R (R (R Z7665 u21 21) u85 85) u123 123),(R (R Z218 u13 13) u21 21)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4985,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z1980,Z6137,Z1980,Z1980⟩,⟨Z2959,(R Z7066 u123 123),Z2959,Z2959⟩⟩,⟨⟨Z352,Z4107,Z7802,Z352⟩,⟨Z1380,Z5257,Z1380,Z1380⟩,⟨(R Z2184 u74 74),(R (R Z6452 u21 21) u85 85),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3207,(R (R Z7211 u74 74) u119 119),Z3207,Z3207⟩⟩,⟨⟨Z568,Z4541,Z568,Z568⟩,⟨(R u32 Z1580 32),Z5505,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2340 77),(R (R Z6736 u21 21) u85 85),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3418,(R (R Z7336 u21 21) u85 85),Z3418,Z3418⟩⟩,⟨⟨Z883,Z4789,Z883,Z883⟩,⟨(R Z1843 u35 35),Z5842,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u112 Z2484 112),(R (R Z6911 u74 74) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3635,Z7545,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3684,(R Z7589 u83 83),(R u65 Z68 65)⟩,⟨Z996,Z4868,Z996,Z996⟩,⟨Z1897,Z5966,Z1897,Z1897⟩,⟨Z2734,(R Z6964 u83 83),Z2734,Z2734⟩⟩,⟨⟨Z277,Z3873,(R (R (R Z7685 u21 21) u85 85) u123 123),Z277⟩,⟨(R u96 Z1247 96),Z5063,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),Z6238,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3054,(R (R Z7115 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨Z403,Z4231,Z7824,Z403⟩,⟨(R u96 Z1450 96),Z5339,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2238 u123 123),(R (R Z6481 u21 21) u85 85),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u77 Z657 77),Z4663,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1646 96),Z5570,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),(R Z6802 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3464,(R Z7373 u119 119),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3756,(R (R Z7614 u83 83) u119 119),(R (R Z164 u2 2) u3 3)⟩,⟨Z1095,Z4920,Z1095,Z1095⟩,⟨Z1942,(R Z6024 u123 123),Z1942,Z1942⟩,⟨(R (R Z2781 u114 114) u117 117),Z6989,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z298,Z3995,(R Z7714 u119 119),Z298⟩,⟨Z1310,Z5178,Z1310,Z1310⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6350 u83 83),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z3130 u57 57),Z7151,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4315,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u77 Z1508 77),Z5407,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2279 112),Z6538,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3333,(R Z7271 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z697,Z4733,Z697,Z697⟩,⟨Z1712,Z5651,Z1712,Z1712⟩,⟨(R u112 Z2430 112),(R (R (R Z6827 u21 21) u85 85) u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3515,(R (R Z7502 u21 21) u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z186,Z3799,(R (R Z7645 u21 21) u85 85),Z186⟩,⟨(R Z1145 u85 85),Z4956,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1963,Z6084,Z1963,Z1963⟩,⟨Z2841,(R Z7042 u74 74),Z2841,Z2841⟩⟩,⟨⟨Z332,Z4059,(R Z7752 u123 123),Z332⟩,⟨(R Z1356 u74 74),Z5225,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2151,(R Z6418 u83 83),Z2151,Z2151⟩,⟨Z3182,(R (R Z7182 u74 74) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z544,Z4429,Z544,Z544⟩,⟨(R u96 Z1557 96),Z5438,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2328 77),(R (R Z6666 u116 116) u123 123),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3385,(R (R (R Z7320 u21 21) u83 83) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z777,Z4760,Z777,Z777⟩,⟨(R u99 Z1798 99),Z5749,(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R u112 Z2472 112),(R Z6865 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3595,Z7523,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3849,(R (R (R Z7669 u21 21) u85 85) u119 119),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u32 Z1209 32),Z4998,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1999 u35 35),(R Z6162 u123 123),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2984,Z7088,Z2984,Z2984⟩⟩,⟨⟨Z357,Z4115,(R (R Z7806 u116 116) u123 123),Z357⟩,⟨(R (R Z1408 u83 83) u123 123),Z5287,(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨(R Z2188 u74 74),(R (R Z6461 u21 21) u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3222,(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),Z3222,Z3222⟩⟩,⟨⟨Z591,Z4579,Z591,Z591⟩,⟨(R u96 Z1600 96),Z5520,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),(R Z6748 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3427,(R (R Z7340 u21 21) u85 85),Z3427,Z3427⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4799,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u99 Z1848 99),Z5861,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u49 Z2501 49),(R Z6919 u83 83),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3652,(R Z7554 u116 116),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R (R (R Z7568 u21 21) u83 83) u85 85),(R u65 Z19 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z4817,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R Z1870 u116 116),Z5872,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2648,(R Z6930 u123 123),Z2648,Z2648⟩⟩,⟨⟨Z251,Z3857,(R (R (R (R Z7674 u21 21) u85 85) u116 116) u119 119),Z251⟩,⟨(R u32 Z1219 32),Z5028,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 Z2016 99),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7094,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z378,Z4139,(R Z7812 u119 119),Z378⟩,⟨(R u32 Z1419 32),Z5309,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2205,(R (R Z6466 u21 21) u85 85),Z2205,Z2205⟩,⟨Z3236,(R (R (R Z7223 u74 74) u83 83) u119 119),Z3236,Z3236⟩⟩,⟨⟨(R Z613 u74 74),Z4619,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1605 96),Z5531,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),(R (R Z6758 u74 74) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3436,Z7346,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3704,(R (R Z7595 u83 83) u123 123),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1009,Z4902,Z1009,Z1009⟩,⟨(R (R Z1920 u97 97) u117 117),Z5988,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2748,(R (R Z6974 u21 21) u85 85),Z2748,Z2748⟩⟩,⟨⟨Z287,Z3880,(R Z7693 u119 119),Z287⟩,⟨(R (R Z1279 u9 9) u57 57),Z5072,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2064 112),Z6252,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3094,(R Z7122 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),Z4255,(R Z7829 u119 119),(R u65 Z447 65)⟩,⟨(R u96 Z1458 96),Z5360,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z6488 u21 21) u85 85) u123 123),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3319,(R Z7250 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u77 Z664 77),Z4691,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1651 96),Z5583,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2403 48),(R Z6811 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3491,(R (R Z7386 u116 116) u123 123),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z174,Z3762,(R (R Z7629 u83 83) u119 119),Z174⟩,⟨(R Z1119 u21 21),Z4927,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1950,(R (R Z6053 u21 21) u85 85),Z1950,Z1950⟩,⟨Z2790,(R Z7014 u123 123),Z2790,Z2790⟩⟩,⟨⟨Z308,Z4023,(R (R Z7721 u116 116) u123 123),Z308⟩,⟨Z1317,Z5196,Z1317,Z1317⟩,⟨Z2122,Z6361,Z2122,Z2122⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7156 u123 123),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z522,Z4375,Z522,Z522⟩,⟨(R u32 Z1521 32),Z5422,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z6610,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3351,(R (R Z7289 u74 74) u119 119),Z3351,Z3351⟩⟩,⟨⟨(R Z745 u13 13),Z4741,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1749,Z5686,Z1749,Z1749⟩,⟨(R u112 Z2435 112),(R Z6844 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3536,(R (R (R Z7508 u21 21) u85 85) u119 119),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z191,Z3821,(R (R (R Z7650 u21 21) u85 85) u123 123),Z191⟩,⟨Z1167,Z4969,Z1167,Z1167⟩,⟨Z1971,(R Z6118 u83 83),Z1971,Z1971⟩,⟨Z2882,(R (R Z7051 u74 74) u123 123),Z2882,Z2882⟩⟩,⟨⟨Z344,Z4081,(R Z7763 u119 119),Z344⟩,⟨Z1362,Z5231,Z1362,Z1362⟩,⟨Z2165,(R Z6432 u83 83),Z2165,Z2165⟩,⟨Z3192,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z557,Z4467,Z557,Z557⟩,⟨Z1572,Z5469,Z1572,Z1572⟩,⟨Z2333,(R Z6684 u123 123),Z2333,Z2333⟩,⟨Z3395,(R Z7327 u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4775,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u115 (R u99 Z1811 99) 115),Z5792,(R u115 (R u99 Z1811 99) 115),(R u115 (R u99 Z1811 99) 115)⟩,⟨(R u112 Z2477 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3616,Z7530,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R (R (R Z7573 u21 21) u83 83) u85 85),(R u65 Z25 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4821,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1879,Z5954,Z1879,Z1879⟩,⟨(R (R Z2652 u50 50) u51 51),Z6949,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z263,Z3862,(R (R (R Z7678 u21 21) u85 85) u119 119),Z263⟩,⟨(R u96 Z1235 96),Z5045,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),(R Z6192 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3006,(R (R Z7107 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z383,Z4177,Z7816,Z383⟩,⟨(R u32 Z1430 32),Z5323,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2214 u35 35),(R (R (R Z6472 u21 21) u85 85) u116 116),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R (R Z3262 u119 119) u123 123),(R (R (R Z7228 u21 21) u74 74) u85 85),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨(R u77 Z645 77),Z4637,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1629 32),Z5548,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),Z6769,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3454,(R Z7356 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R Z7607 u83 83),Z141⟩,⟨Z1029,Z4908,Z1029,Z1029⟩,⟨Z1925,Z6002,Z1925,Z1925⟩,⟨(R Z2755 u50 50),(R (R (R Z6978 u21 21) u85 85) u119 119),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z291,Z3885,(R Z7706 u116 116),Z291⟩,⟨(R Z1301 u81 81),Z5101,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2071 112),(R Z6270 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3103 u116 116) u123 123),(R Z7133 u119 119),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨Z471,Z4283,(R Z7845 u119 119),Z471⟩,⟨(R Z1489 u13 13),Z5377,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2259 48),Z6502,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3323,(R Z7256 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u77 Z668 77),Z4715,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u96 Z1655 96),Z5592,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2407 48),(R (R Z6819 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3498,(R Z7490 u83 83),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z178,Z3767,(R (R (R Z7637 u21 21) u85 85) u116 116),Z178⟩,⟨Z1137,Z4936,Z1137,Z1137⟩,⟨Z1955,Z6062,Z1955,Z1955⟩,⟨Z2797,(R Z7018 u119 119),Z2797,Z2797⟩⟩,⟨⟨Z320,Z4037,Z7741,Z320⟩,⟨Z1335,Z5207,Z1335,Z1335⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6386 u119 119),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7169 u119 119),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z535 u9 9),Z4395,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1534 32),Z5431,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2307,Z6634,Z2307,Z2307⟩,⟨Z3359,Z7309,Z3359,Z3359⟩⟩,⟨⟨Z749,Z4745,Z749,Z749⟩,⟨(R (R Z1759 u97 97) u114 114),Z5695,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2456 48),Z6858,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3559,Z7512,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3829,(R (R Z7662 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4979,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z1975,Z6126,Z1975,Z1975⟩,⟨(R Z2892 u116 116),(R Z7062 u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z349,Z4095,(R Z7799 u119 119),Z349⟩,⟨Z1375,Z5241,Z1375,Z1375⟩,⟨Z2176,(R Z6446 u83 83),Z2176,Z2176⟩,⟨Z3202,(R Z7208 u74 74),Z3202,Z3202⟩⟩,⟨⟨Z564,Z4501,Z564,Z564⟩,⟨(R u32 Z1576 32),Z5494,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u77 Z2337 77),Z6724,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3413,(R (R Z7332 u21 21) u85 85),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4783,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,Z5815,Z1837,Z1837⟩,⟨(R u112 Z2481 112),(R Z6907 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3620,(R Z7542 u119 119),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3675,(R (R (R Z7577 u21 21) u83 83) u85 85),(R u65 Z64 65)⟩,⟨Z991,Z4860,Z991,Z991⟩,⟨Z1891,(R Z5962 u74 74),Z1891,Z1891⟩,⟨(R u49 Z2692 49),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z270 u2 2),Z3869,(R (R (R Z7682 u21 21) u85 85) u119 119),(R Z270 u2 2)⟩,⟨(R u96 Z1242 96),Z5056,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),(R (R Z6218 u74 74) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7112 u21 21) u85 85) u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z392,Z4205,(R (R Z7821 u116 116) u123 123),Z392⟩,⟨(R u96 Z1444 96),Z5334,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2228,(R (R (R Z6477 u21 21) u85 85) u119 119),Z2228,Z2228⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u77 Z652 77),Z4647,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1643 96),Z5562,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),Z6796,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3460,Z7370,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z161,Z3735,(R Z7611 u83 83),Z161⟩,⟨(R (R Z1039 u83 83) u116 116),Z4916,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1934,Z6012,Z1934,Z1934⟩,⟨Z2775,Z6982,Z2775,Z2775⟩⟩,⟨⟨Z295,Z3983,Z7711,Z295⟩,⟨(R (R Z1306 u81 81) u121 121),Z5137,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2079,(R Z6285 u123 123),Z2079,Z2079⟩,⟨Z3121,(R Z7148 u119 119),Z3121,Z3121⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4303,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u77 Z1502 77),Z5381,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2273 112),(R Z6512 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3327,(R (R Z7268 u74 74) u119 119),Z3327,Z3327⟩⟩,⟨⟨(R Z692 u13 13),Z4723,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5638,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2411 48),(R (R Z6824 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3505,(R (R Z7497 u83 83) u119 119),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z183,Z3774,(R (R (R Z7641 u21 21) u85 85) u123 123),Z183⟩,⟨(R Z1142 u85 85),Z4945,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1959,Z6076,Z1959,Z1959⟩,⟨(R Z2810 u51 51),(R (R Z7032 u119 119) u123 123),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z326 u3 3),Z4049,(R Z7746 u123 123),(R Z326 u3 3)⟩,⟨Z1351,Z5214,Z1351,Z1351⟩,⟨Z2144,(R (R (R Z6403 u21 21) u83 83) u85 85),Z2144,Z2144⟩,⟨Z3176,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z541,Z4411,Z541,Z541⟩,⟨(R u96 Z1548 96),Z5435,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2319 u13 13),(R (R Z6658 u116 116) u119 119),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3375,(R Z7316 u119 119),Z3375,Z3375⟩⟩,⟨⟨(R u77 Z765 77),Z4752,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R Z1763 u97 97) u114 114),Z5706,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u48 Z2461 48),Z6862,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3566,(R Z7518 u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3843,(R (R Z7666 u21 21) u85 85),(R u65 Z221 65)⟩,⟨Z1201,Z4992,Z1201,Z1201⟩,⟨Z1991,Z6139,Z1991,Z1991⟩,⟨Z2962,(R (R Z7083 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z353,Z4109,(R Z7803 u116 116),Z353⟩,⟨Z1389,Z5269,Z1389,Z1389⟩,⟨(R Z2185 u74 74),(R (R Z6453 u21 21) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3208,(R Z7212 u74 74),Z3208,Z3208⟩⟩,⟨⟨Z579,Z4561,Z579,Z579⟩,⟨(R u32 Z1581 32),Z5507,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u77 Z2341 77),Z6738,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3420,(R (R (R Z7337 u21 21) u85 85) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z894,Z4792,Z894,Z894⟩,⟨Z1844,Z5849,Z1844,Z1844⟩,⟨(R u112 Z2485 112),(R Z6914 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3637,(R Z7546 u116 116),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3697,(R Z7590 u83 83),(R u65 Z71 65)⟩,⟨Z998,Z4875,Z998,Z998⟩,⟨Z1899,Z5974,Z1899,Z1899⟩,⟨Z2737,(R (R Z6967 u83 83) u119 119),Z2737,Z2737⟩⟩,⟨⟨Z281,Z3874,(R (R Z7686 u21 21) u85 85),Z281⟩,⟨Z1250,Z5064,Z1250,Z1250⟩,⟨(R u48 Z2048 48),(R Z6244 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3073,(R (R (R Z7116 u21 21) u85 85) u123 123),Z3073,Z3073⟩⟩,⟨⟨Z404,Z4239,(R Z7825 u123 123),Z404⟩,⟨(R u96 Z1451 96),Z5342,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,(R (R Z6482 u21 21) u85 85),Z2242,Z2242⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u77 Z658 77),Z4671,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1647 96),Z5573,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z6806 u21 21) u83 83) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3465,Z7374,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3758,(R Z7615 u83 83),(R (R Z165 u2 2) u3 3)⟩,⟨Z1107,Z4921,Z1107,Z1107⟩,⟨Z1943,(R Z6034 u74 74),Z1943,Z1943⟩,⟨(R (R Z2782 u114 114) u117 117),Z6991,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z299,Z3999,Z7715,Z299⟩,⟨Z1312,Z5182,Z1312,Z1312⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6353 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z3131 u57 57),(R Z7152 u116 116),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4319,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u77 Z1511 77),Z5409,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u112 Z2280 112),Z6552,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3335,(R (R Z7272 u74 74) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u77 Z706 77),Z4734,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1723,Z5668,Z1723,Z1723⟩,⟨(R u112 Z2431 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3527,(R (R Z7504 u21 21) u85 85),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z187,Z3800,(R (R (R Z7646 u21 21) u85 85) u116 116),Z187⟩,⟨(R Z1146 u85 85),Z4957,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1966,Z6092,Z1966,Z1966⟩,⟨Z2861,(R Z7045 u74 74),Z2861,Z2861⟩⟩,⟨⟨Z334,Z4067,Z7753,Z334⟩,⟨(R Z1357 u74 74),Z5227,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2156,(R Z6422 u83 83),Z2156,Z2156⟩,⟨Z3184,(R (R Z7184 u74 74) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z545,Z4443,Z545,Z545⟩,⟨(R u96 Z1558 96),Z5439,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2329,(R (R Z6668 u116 116) u123 123),Z2329,Z2329⟩,⟨Z3388,(R Z7322 u83 83),Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4767,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u115 (R u99 Z1799 99) 115),Z5760,(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,⟨(R u112 Z2473 112),Z6866,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3596,Z7524,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3852,(R (R Z7670 u21 21) u85 85),(R u65 Z233 65)⟩,⟨(R u32 Z1210 32),Z4999,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u99 Z2004 99),(R Z6172 u74 74),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2988,(R Z7089 u116 116),Z2988,Z2988⟩⟩,⟨⟨Z359,Z4117,(R Z7807 u116 116),Z359⟩,⟨(R Z1409 u123 123),Z5297,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2189,(R (R Z6462 u21 21) u85 85),Z2189,Z2189⟩,⟨Z3223,(R (R Z7217 u74 74) u83 83),Z3223,Z3223⟩⟩,⟨⟨Z599,Z4583,Z599,Z599⟩,⟨(R u96 Z1601 96),Z5524,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),(R Z6750 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3428,(R (R (R Z7341 u21 21) u85 85) u123 123),Z3428,Z3428⟩⟩,⟨⟨Z920,Z4800,Z920,Z920⟩,⟨(R u99 Z1851 99),Z5862,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6920 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3653,(R (R Z7555 u116 116) u123 123),Z3653,Z3653⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34300 ok34300)
