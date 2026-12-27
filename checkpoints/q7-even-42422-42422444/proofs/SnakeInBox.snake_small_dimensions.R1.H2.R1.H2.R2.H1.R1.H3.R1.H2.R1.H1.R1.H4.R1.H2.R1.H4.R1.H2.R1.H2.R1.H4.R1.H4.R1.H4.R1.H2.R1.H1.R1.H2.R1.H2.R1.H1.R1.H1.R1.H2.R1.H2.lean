import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 891790798524825614) (lf 57349)) (node (lf 57727112241161) (lf 954870334929666092) (lf 137455329034356) (lf 57727112241161)) (node (lf 119310502125765) (lf 7822194193255813709854) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810649) (lf 3355738145) (lf 1810649) (lf 1810649))) (node (node (lf 900803498022609028) (lf 3162443) (lf 9076743922658138800150) (lf 900803498022609028)) (node (lf 16174686353) (lf 927851485340483656) (lf 16174686353) (lf 16174686353)) (node (lf 12322848423588720590862) (lf 7527082324569524437036) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 132507057627309) (lf 1107993271278157892) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 82209907356971112272592904) (lf 3473791) (lf 16375513124) (lf 82209907356971112272592904)) (node (lf 12416524441) (lf 6198817656675055681552) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206597) (lf 9298077849736501100602) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 7231871349203642138632) (lf 2023543) (lf 2023543))) (node (node (lf 10404369013426501148682) (lf 927831143905607708) (lf 7453376409769309945894) (lf 10404369013426501148682)) (node (lf 516157) (lf 8855148809891132719132) (lf 516157) (lf 516157)) (node (lf 138003676356819) (lf 909815644542287880) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513900345000124) (lf 115458116829196) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 73733) (lf 3440927) (lf 882787994900316182) (lf 73733)) (node (lf 101166882300040) (lf 1080959579020197934) (lf 1098989367538040882) (lf 101166882300040)) (node (lf 1486230763086635018) (lf 7527109338470707314718) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1925283) (lf 882796797234806822) (lf 1925283) (lf 1925283))) (node (node (lf 24740957921293) (lf 3342675) (lf 91266444738586) (lf 24740957921293)) (node (lf 134153036562613) (lf 981896882039767116) (lf 134153036562613) (lf 134153036562613)) (node (lf 1712209) (lf 9371864818334892130348) (lf 1712209) (lf 1712209)) (node (lf 17114685647) (lf 1098993765584617505) (lf 17114685647) (lf 17114685647))) (node (node (lf 1946361861) (lf 918841536031588368) (lf 1098986069003108388) (lf 1946361861)) (node (lf 137451705696443) (lf 9371765723749927010320) (lf 137451705696443) (lf 137451705696443)) (node (lf 16577618119) (lf 9371927884122838220872) (lf 16577618119) (lf 16577618119)) (node (lf 136905775554777) (lf 891787497708077064) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 34636696870927) (lf 878304192522305566) (lf 1107976775717945382) (lf 34636696870927)) (node (lf 1548449) (lf 8043555121041219354652) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 882782501436162060) (lf 6241820701) (lf 6241820701)) (node (lf 1056893) (lf 945832894541742092) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 9002758787979561713686) (lf 4764803079)) (node (lf 1433647) (lf 1135006073083625524) (lf 7748542345840383574084) (lf 1433647)) (node (lf 42336231399437) (lf 9150566932148176764958) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584161865) (lf 13557309514) (lf 7584161865) (lf 7584161865))) (node (node (lf 7526974222789667537028) (lf 3457393) (lf 137447141163034) (lf 7526974222789667537028)) (node (lf 93694038668630720082395158) (lf 1080980469741125716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948557) (lf 8043618184630142189620) (lf 16174948557) (lf 16174948557)) (node (lf 16577896691) (lf 630578721601978376) (lf 16577896691) (lf 16577896691))) (node (node (lf 1252030385236402182) (lf 810737553325326360) (lf 134148204068900) (lf 1252030385236402182)) (node (lf 12685107373) (lf 6862900447727854010392) (lf 12685107373) (lf 12685107373)) (node (lf 5973385241) (lf 9372081009808703979598) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140467) (lf 6124958620587021942796) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8191210140627843072142) (lf 783718705078321192) (lf 115461874925636) (lf 8191210140627843072142)) (node (lf 1459212463857270853) (lf 6863008536317934354460) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 1157532865903755278) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 945833992576598030) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 82470351814678) (lf 40134926082057)) (node (lf 3288703017) (lf 1144014371850010678) (lf 945864780378947654) (lf 3288703017)) (node (lf 130306155323533) (lf 9371783751342576058408) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930637) (lf 16778215457) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96216999387275) (lf 3187075) (lf 134148204068890) (lf 96216999387275)) (node (lf 3825655849) (lf 1144046259834699888) (lf 3825655849) (lf 3825655849)) (node (lf 133605361344659) (lf 9371927873127721943092) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664576181) (lf 675614717875765256) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972878685320454294) (lf 1144003925751349272) (lf 882796790993535014) (lf 972878685320454294)) (node (lf 4228309023) (lf 7822320290746845429784) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978075) (lf 17247830049) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732084797) (lf 76969169682444) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1368103) (lf 1080956280485314600) (lf 134153975529546) (lf 1368103)) (node (lf 1630279) (lf 7822338307344378200092) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 91270269943834) (lf 17114587295) (lf 17114587295)) (node (lf 3440913) (lf 9530310670) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138821) (lf 3195163) (lf 9002920913168100835342) (lf 1138821)) (node (lf 57727112224777) (lf 1116987276527599660) (lf 107759119401010) (lf 57727112224777)) (node (lf 114912455598217) (lf 6862972508620426952734) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777873) (lf 108862456250404) (lf 1777873) (lf 1777873))) (node (node (lf 1138699) (lf 3342667) (lf 3355738138) (lf 1138699)) (node (lf 168229171806259) (lf 981894680869027912) (lf 168229171806259) (lf 168229171806259)) (node (lf 114912858267791) (lf 9150395803058917769260) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127393965) (lf 108862456528966) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79724190736521) (lf 878285499884830736) (lf 108856349179940) (lf 79724190736521)) (node (lf 1531963) (lf 7526983229984559317008) (lf 1531963) (lf 1531963)) (node (lf 1098997070630109380) (lf 8043735281518988918842) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130803) (lf 8707610875103090622472) (lf 16712130803) (lf 16712130803))) (node (node (lf 6241361947) (lf 981874339434151964) (lf 9002902911963730853926) (lf 6241361947)) (node (lf 499769) (lf 6346436651858344083484) (lf 499769) (lf 499769)) (node (lf 999920078253867210) (lf 1098966828892192776) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 14093889002893577470014) (lf 137448349712396) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 882787994900398102) (lf 2483134469)) (node (lf 59927477723173) (lf 837768497676632116) (lf 1108000964973576242) (lf 59927477723173)) (node (lf 113813212455051) (lf 8855274911780210950174) (lf 113813212455051) (lf 113813212455051)) (node (lf 1089999767986520226) (lf 945847192018108454) (lf 1089999767986520226) (lf 1089999767986520226))) (node (node (lf 42333143932933) (lf 3318163) (lf 13288128538) (lf 42333143932933)) (node (lf 134153036562613) (lf 1135019269370642508) (lf 134153036562613) (lf 134153036562613)) (node (lf 5436465169) (lf 9298140892434703007788) (lf 5436465169) (lf 5436465169)) (node (lf 139654084772014) (lf 134151224066152) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 5704687645) (lf 981874338628845584) (lf 108858631045156) (lf 5704687645)) (node (lf 1548349) (lf 9150485859658302554128) (lf 1548349) (lf 1548349)) (node (lf 14966907031) (lf 9371900864724097204300) (lf 14966907031) (lf 14966907031)) (node (lf 1153058410315284696) (lf 1125974681821003784) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 52228882882575) (lf 918841536971112478) (lf 9224480013630762303526) (lf 52228882882575)) (node (lf 2105529) (lf 6862972507520915324956) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 1157554856002420748) (lf 14832853205) (lf 14832853205)) (node (lf 2105597) (lf 82472901722126) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2617434119) (lf 3211569) (lf 107762206408726) (lf 2617434119)) (node (lf 11879702695) (lf 900819991971561526) (lf 9076743947946906239044) (lf 11879702695)) (node (lf 100344827939109294114897932) (lf 9372026940224896368670) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047028777) (lf 17248698450) (lf 7047028777) (lf 7047028777))) (node (node (lf 7527046286980976582788) (lf 3178869) (lf 1107993268392067098) (lf 7527046286980976582788)) (node (lf 135802102669479) (lf 1144030864524427348) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948497) (lf 9371864822732938641460) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 639585916293333000) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282175639) (lf 837759151089598488) (lf 1126034055449444388) (lf 12282175639)) (node (lf 12685058205) (lf 6641584554839210524696) (lf 12685058205) (lf 12685058205)) (node (lf 1777877) (lf 9150666044325327929434) (lf 1777877) (lf 1777877)) (node (lf 139105067032763) (lf 8707502790911056789516) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270361) (lf 878301994170105896) (lf 135253084520516) (lf 270361)) (node (lf 1459212463857246212) (lf 7379535384781250838556) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6375989279) (lf 88520216346638) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 91268994875406) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605869320014209030) (lf 3473729) (lf 1125982378402398230) (lf 79791760605869320014209030)) (node (lf 7583703081) (lf 918836589504331834) (lf 1062958370959196230) (lf 7583703081)) (node (lf 130306960629901) (lf 8043699242826365239336) (lf 130306960629901) (lf 130306960629901)) (node (lf 1639378441600868428) (lf 115459526115378) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 113811198828687) (lf 3342715) (lf 945847186716147748) (lf 113811198828687)) (node (lf 3825639449) (lf 5756068777307456864272) (lf 3825639449) (lf 3825639449)) (node (lf 64327135158341) (lf 9371846809433940754486) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 1062924286098096136) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 32437673631771) (lf 756694358065217564) (lf 91266444836902) (lf 32437673631771)) (node (lf 8523341855) (lf 9372080980121890029592) (lf 8523341855) (lf 8523341855)) (node (lf 52232909840411) (lf 725156514947497992) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672121417788) (lf 1062926485121433612) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2751782919) (lf 1144021519011135528) (lf 129756465823826) (lf 2751782919)) (node (lf 13893181639) (lf 9371873816738053865500) (lf 13893181639) (lf 13893181639)) (node (lf 1056863) (lf 107762944606234) (lf 1056863) (lf 1056863)) (node (lf 3178773) (lf 137448483930126) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204363) (lf 3326235) (lf 9076743918260092289038) (lf 1204363)) (node (lf 89464347826477860678565896) (lf 837765199141748782) (lf 945864778902454322) (lf 89464347826477860678565896)) (node (lf 936859236700815496) (lf 6862999530218191224862) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1712289) (lf 134151224066084) (lf 1712289) (lf 1712289))) (node (node (lf 1812062219) (lf 3359055) (lf 129749620129818) (lf 1812062219)) (node (lf 64325524299827) (lf 1117002669690388552) (lf 64325524299827) (lf 64325524299827)) (node (lf 113813078204559) (lf 9371765739143089799212) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368015970476) (lf 1157562556476244038) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114908697043081) (lf 774708755769425936) (lf 129749620244516) (lf 114908697043081)) (node (lf 67624193450035) (lf 8043537100045640073232) (lf 67624193450035) (lf 67624193450035)) (node (lf 16577667283) (lf 9298140900131284402234) (lf 16577667283) (lf 16577667283)) (node (lf 16712130743) (lf 107761266884616) (lf 16712130743) (lf 16712130743))) (node (node (lf 120957017759884) (lf 1144003926019784732) (lf 909818391173873702) (lf 120957017759884)) (node (lf 96718788214909369626001440) (lf 7527028272577902870556) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1126021967331868874) (lf 1157507577001721868) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114816759) (lf 1107962482066341900) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 1107967979624366102) (lf 4630814725)) (node (lf 130304007577741) (lf 918841538447507508) (lf 135247849914418) (lf 130304007577741)) (node (lf 8043708269824413548682) (lf 7822338308443889827870) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 134156258156740) (lf 1318962) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 112709673787525) (lf 3473761) (lf 15838576666) (lf 112709673787525)) (node (lf 34638307680295) (lf 981897979403911246) (lf 34638307680295) (lf 34638307680295)) (node (lf 7583965257) (lf 7379508373079091216430) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 1126029660020228204) (lf 1974385) (lf 1974385))) (node (node (lf 1243039680132513796) (lf 1134996725959720976) (lf 111057654333476) (lf 1243039680132513796)) (node (lf 8389107771) (lf 9372080975723843518480) (lf 8389107771) (lf 8389107771)) (node (lf 999917878626533526) (lf 9372062994310682837068) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1153058410180837560) (lf 9076680864566774104072) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 86441664369572614550798350) (lf 954870333990141982) (lf 14093533234) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 6862999529118679597084) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 141296773840910) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 78072305106958) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13745036271623) (lf 3309875) (lf 10067181590) (lf 13745036271623)) (node (lf 11745419407) (lf 927841589735833654) (lf 1107993268392362052) (lf 11745419407)) (node (lf 121509793849541) (lf 7600833269868454576168) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500509225) (lf 15839010924) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 25840603766799) (lf 3252619) (lf 108858631045146) (lf 25840603766799)) (node (lf 135801968320663) (lf 1117012565295038554) (lf 135801968320663) (lf 135801968320663)) (node (lf 22683484243) (lf 9298086853637220974644) (lf 22683484243) (lf 22683484243)) (node (lf 68727597867093) (lf 7748272096877392019464) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1253401) (lf 918823944382414872) (lf 108862791794726) (lf 1253401)) (node (lf 16980091037) (lf 7379508360984463310872) (lf 16980091037) (lf 16980091037)) (node (lf 14564368585) (lf 9372063002007264231514) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501134042) (lf 76968230076428) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1319065) (lf 900827139132686376) (lf 13288407110) (lf 1319065)) (node (lf 117111478853765) (lf 8043618171436002656284) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070927) (lf 88520752578582) (lf 14967070927) (lf 14967070927)) (node (lf 3293449) (lf 747675610448707598) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001325701) (lf 3178821) (lf 9002893895968383074326) (lf 92919001325701)) (node (lf 11879702697) (lf 981886984287633466) (lf 1108000964973756498) (lf 11879702697)) (node (lf 8707854109071898132620) (lf 9371927866530652176424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 1157533969039278148) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 927837191354318991) (lf 3441021) (lf 1125991174495322148) (lf 927837191354318991)) (node (lf 8120639513) (lf 6198808649475800924176) (lf 8120639513) (lf 8120639513)) (node (lf 6241820741) (lf 9371927874227233570870) (lf 6241820741) (lf 6241820741)) (node (lf 139104664330421) (lf 882780298319003656) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50031738724379) (lf 783715955829489692) (lf 1125991174495420454) (lf 50031738724379)) (node (lf 17114325179) (lf 6641539521041959993372) (lf 17114325179) (lf 17114325179)) (node (lf 67626072694811) (lf 88519813054472) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245757) (lf 7231871351402665394188) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 95668787273890) (lf 819749701120606252) (lf 15838576744) (lf 95668787273890)) (node (lf 48933166964805) (lf 9298140883638609985564) (lf 48933166964805) (lf 48933166964805)) (node (lf 1056857) (lf 10805379098) (lf 1056857) (lf 1056857)) (node (lf 3326229) (lf 1098956382189010958) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597587) (lf 3473693) (lf 1125977980356329486) (lf 1597587)) (node (lf 101166882300070) (lf 927837191689322542) (lf 1107994367903711282) (lf 101166882300070)) (node (lf 1663051) (lf 6863008537417445982238) (lf 1663051) (lf 1663051)) (node (lf 1876163) (lf 11140382753) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 3195219) (lf 11140382746) (lf 13624254603)) (node (lf 3825639461) (lf 927853684363739212) (lf 3825639461) (lf 3825639461)) (node (lf 122609439662223) (lf 8043618180232095678508) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175161551) (lf 1098989370558283850) (lf 16175161551) (lf 16175161551))) (node (node (lf 7674638256168252850312) (lf 837759150552727568) (lf 909834881834975268) (lf 7674638256168252850312)) (node (lf 94905178124558541550665754) (lf 7822203192758487072784) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577667223) (lf 9298276008120105762874) (lf 16577667223) (lf 16577667223)) (node (lf 66528440393833) (lf 9127657480) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 810737553727979550) (lf 9076743931454231822374) (lf 1302559)) (node (lf 1564833) (lf 6862963500321660567580) (lf 1564833) (lf 1564833)) (node (lf 8389369947) (lf 747686058225090572) (lf 8389369947) (lf 8389369947)) (node (lf 17114783935) (lf 8707745985290935238668) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 107761535877253) (lf 3391789) (lf 7305658333195195957270) (lf 107761535877253)) (node (lf 129754184654988) (lf 981883685752750132) (lf 1126029657402867762) (lf 129754184654988)) (node (lf 1679437) (lf 8043708244528061857822) (lf 1679437) (lf 1679437)) (node (lf 974919) (lf 17248583748) (lf 974919) (lf 974919))) (node (node (lf 112710479093893) (lf 3244397) (lf 108856349179930) (lf 112710479093893)) (node (lf 65424633258023) (lf 1135020368882270286) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448521) (lf 7379535397975390371892) (lf 14027448521) (lf 14027448521)) (node (lf 16175177937) (lf 6124949611188743929864) (lf 16175177937) (lf 16175177937))) (node (node (lf 30238247673863) (lf 756694357796782104) (lf 115455700910116) (lf 30238247673863)) (node (lf 4094009373) (lf 7379400274593406222360) (lf 4094009373) (lf 4094009373)) (node (lf 1108007568218308758) (lf 9298113889528636407886) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 68727731871803) (lf 1062924286098735112) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 855771900802154638) (lf 1116982328389730334) (lf 16509747250) (lf 855771900802154638)) (node (lf 1728707) (lf 7822230220953321111580) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 10805690382) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 9529753614) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271621) (lf 3424567) (lf 137449020801046) (lf 13745036271621)) (node (lf 3288719405) (lf 981891933365026870) (lf 9224480030123436720196) (lf 3288719405)) (node (lf 121509793849485) (lf 7822230227550390878248) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056427) (lf 17248977012) (lf 2056427) (lf 2056427))) (node (node (lf 43433863667727) (lf 3449251) (lf 111057654333466) (lf 43433863667727)) (node (lf 1107986675685179542) (lf 1144034165206794330) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14295916691) (lf 9150539922645040398388) (lf 14295916691) (lf 14295916691)) (node (lf 1675405039931916340) (lf 6124994647185017716744) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 119307280507017) (lf 981874339165716504) (lf 129753513033766) (lf 119307280507017)) (node (lf 4228341807) (lf 9297969744653746339864) (lf 4228341807) (lf 4228341807)) (node (lf 14564270233) (lf 9372081032898448162936) (lf 14564270233) (lf 14564270233)) (node (lf 9372076526007534436538) (lf 1062926485121351692) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10773132750418941878276) (lf 954855490918711336) (lf 137452242026566) (lf 10773132750418941878276)) (node (lf 7822338331541218279556) (lf 9371783744745506291740) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2089183) (lf 17248206870) (lf 2089183) (lf 2089183)) (node (lf 3211535) (lf 107761669537806) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110511187435657) (lf 3342661) (lf 9002920917566147346454) (lf 110511187435657)) (node (lf 11879686289) (lf 1135009371618508858) (lf 1108015258624950376) (lf 11879686289)) (node (lf 43435743043599) (lf 7527055302971760164908) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057823949) (lf 141300398358596) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 26939175854093) (lf 3359103) (lf 13556596772) (lf 26939175854093)) (node (lf 16711622839) (lf 7379400270195359711248) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785989) (lf 8043681238323460374586) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618382004) (lf 1098953083654012936) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 50031738707979) (lf 837759151358033948) (lf 882796793409601574) (lf 50031738707979)) (node (lf 12819226783) (lf 7526983236581629083676) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439179) (lf 88519813251080) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527037) (lf 9395650572) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 26940786663461) (lf 918828892922937388) (lf 134156257230956) (lf 26940786663461)) (node (lf 57730333745221) (lf 7379454321087469649950) (lf 57730333745221) (lf 57730333745221)) (node (lf 1827033) (lf 91268122460196) (lf 1827033) (lf 1827033)) (node (lf 3277079) (lf 882783599270068238) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 90117) (lf 3473689) (lf 9002902898769591320590) (lf 90117)) (node (lf 26940786647049) (lf 981879287706239020) (lf 137455463252086) (lf 26940786647049)) (node (lf 110514274869385) (lf 8043555122140730982430) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810641) (lf 10804936740) (lf 1810641) (lf 1810641))) (node (node (lf 900812294115631236) (lf 3244363) (lf 1062931982680129558) (lf 900812294115631236)) (node (lf 32439284441139) (lf 927851487487967304) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300615) (lf 7600869300864496861228) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127590605) (lf 1126007669787672644) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 82209907429036952849072140) (lf 3506559) (lf 16509747236) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 6346391609265000529936) (lf 16711622825) (lf 16711622825)) (node (lf 9003002018649834406084) (lf 9371864826031473524794) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523817079) (lf 7305658325498614562824) (lf 8523817079) (lf 8523817079))) (node (node (lf 1286173) (lf 927848736091652124) (lf 7748524314949199642662) (lf 1286173)) (node (lf 516153) (lf 9150296715071022415900) (lf 516153) (lf 516153)) (node (lf 138003676356811) (lf 88519813693448) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513899808129212) (lf 9396092940) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 747680004066017302) (lf 2483101701)) (node (lf 1417261) (lf 1116988376039227438) (lf 1107996566926999602) (lf 1417261)) (node (lf 1486237360156401674) (lf 7600896314765679738910) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1990851) (lf 891803996489564198) (lf 1990851) (lf 1990851))) (node (node (lf 42333143965709) (lf 3391835) (lf 1107976775717404698) (lf 42333143965709)) (node (lf 134153036562613) (lf 1080976071694614604) (lf 134153036562613) (lf 134153036562613)) (node (lf 5436465229) (lf 8043708252224643252268) (lf 5436465229) (lf 5436465229)) (node (lf 17114685615) (lf 1108000967859552338) (lf 17114685615) (lf 17114685615))) (node (node (lf 3557007385) (lf 927831143100301328) (lf 1107993268392067108) (lf 3557007385)) (node (lf 137451705696443) (lf 8043618164838932889616) (lf 137451705696443) (lf 137451705696443)) (node (lf 14161600663) (lf 9372026963314640552008) (lf 14161600663) (lf 14161600663)) (node (lf 136905775554745) (lf 74773770420232) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 52228882915343) (lf 900809546275553310) (lf 1125991174495862822) (lf 52228882915343)) (node (lf 2105533) (lf 8855211860285916020764) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 891801246301208588) (lf 8389369933) (lf 8389369933)) (node (lf 1056889) (lf 9002956940865608237068) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 9076545764274534137878) (lf 1543626759)) (node (lf 1360121175547961358) (lf 1144013272338382900) (lf 8707773037675025088580) (lf 1360121175547961358)) (node (lf 59928551710733) (lf 9298140884738121613342) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584161833) (lf 17248632906) (lf 7584161833) (lf 7584161833))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 909834881834975258) (lf 7527046280383705464964)) (node (lf 93696104730989123407855654) (lf 1117009266760155220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027432081) (lf 9297996781644673400884) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 8707493781512778776584) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893331) (lf 878300893584719896) (lf 135247849914404) (lf 10268893331)) (node (lf 12685107357) (lf 7379409281792660979736) (lf 12685107357) (lf 12685107357)) (node (lf 8120901705) (lf 9371927890719907987540) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140459) (lf 78074720927756) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1318945) (lf 810740302842593320) (lf 13154189380) (lf 1318945)) (node (lf 11953868503918762827780) (lf 7379517370382741323804) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8523604059) (lf 891801246435426318) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 78072305188878) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 1062931982679687190) (lf 79790579942186610048679940)) (node (lf 3288702993) (lf 1144021519950659638) (lf 9002956972751445442630) (lf 3288702993)) (node (lf 130306960629957) (lf 9371846801737359360040) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 16778535034) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938927759) (lf 3219847) (lf 11140382756) (lf 96217938927759)) (node (lf 3825655833) (lf 1135043456478969976) (lf 3825655833) (lf 3825655833)) (node (lf 8929206032956583854226) (lf 9372026952319524274228) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 134706483601589) (lf 9076473698983914684424) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7969822190145161576584) (lf 1144021517937393688) (lf 891803990382493734) (lf 7969822190145161576584)) (node (lf 8523341879) (lf 8043681219631762702360) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905995) (lf 141303082745889) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792889672658419804) (lf 909804095509135372) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 30239724216359) (lf 1116985077504344104) (lf 135253487173706) (lf 30239724216359)) (node (lf 5302198343) (lf 8043699236229295472668) (lf 5302198343) (lf 5302198343)) (node (lf 778333) (lf 1318938) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 129751902421006) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 9076707889463073259534) (lf 1204357)) (node (lf 89462576903014139050622984) (lf 1135001675037114412) (lf 1062957271447273522) (lf 89462576903014139050622984)) (node (lf 119310502109321) (lf 7822203200455068467230) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105561) (lf 111061479538724) (lf 2105561) (lf 2105561))) (node (node (lf 1006739467) (lf 3391821) (lf 111055640756250) (lf 1006739467)) (node (lf 1482805) (lf 981894683016511560) (lf 1482805) (lf 1482805)) (node (lf 14027448463) (lf 9297969755648862617644) (lf 14027448463) (lf 14027448463)) (node (lf 9298240007368016167116) (lf 141300532576326) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114908697059469) (lf 734172510832263184) (lf 111055640870948) (lf 114908697059469)) (node (lf 67624059232307) (lf 7822131135164449013776) (lf 67624059232307) (lf 67624059232307)) (node (lf 1098999269653364932) (lf 9298113878533520130106) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775538359) (lf 9002758780282980319240) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 51129237069837) (lf 981891931620196380) (lf 9076689888258703278118) (lf 51129237069837)) (node (lf 499761) (lf 6641584557038233780252) (lf 499761) (lf 499761)) (node (lf 1126021967399051474) (lf 1125988426656464904) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 115457138711704186634616894) (lf 76972793675788) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 909809593067274262) (lf 4630618117)) (node (lf 59926403915789) (lf 900818892459933748) (lf 1126015363751493682) (lf 59926403915789)) (node (lf 120410282221707) (lf 9150422816960100646942) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443613413) (lf 91270270484518) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3375457) (lf 13556596762) (lf 42334217805837)) (node (lf 1499191) (lf 1144026466477916236) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 9372026947921477763116) (lf 5436448841) (lf 5436448841)) (node (lf 131957100495022) (lf 141303619682408) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 1243022086335823876) (lf 981891930814890000) (lf 1062958370958917668) (lf 1243022086335823876)) (node (lf 4094124085) (lf 9298059812248247402512) (lf 4094124085) (lf 4094124085)) (node (lf 16577716375) (lf 9298140910026889052236) (lf 16577716375) (lf 16577716375)) (node (lf 1153058410315284664) (lf 7305793433487435923464) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52231030431767) (lf 927831144039825438) (lf 13153894450) (lf 52231030431767)) (node (lf 1450145) (lf 7379481341585722294300) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 1098966829160628236) (lf 14832853197) (lf 14832853197)) (node (lf 2105593) (lf 7748308128972945932302) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4764917767) (lf 3162419) (lf 108861718052886) (lf 4764917767)) (node (lf 11879702671) (lf 900827140072210486) (lf 9224317900536851087428) (lf 11879702671)) (node (lf 114912724082885) (lf 9372080983420424912926) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642313) (lf 852001) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3277173) (lf 1126007667169984538) (lf 1171471)) (node (lf 105015642742935) (lf 1144030866671910996) (lf 105015642742935) (lf 105015642742935)) (node (lf 8855378520966094717072) (lf 7822347327737772490804) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16846315731) (lf 6124958618387998687240) (lf 16846315731) (lf 16846315731))) (node (node (lf 100615985488019) (lf 878304192119652376) (lf 1126035154961088548) (lf 100615985488019)) (node (lf 16980091061) (lf 7379454317788934766616) (lf 16980091061) (lf 16980091061)) (node (lf 1777865) (lf 9298239996915272777818) (lf 1777865) (lf 1777865)) (node (lf 140204578857179) (lf 9002650696090946486284) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 270353) (lf 837761900606865448) (lf 137452107808836) (lf 270353)) (node (lf 117111747322053) (lf 7527109337371195686940) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 141296774479886) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 747675606824828942) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869320014209028) (lf 3506497) (lf 7748515298953851863062) (lf 79791760605869320014209028)) (node (lf 7583703057) (lf 918841538850160698) (lf 9224480031222948347974) (lf 7583703057)) (node (lf 8707854109071898132676) (lf 9371864816135868874792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639371844329504812) (lf 10805379122) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 783713206245908618) (lf 3375485) (lf 91266444738596) (lf 783713206245908618)) (node (lf 8120639541) (lf 5829855753602429288464) (lf 8120639541) (lf 8120639541)) (node (lf 5704933445) (lf 9371864823832450269238) (lf 5704933445) (lf 5704933445)) (node (lf 136905641074869) (lf 747672307484622856) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50029859676187) (lf 878294296783290396) (lf 1062940778772709414) (lf 50029859676187)) (node (lf 12819325111) (lf 6198817663272125448220) (lf 12819325111) (lf 12819325111)) (node (lf 67626341195803) (lf 630578723279699976) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792886373586534460) (lf 1098955282677268492) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691307015) (lf 783720904101576748) (lf 134154512400466) (lf 3691307015)) (node (lf 113263121064130) (lf 8043735265026314502172) (lf 113263121064130) (lf 113263121064130)) (node (lf 778273) (lf 108862456250394) (lf 778273) (lf 778273)) (node (lf 3195157) (lf 891790796242960398) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 9224317870850037137422) (lf 1335435)) (node (lf 97318121824393) (lf 900815593925050414) (lf 108858631045170) (lf 97318121824393)) (node (lf 972888033719779464) (lf 7379508364282998194206) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9445732885817342951584) (lf 135250735710244) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 5033287691) (lf 3408207) (lf 134148203511834) (lf 5033287691)) (node (lf 3557187621) (lf 1135017068199903304) (lf 3557187621) (lf 3557187621)) (node (lf 14966972619) (lf 7379535393577343860780) (lf 14966972619) (lf 14966972619)) (node (lf 9298226494919463764140) (lf 945866983227408458) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114910844559497) (lf 783715955024183312) (lf 135247849472036) (lf 114910844559497)) (node (lf 67624193450011) (lf 6862963493724590800912) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564352151) (lf 9371927876426256826426) (lf 14564352151) (lf 14564352151)) (node (lf 17114783987) (lf 108860778528776) (lf 17114783987) (lf 17114783987))) (node (node (lf 120958896832669) (lf 756694358199435294) (lf 8707773021182350671910) (lf 120958896832669)) (node (lf 1564861) (lf 7600815248872875294748) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 88520081489932) (lf 1810525) (lf 1810525)) (node (lf 17114816735) (lf 1125976880844259340) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 9463472261) (lf 3424553) (lf 91269531746326) (lf 9463472261)) (node (lf 130304812884109) (lf 927840490224205876) (lf 137447141605426) (lf 130304812884109)) (node (lf 8634004080183119200394) (lf 8043699237328807100446) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974953) (lf 2105394) (lf 974953) (lf 974953))) (node (node (lf 95118293082253) (lf 3490145) (lf 16375513114) (lf 95118293082253)) (node (lf 34638307680279) (lf 981897981551394894) (lf 34638307680279) (lf 34638307680279)) (node (lf 5436416017) (lf 8043591159733843034158) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161132188794928) (lf 1126034058066739316) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1237015) (lf 1144003925214478352) (lf 1062960569982205988) (lf 1237015)) (node (lf 4094074925) (lf 5829873772398985314328) (lf 4094074925) (lf 4094074925)) (node (lf 1108007568621060246) (lf 9372081008709192351820) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2056315) (lf 891787499989942280) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550765582) (lf 981874339568369694) (lf 852018) (lf 86441664369572614550765582)) (node (lf 1614019) (lf 7379508363183486566428) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 88520215789582) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 1062927584632979470) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541129293831) (lf 3326259) (lf 129752439291926) (lf 22541129293831)) (node (lf 12819226767) (lf 927848737836482614) (lf 9003074065242245660740) (lf 12819226767)) (node (lf 130305886871749) (lf 8043555127638289121320) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941739) (lf 17248911468) (lf 1941739) (lf 1941739))) (node (node (lf 43432789811215) (lf 3375481) (lf 1098987168514752538) (lf 43432789811215)) (node (lf 855785096552431766) (lf 1135026963804553306) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 185823505580115) (lf 9371873829932193398836) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727597867061) (lf 639585920856735752) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1677910025) (lf 927831143637172248) (lf 111061815083046) (lf 1677910025)) (node (lf 9298010295745849426076) (lf 7822230218754297856024) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885013) (lf 9298276037806919712880) (lf 16711885013) (lf 16711885013)) (node (lf 9372081034555501134010) (lf 9395453964) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1319057) (lf 918826693899681832) (lf 129755660517446) (lf 1319057)) (node (lf 125907571875973) (lf 8855274910680699322396) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114587355) (lf 88520752660502) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 9002758783581515202574) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110511187370117) (lf 3227973) (lf 9076680872263355498518) (lf 110511187370117)) (node (lf 11879702673) (lf 981891933633462330) (lf 9076861049233799479378) (lf 11879702673)) (node (lf 8707854107422429315212) (lf 9372026945722454507560) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 909834887673495620) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927837191354310794) (lf 3473789) (lf 409636) (lf 927837191354310794)) (node (lf 12416639157) (lf 6346382602065745772560) (lf 12416639157) (lf 12416639157)) (node (lf 7852433477) (lf 9372026953419035902006) (lf 7852433477) (lf 7852433477)) (node (lf 134705544077493) (lf 891787497707962376) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 32437673615371) (lf 810737553593761820) (lf 7305793449980110340134) (lf 32437673615371)) (node (lf 12819292335) (lf 6715326497336932417564) (lf 12819292335) (lf 12819292335)) (node (lf 67626072629275) (lf 88519813136392) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067180253) (lf 7748380185467472363532) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 100066833784994) (lf 837764099630121004) (lf 16375513192) (lf 100066833784994)) (node (lf 57729259987013) (lf 9371927859933582409756) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056849) (lf 17247830042) (lf 1056849) (lf 1056849)) (node (lf 3162391) (lf 1107963581577969678) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 873787397950750852) (lf 3490077) (lf 9076897040647423164430) (lf 873787397950750852)) (node (lf 96768366002312) (lf 954858789453594670) (lf 945866977925742642) (lf 96768366002312)) (node (lf 50033081294923) (lf 8043600158137004769310) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876131) (lf 11141390374) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3227987) (lf 882796790993436698) (lf 13624270987)) (node (lf 7852171301) (lf 954875282128011340) (lf 7852171301) (lf 7852171301)) (node (lf 13893165199) (lf 8855274919476792344620) (lf 13893165199) (lf 13893165199)) (node (lf 17114734799) (lf 1157562556744679498) (lf 17114734799) (lf 17114734799))) (node (node (lf 7674638256168252833928) (lf 900809545336029200) (lf 945863679390810148) (lf 7674638256168252833928)) (node (lf 11585104751533025091610) (lf 7379508356586416799760) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967005383) (lf 9372062984415078187066) (lf 14967005383) (lf 14967005383)) (node (lf 113643749955258445950812216) (lf 135249057988616) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 17044242358287) (lf 878300893987373086) (lf 9224317884044176670758) (lf 17044242358287)) (node (lf 2105535) (lf 7527046286976412385308) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 10805673996) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099733975230) (lf 9224254819355742208012) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 7748380190965030502422) (lf 1006706695)) (node (lf 1062952877965025420) (lf 981891933230809140) (lf 1108019656671526962) (lf 1062952877965025420)) (node (lf 44535388921925) (lf 9298086841542593069086) (lf 44535388921925) (lf 44535388921925)) (node (lf 974887) (lf 13288128545) (lf 974887) (lf 974887))) (node (node (lf 112711552835717) (lf 3342701) (lf 6979731482) (lf 112711552835717)) (node (lf 65424633258007) (lf 1144027565989544014) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948559) (lf 7527109350565335220276) (lf 16174948559) (lf 16174948559)) (node (lf 16175177905) (lf 76974940848136) (lf 16175177905) (lf 16175177905))) (node (node (lf 30238650327047) (lf 878294296514854936) (lf 1098993765584617508) (lf 30238650327047)) (node (lf 8389107757) (lf 8043483061248158040088) (lf 8389107757) (lf 8389107757)) (node (lf 1777753) (lf 9371900865823608832078) (lf 1777753) (lf 1777753)) (node (lf 69827243499579) (lf 1098953083654569992) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 999887088878010510) (lf 1134996726899245086) (lf 16778215474) (lf 999887088878010510)) (node (lf 1613893) (lf 8043591149838238384156) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 17248141326) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 78068681310222) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541666230281) (lf 3473719) (lf 891795194289471510) (lf 22541666230281)) (node (lf 3288719401) (lf 1080963977066709046) (lf 7748542346939895201862) (lf 3288719401)) (node (lf 130305886871693) (lf 9371765736944066543656) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925323) (lf 16509747233) (lf 1925323) (lf 1925323))) (node (node (lf 81605370651179753903570950) (lf 3473785) (lf 1098993765584617498) (lf 81605370651179753903570950)) (node (lf 1107989974220062870) (lf 1117024659922944112) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 120410819158163) (lf 9298113875234985246772) (lf 120410819158163) (lf 120410819158163)) (node (lf 1675407238955171892) (lf 82472499068936) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 119309428007049) (lf 1080953530968047640) (lf 134151559610406) (lf 119309428007049)) (node (lf 4228341791) (lf 9371765728147973521432) (lf 4228341791) (lf 4228341791)) (node (lf 16711884953) (lf 88520082333708) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 1125976880844062732) (lf 2072701) (lf 2072701))) (node (node (lf 1315075283132653572) (lf 954870334661230632) (lf 115462277578826) (lf 1315075283132653572)) (node (lf 8412634141899923931268) (lf 7822320292945868685340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826975) (lf 882794047717539862) (lf 1826975) (lf 1826975)) (node (lf 3244303) (lf 108861181181966) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261177481) (lf 3457353) (lf 945838392099880982) (lf 110512261177481)) (node (lf 16174686381) (lf 1144016570873266234) (lf 1108019656671527016) (lf 16174686381)) (node (lf 52232104534031) (lf 7600842279266732589100) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057823917) (lf 1157554859760517188) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175854089) (lf 3383707) (lf 14093533220) (lf 26939175854089)) (node (lf 12416622761) (lf 7822122127965194256400) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206611) (lf 7600977394952135344186) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150688575524852891828) (lf 1107960283042971656) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10404224882845128286218) (lf 878304192388087836) (lf 9002893904764476096550) (lf 10404224882845128286218)) (node (lf 17114325167) (lf 7600770212876601507868) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139091) (lf 882794046778015752) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664395965) (lf 107761535320076) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 31338833174565) (lf 918841537910636588) (lf 135255768875116) (lf 31338833174565)) (node (lf 57729259970569) (lf 8043537107742221467678) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827025) (lf 294945) (lf 1827025) (lf 1827025)) (node (lf 3293463) (lf 8707745986390446866446) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 90119) (lf 3490073) (lf 7748542316153569624078) (lf 90119)) (node (lf 57727649128485) (lf 981891932693938220) (lf 891820483057057842) (lf 57727649128485)) (node (lf 114912455614601) (lf 9150359766565317345310) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105565) (lf 8657453092) (lf 2105565) (lf 2105565))) (node (node (lf 900812294652502148) (lf 3260747) (lf 9076861016248450646038) (lf 900812294652502148)) (node (lf 168228903354419) (lf 954873083104755784) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448523) (lf 7822230229749414133804) (lf 14027448523) (lf 14027448523)) (node (lf 139104127590573) (lf 909835987185123398) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 82209907429036952849072136) (lf 3539327) (lf 16778215460) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 6862900443329807499280) (lf 16711622809) (lf 16711622809)) (node (lf 990910679573217476) (lf 7822347331036307374138) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827109511223) (lf 7453232278088559411208) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1946378253) (lf 954852741669879836) (lf 891803992664358950) (lf 1946378253)) (node (lf 516145) (lf 9297870667660967264284) (lf 516145) (lf 516145)) (node (lf 138003407855819) (lf 141296371826696) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872510601273245884) (lf 129751768203276) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 10066624534) (lf 4630585349)) (node (lf 26941055082509) (lf 819754099167117364) (lf 1126010965704917042) (lf 26941055082509)) (node (lf 1486237360290619402) (lf 7822257243650597011486) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1990819) (lf 1157533967026012198) (lf 1990819) (lf 1990819))) (node (node (lf 42334217707533) (lf 3539291) (lf 409626) (lf 42334217707533)) (node (lf 16376070325) (lf 1117004868713644108) (lf 16376070325) (lf 16376070325)) (node (lf 5436465225) (lf 9150539918246993887276) (lf 5436465225) (lf 5436465225)) (node (lf 17114456239) (lf 1157562557281550418) (lf 17114456239) (lf 17114456239))) (node (node (lf 5704491033) (lf 927848735286345744) (lf 1126007667169984548) (lf 5704491033)) (node (lf 16778756283) (lf 7822320286348798918672) (lf 16778756283) (lf 16778756283)) (node (lf 16577618071) (lf 9372081006510169096264) (lf 16577618071) (lf 16577618071)) (node (lf 136905775325369) (lf 1098953083654127624) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 52231030431771) (lf 900827138461597726) (lf 9076861025044543668262) (lf 52231030431771)) (node (lf 1515697) (lf 9297933718055750565916) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 88520082128908) (lf 6241755165) (lf 6241755165)) (node (lf 1056881) (lf 9003074034455920082956) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2617368583) (lf 3506479) (lf 9224119716864478986262) (lf 2617368583)) (node (lf 11142112670088899641358) (lf 1144021519816441908) (lf 9224281871739832057924) (lf 11142112670088899641358)) (node (lf 59928551661581) (lf 9371927861033094037534) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121032777) (lf 14093533217) (lf 8121032777) (lf 8121032777))) (node (node (lf 7527046286980976582794) (lf 3506545) (lf 945863679390810138) (lf 7527046286980976582794)) (node (lf 93696104730989123407757334) (lf 1135023665269669972) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948553) (lf 7600977391653600460852) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 5534662808028219293704) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985504407) (lf 819744752580083736) (lf 137447141605412) (lf 100615985504407)) (node (lf 16980091067) (lf 7822131139562495524888) (lf 16980091067) (lf 16980091067)) (node (lf 5973286937) (lf 9372026969911710318676) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140443) (lf 639588116256112652) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270367) (lf 878300894658461736) (lf 129755526299716) (lf 270367)) (node (lf 1459208065542299652) (lf 8043600157037493141532) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376087583) (lf 909815644944941070) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 1107963581577854990) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 1098960780235522070) (lf 79791760605864921497911300)) (node (lf 7583703085) (lf 900822190994817082) (lf 9076743949046417866822) (lf 7583703085)) (node (lf 121509793800333) (lf 7600977385056530694184) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 17249026170) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124972175) (lf 3244411) (lf 91262820859940) (lf 113810124972175)) (node (lf 8120639543) (lf 1144052854756982908) (lf 8120639543) (lf 8120639543)) (node (lf 1744981) (lf 9372080995515052818484) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 9127018504) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 972878685320454280) (lf 734173611149213724) (lf 909818389160411174) (lf 972878685320454280)) (node (lf 4228243487) (lf 8043735262827291246616) (lf 4228243487) (lf 4228243487)) (node (lf 67626341195859) (lf 141303619682337) (lf 67626341195859) (lf 67626341195859)) (node (lf 114852675792889672658419772) (lf 945832893064970252) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 30239321546759) (lf 1134999476013858856) (lf 137452510462026) (lf 30239321546759)) (node (lf 43435608825863) (lf 9371864809538799108124) (lf 43435608825863) (lf 43435608825863)) (node (lf 778329) (lf 2105370) (lf 778329) (lf 778329)) (node (lf 3490065) (lf 134149948997646) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 945833994053369870) (lf 1335429)) (node (lf 89464347826474012186542088) (lf 810743601377476654) (lf 1107993268392067122) (lf 89464347826474012186542088)) (node (lf 972891882211819716) (lf 8043564129339985739806) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1777825) (lf 10805379108) (lf 1777825) (lf 1777825))) (node (node (lf 1812045835) (lf 3457357) (lf 115454224138266) (lf 1812045835)) (node (lf 3825639475) (lf 1080973872671359048) (lf 3825639475) (lf 3825639475)) (node (lf 122609439695047) (lf 6863008545114027376684) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298240007368016167084) (lf 1098987171535028294) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 114908697059465) (lf 734173610343907344) (lf 115454224252964) (lf 114908697059465)) (node (lf 67624059232283) (lf 8043492064049366286352) (lf 67624059232283) (lf 67624059232283)) (node (lf 1098999269854716100) (lf 8855419042361449857082) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 17114800375) (lf 9076545756577952743432) (lf 17114800375) (lf 17114800375))) (node (node (lf 85837127663781805736280076) (lf 1116982328255512604) (lf 9224263840848648126502) (lf 85837127663781805736280076)) (node (lf 466993) (lf 6862945485923151052828) (lf 466993) (lf 466993)) (node (lf 1126021967399051466) (lf 725157614727577612) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 14093889002893577273406) (lf 1062926485121548300) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 303109) (lf 3260709) (lf 945838390623109142) (lf 303109)) (node (lf 11068532865974057410572) (lf 900827139937992756) (lf 129749620686898) (lf 11068532865974057410572)) (node (lf 120410416439435) (lf 9297996769550045495326) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906676933) (lf 1098969579348983846) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017453136196747268) (lf 3408225) (lf 14093533210) (lf 81000834017453136196747268)) (node (lf 31339772796967) (lf 954876381639639118) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965261) (lf 9298276000423524368428) (lf 7583965261) (lf 7583965261)) (node (lf 139654084542638) (lf 141304022384744) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1243039678521868292) (lf 1080953530431176720) (lf 1098987168514752548) (lf 1243039678521868292)) (node (lf 4094124077) (lf 9371864802941729341456) (lf 4094124077) (lf 4094124077)) (node (lf 16577519767) (lf 9371927886321861476428) (lf 16577519767) (lf 16577519767)) (node (lf 9445854497302812229816) (lf 882780300735184904) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86440483642843358226989070) (lf 927848736225869854) (lf 13288128562) (lf 86440483642843358226989070)) (node (lf 2105521) (lf 7822203199355556839452) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 1157559254048997388) (lf 16980353243) (lf 16980353243)) (node (lf 2105585) (lf 9529671694) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4765048839) (lf 3195187) (lf 111060741341206) (lf 4765048839)) (node (lf 105015105872015) (lf 918834390481076278) (lf 1062957271447568452) (lf 105015105872015)) (node (lf 130306155323595) (lf 6862963506918730334248) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528037642281) (lf 1319016) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 17043571204107) (lf 3309941) (lf 909835981346619418) (lf 17043571204107)) (node (lf 135802505322663) (lf 1080983768276009050) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728595) (lf 8043708256622689763380) (lf 1728595) (lf 1728595)) (node (lf 1126035163149394130) (lf 78074452492296) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 12282224791) (lf 900809545872900120) (lf 11140481062) (lf 12282224791)) (node (lf 12684992669) (lf 6641602569237720039448) (lf 12684992669) (lf 12684992669)) (node (lf 2040025) (lf 9372026973210245202010) (lf 2040025) (lf 2040025)) (node (lf 140204578857147) (lf 9076437672385918910476) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1319071) (lf 878304193193394216) (lf 111063962566726) (lf 1319071)) (node (lf 125907840344261) (lf 7600896313666168111132) (lf 125907840344261) (lf 125907840344261)) (node (lf 12913288357382577569822) (lf 1062938032275816462) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211529) (lf 7231871352502177021966) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454789) (lf 3522881) (lf 882787997316579350) (lf 92918464454789)) (node (lf 91882494582086001678942224) (lf 927843788759089210) (lf 1062964968028962898) (lf 91882494582086001678942224)) (node (lf 8117504253868195217548) (lf 8043735271623384268840) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091627) (lf 134151224066098) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927828394321764490) (lf 3391869) (lf 1098969576328445988) (lf 927828394321764490)) (node (lf 3825541145) (lf 7379382255796850196496) (lf 3825541145) (lf 3825541145)) (node (lf 7852433491) (lf 9371873831031705026614) (lf 7852433491) (lf 7852433491)) (node (lf 139104664461525) (lf 9127100424) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 32437539397643) (lf 774708756574732316) (lf 1098969576328544294) (lf 32437539397643)) (node (lf 12819325103) (lf 6346391615862070296604) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694859) (lf 1157502079175065608) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245805) (lf 91268860657676) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100617059377319) (lf 810742501865848876) (lf 135254024044626) (lf 100617059377319)) (node (lf 1646665) (lf 8855419025868775440412) (lf 1646665) (lf 1646665)) (node (lf 761945) (lf 115459526115354) (lf 761945) (lf 761945)) (node (lf 3277077) (lf 78072305303566) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597579) (lf 3391773) (lf 1098956382189453326) (lf 1597579)) (node (lf 101716168335497) (lf 900827139535339566) (lf 1062958370958917682) (lf 101716168335497)) (node (lf 972891882211819656) (lf 7822230222052832739358) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1925349) (lf 137449758998564) (lf 1925349) (lf 1925349))) (node (node (lf 5033385995) (lf 3457359) (lf 135247849357338) (lf 5033385995)) (node (lf 64324987412517) (lf 1135017070347386952) (lf 64324987412517) (lf 64324987412517)) (node (lf 13893197967) (lf 7527109346167288709164) (lf 13893197967) (lf 13893197967)) (node (lf 9298240007367613317292) (lf 111061479784522) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7674566190327676371080) (lf 810737552788455440) (lf 137447141163044) (lf 7674566190327676371080)) (node (lf 67623924949019) (lf 9297933711458680799248) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577667271) (lf 9298239979323086733370) (lf 16577667271) (lf 16577667271)) (node (lf 17114783927) (lf 111059801817096) (lf 17114783927) (lf 17114783927))) (node (node (lf 990895282853224588) (lf 774708756708950046) (lf 945847188192903206) (lf 990895282853224588)) (node (lf 1564857) (lf 8043537106642709839900) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 88520081571852) (lf 6241869909) (lf 6241869909)) (node (lf 17114816703) (lf 7453367388276404027404) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 747680004871340054) (lf 13221568645)) (node (lf 103365905588364) (lf 954862087988478004) (lf 1099008059235991602) (lf 103365905588364)) (node (lf 8634058123378647646346) (lf 9150503881753393463326) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 860231) (lf 13153894433) (lf 860231) (lf 860231))) (node (node (lf 112710479126669) (lf 3514795) (lf 16509747226) (lf 112710479126669)) (node (lf 65425170161715) (lf 1080977171206242382) (lf 65425170161715) (lf 65425170161715)) (node (lf 7583965201) (lf 8043618181331607306286) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161131920359472) (lf 1157562559697469558) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 17044108140551) (lf 734172511369134104) (lf 1098989367538040868) (lf 17044108140551)) (node (lf 4094074909) (lf 6641530511643681980440) (lf 4094074909) (lf 4094074909)) (node (lf 1108004269683425430) (lf 8043735292514105196622) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 69827377979483) (lf 909801898499457032) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 105014031999119) (lf 981891931754414110) (lf 15838576690) (lf 105014031999119)) (node (lf 1630403) (lf 7527082315773431414812) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 747686058359308302) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 1098956382188814350) (lf 3260675) (lf 3260675)))) (node (node (node (lf 22541666164743) (lf 3424565) (lf 134150485868566) (lf 22541666164743)) (node (lf 855780697969049742) (lf 954863187500105782) (lf 9076861041537218084932) (lf 855780697969049742)) (node (lf 112713566560397) (lf 8043564134837543878696) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 16375513121) (lf 16846266603) (lf 16846266603))) (node (node (lf 43433863553039) (lf 3408249) (lf 1107994367903711258) (lf 43433863553039)) (node (lf 1107989974287311014) (lf 1135026965952036954) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 22683533395) (lf 8043735278220454035508) (lf 22683533395) (lf 22683533395)) (node (lf 66528305913909) (lf 9076437670186895654920) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84628054252200188107210760) (lf 954852741401444376) (lf 115459861659686) (lf 84628054252200188107210760)) (node (lf 1564735) (lf 8043591147639215128600) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 9372063014101892137072) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034554964132026) (lf 909804095509053452) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1368227) (lf 918841537642201128) (lf 134153707094086) (lf 1368227)) (node (lf 117111747289221) (lf 9150422815860589019164) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070879) (lf 10066599958) (lf 14967070879) (lf 14967070879)) (node (lf 3293453) (lf 9076545759876487626766) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261111941) (lf 3260741) (lf 9224254824853300346902) (lf 110512261111941)) (node (lf 16174686383) (lf 1080966176089964602) (lf 9076897078030818508882) (lf 16174686383)) (node (lf 8707854109071898083468) (lf 9372080988917983051816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 945863679390810145) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1187857) (lf 3506557) (lf 13153894436) (lf 1187857)) (node (lf 12416639145) (lf 6641530507245635469328) (lf 12416639145) (lf 12416639145)) (node (lf 119311307530437) (lf 9372062982216054931510) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298276040563618513108) (lf 909801896485879816) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 50029859659787) (lf 878300893853155356) (lf 7453367402570055188518) (lf 50029859659787)) (node (lf 12819292319) (lf 6862900449926877265948) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357961242) (lf 9127075848) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180221) (lf 747674510937079820) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 100067236438178) (lf 900814494413422636) (lf 16509747304) (lf 100067236438178)) (node (lf 40136939708425) (lf 9372026939125384740892) (lf 40136939708425) (lf 40136939708425)) (node (lf 106390194915959185433296928) (lf 141303619682330) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211543) (lf 1125977980355887118) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1089541) (lf 3359007) (lf 9224480000436622770190) (lf 1089541)) (node (lf 101166412513416) (lf 981880387217866798) (lf 111057654333490) (lf 101166412513416)) (node (lf 50032947060747) (lf 9371765731446508404766) (lf 50032947060747) (lf 50032947060747)) (node (lf 1990891) (lf 11141128230) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3277139) (lf 891803990382395418) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 954875284275494988) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966972559) (lf 9297996777246626889772) (lf 14966972559) (lf 14966972559)) (node (lf 17114734767) (lf 115459526295634) (lf 17114734767) (lf 17114734767))) (node (node (lf 14161207443) (lf 900827137522073616) (lf 107759119400996) (lf 14161207443)) (node (lf 12752224443) (lf 7822230214356251344912) (lf 12752224443) (lf 12752224443)) (node (lf 16577716435) (lf 9371864833728054919240) (lf 16577716435) (lf 16577716435)) (node (lf 113643749955258445145505848) (lf 137448081276936) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 34636696870935) (lf 819744752982736926) (lf 1062940778773151782) (lf 34636696870935)) (node (lf 1548473) (lf 7600833263271384809500) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 17248124940) (lf 6241820749) (lf 6241820749)) (node (lf 2105473) (lf 891789699013197836) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543577607) (lf 3506477) (lf 747680008495218710) (lf 1543577607)) (node (lf 129754989961356) (lf 1080962877555081268) (lf 1126034055449444402) (lf 129754989961356)) (node (lf 51132458688581) (lf 8043735266125826129950) (lf 51132458688581) (lf 51132458688581)) (node (lf 581671) (lf 13288874054) (lf 581671) (lf 581671))) (node (node (lf 112711552966797) (lf 3285391) (lf 129749620244506) (lf 112711552966797)) (node (lf 65425170161703) (lf 981901277938794580) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027448465) (lf 7600896326860307644468) (lf 14027448465) (lf 14027448465)) (node (lf 16174948529) (lf 630578717978099720) (lf 16174948529) (lf 16174948529))) (node (node (lf 1252017190694215686) (lf 774708756306296856) (lf 1108000964973576228) (lf 1252017190694215686)) (node (lf 8389107741) (lf 6641539518842936737816) (lf 8389107741) (lf 8389107741)) (node (lf 5973385289) (lf 9372026966613175435342) (lf 5973385289) (lf 5973385289)) (node (lf 1702428837122097210) (lf 1107960283043528712) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 999903581619609750) (lf 1144003926154002462) (lf 108864805060676) (lf 999903581619609750)) (node (lf 46734412161093) (lf 9150395794262824747036) (lf 46734412161093) (lf 46734412161093)) (node (lf 9298154428528259072156) (lf 88520215904270) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3350935) (lf 882783596853886990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3506487) (lf 909809593067388950) (lf 40133852274697)) (node (lf 3288719377) (lf 1116992774085738550) (lf 909835983359918150) (lf 3288719377)) (node (lf 130306155323589) (lf 8043618178033072422952) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250187) (lf 16510099574) (lf 16846250187) (lf 16846250187))) (node (node (lf 81605370723245044590043142) (lf 3506553) (lf 1126015363751493658) (lf 81605370723245044590043142)) (node (lf 1515577) (lf 1135039058432458864) (lf 1515577) (lf 1515577)) (node (lf 14698569875) (lf 9150566944242804670516) (lf 14698569875) (lf 14698569875)) (node (lf 139104933028083) (lf 675614714251886600) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 828750302635278472) (lf 1116982327987077144) (lf 135251071254566) (lf 828750302635278472)) (node (lf 8523341883) (lf 7379535382582227583000) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 88520216551438) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 747674506507878412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1315079681179164676) (lf 981877088682983464) (lf 13556842570) (lf 1315079681179164676)) (node (lf 8412670170696942895236) (lf 8043681221830785957916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587343) (lf 141297311350806) (lf 17114587343) (lf 17114587343)) (node (lf 3375377) (lf 111060204470286) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261243017) (lf 3490121) (lf 8707809041183276679190) (lf 110512261243017)) (node (lf 11879653521) (lf 918844286085726280) (lf 1126035154961088616) (lf 11879653521)) (node (lf 100948774286038799349235726) (lf 7822203208151649861676) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091597) (lf 1098986069003108385) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44533509398537) (lf 3408255) (lf 852004) (lf 44533509398537)) (node (lf 12416622745) (lf 8043483056850111528976) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319301) (lf 7822338323837052616762) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298262528114529304756) (lf 91268592222216) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10404368998033204142090) (lf 900809546141335580) (lf 9076680881059448520742) (lf 10404368998033204142090)) (node (lf 17114325151) (lf 7822131141761518780444) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139083) (lf 1157532865501102088) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345131228) (lf 108861046964236) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 22542605918217) (lf 927836092177694764) (lf 137454792163436) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 6862963501421172195358) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105567) (lf 1318948) (lf 2105567) (lf 2105567)) (node (lf 3375385) (lf 9002893891570336563214) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 141837671120900) (lf 3522841) (lf 909805197034340366) (lf 141837671120900)) (node (lf 57728185999397) (lf 1080958479508570156) (lf 945863679390810162) (lf 57728185999397)) (node (lf 119310502125705) (lf 9297933719155262193694) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810593) (lf 107762944606244) (lf 1810593) (lf 1810593))) (node (node (lf 900812294652559497) (lf 3293515) (lf 294938) (lf 900812294652559497)) (node (lf 168229171789875) (lf 954873085252239432) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448519) (lf 8043591158634331406380) (lf 14027448519) (lf 14027448519)) (node (lf 130307497500845) (lf 945864784204152902) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 82209907429036952849055752) (lf 734170311808974864) (lf 107756703334436) (lf 82209907429036952849055752)) (node (lf 9150418326558640242840) (lf 7379409277394614468624) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1098999269854716114) (lf 8043708259921224646714) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672243) (lf 747672311913824264) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 4093878299) (lf 954870333855924252) (lf 8707755006783841157158) (lf 4093878299)) (node (lf 1056831) (lf 9371657643955939688476) (lf 1056831) (lf 1056831)) (node (lf 9224371956933029675210) (lf 1062938031873163272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089087) (lf 134149814779916) (lf 2089087) (lf 2089087)))) (node (node (node (lf 106501) (lf 3522847) (lf 82466727821334) (lf 106501)) (node (lf 59926672416805) (lf 878301994975412276) (lf 115455700910130) (lf 59926672416805)) (node (lf 120410416455883) (lf 8043618172535514284062) (lf 120410416455883) (lf 120410416455883)) (node (lf 1597603) (lf 909818394999078950) (lf 1597603) (lf 1597603))) (node (node (lf 24740957888517) (lf 3293535) (lf 13153894426) (lf 24740957888517)) (node (lf 16376103093) (lf 1135019267223158860) (lf 16376103093) (lf 16376103093)) (node (lf 7583965263) (lf 9298113870836938735660) (lf 7583965263) (lf 7583965263)) (node (lf 139654084772046) (lf 141303082745960) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 5704687641) (lf 954852740864573456) (lf 945864778902454308) (lf 5704687641)) (node (lf 16778772667) (lf 8043681215233716191248) (lf 16778772667) (lf 16778772667)) (node (lf 16577716423) (lf 8043735291414593568844) (lf 16577716423) (lf 16577716423)) (node (lf 136905641107641) (lf 1107960283043086344) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 34636696838159) (lf 918823944785068062) (lf 9224471006431507546150) (lf 34636696838159)) (node (lf 1515681) (lf 9371720694350722990108) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 141296640262156) (lf 8389369885) (lf 8389369885)) (node (lf 2105599) (lf 9076861010750892507148) (lf 2105599) (lf 2105599)))) (node (node (node (lf 4764852231) (lf 3522863) (lf 10066739222) (lf 4764852231)) (node (lf 1360121175480778766) (lf 837769597188259894) (lf 945863680867319876) (lf 1360121175480778766)) (node (lf 100344827939109294114947084) (lf 9298239963929923944478) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121032745) (lf 14094180434) (lf 8121032745) (lf 8121032745))) (node (node (lf 7527046286980775231620) (lf 3539313) (lf 107759119400986) (lf 7527046286980775231620)) (node (lf 101717107859607) (lf 1135023667417153620) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027399313) (lf 8043699249423435006004) (lf 14027399313) (lf 14027399313)) (node (lf 16846348531) (lf 639585915622244360) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671562903) (lf 878301993096364056) (lf 1099008059235991588) (lf 10671562903)) (node (lf 12685058221) (lf 8043492068447412797464) (lf 12685058221) (lf 12685058221)) (node (lf 8120901657) (lf 9372081013107238862932) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140411) (lf 7231763265011608305676) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 270365) (lf 819747502097350696) (lf 134153572876356) (lf 270365)) (node (lf 1459212463588810756) (lf 9371765730346996776988) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523604047) (lf 945844441963970574) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 1125977980355772430) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 1107967979624480790) (lf 79791760605869319544422404)) (node (lf 3288670225) (lf 900827140340645946) (lf 9224317901636362715206) (lf 3288670225)) (node (lf 130305886822541) (lf 7822338313941447966760) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 107762944606258) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113811198713999) (lf 3277179) (lf 882796790993436708) (lf 113811198713999)) (node (lf 3825639465) (lf 1144052856904466556) (lf 3825639465) (lf 3825639465)) (node (lf 48933972369477) (lf 8043618185729653817398) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028053) (lf 74773770223624) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 17044376608779) (lf 878288799225069596) (lf 945847186716246054) (lf 17044376608779)) (node (lf 8523341871) (lf 9372026936926361485336) (lf 8523341871) (lf 8523341871)) (node (lf 67626341195851) (lf 137449759055994) (lf 67626341195851) (lf 67626341195851)) (node (lf 114852675792889672658288700) (lf 76972793561100) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691323431) (lf 1144006675268616232) (lf 14093713490) (lf 3691323431)) (node (lf 4899528711) (lf 8043708243428550230044) (lf 4899528711) (lf 4899528711)) (node (lf 778321) (lf 10804936730) (lf 778321) (lf 778321)) (node (lf 3522833) (lf 135249460641806) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3293467) (lf 9002956941965119864846) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 819750800632234030) (lf 909835981346619442) (lf 89464347826477860678582280)) (node (lf 7969930299079227113608) (lf 9297942726354516951070) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105553) (lf 17247830052) (lf 2105553) (lf 2105553))) (node (node (lf 5033271307) (lf 3490125) (lf 6979616794) (lf 5033271307)) (node (lf 4094074931) (lf 1080973874818842696) (lf 4094074931) (lf 4094074931)) (node (lf 13893198023) (lf 7600878308063751618604) (lf 13893198023) (lf 13893198023)) (node (lf 8855504637150434525356) (lf 1107994370789785670) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 97316510998665) (lf 756694357259911184) (lf 6979731492) (lf 97316510998665)) (node (lf 34638576115739) (lf 9297870661063897497616) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564352199) (lf 9150566947541339553850) (lf 14564352199) (lf 14564352199)) (node (lf 140204444672183) (lf 9127215112) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 121508719730829) (lf 1134996726765027356) (lf 7748542329347709157414) (lf 121508719730829)) (node (lf 1056817) (lf 7379454319987958022172) (lf 1056817) (lf 1056817)) (node (lf 1126020867820241098) (lf 725162012774154252) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14093889002893308837950) (lf 1098955282677383180) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 565253) (lf 3309861) (lf 82470351699990) (lf 565253)) (node (lf 90673421238059478307602444) (lf 918833290969448500) (lf 134148204068914) (lf 90673421238059478307602444)) (node (lf 8634058124478226456770) (lf 9371783745845017919518) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443547845) (lf 409633) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835723) (lf 3440993) (lf 851994) (lf 112711552835723)) (node (lf 31339772796951) (lf 954876383787122766) (lf 31339772796951) (lf 31339772796951)) (node (lf 5436448785) (lf 9372080991117006307372) (lf 5436448785) (lf 5436448785)) (node (lf 139653681889454) (lf 1157559260491448428) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 1243039680132481028) (lf 1116982327450206224) (lf 945866977925742628) (lf 1243039680132481028)) (node (lf 4094124061) (lf 9372026932528314974224) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568621060294) (lf 9372026965513663807564) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1153058410315055288) (lf 8707745983091911983112) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86441664369572614550798358) (lf 954852741804097566) (lf 13556596786) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 8043564128240474112028) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 88520215707662) (lf 14832853149) (lf 14832853149)) (node (lf 3162371) (lf 945833992576516110) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3277107) (lf 115458787917846) (lf 1122313)) (node (lf 12819226791) (lf 918841538581725238) (lf 1098986069003403332) (lf 12819226791)) (node (lf 114912724082829) (lf 7527046293573482151976) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129453998121) (lf 2105448) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 17043571204103) (lf 3342709) (lf 945864778902454298) (lf 17043571204103)) (node (lf 135802505322647) (lf 1080983770423492698) (lf 135802505322647) (lf 135802505322647)) (node (lf 185823505580115) (lf 9150512901047276126260) (lf 185823505580115) (lf 185823505580115)) (node (lf 2007157) (lf 639585917232857096) (lf 2007157) (lf 2007157))) (node (node (lf 819742003801809042) (lf 900827138058944536) (lf 107763280150566) (lf 819742003801809042)) (node (lf 16980091053) (lf 7527046284777389129752) (lf 16980091053) (lf 16980091053)) (node (lf 1777817) (lf 9298276025712291807322) (lf 1777817) (lf 1777817)) (node (lf 140204578660539) (lf 82472767504396) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319069) (lf 900812295390167080) (lf 115462009143366) (lf 1319069)) (node (lf 125908377215173) (lf 7822257242551085383708) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827035) (lf 1098966829294845966) (lf 1827035) (lf 1827035)) (node (lf 3260681) (lf 7748380186566983991310) (lf 3260681) (lf 3260681)))) (node (node (node (lf 110510650499205) (lf 3547567) (lf 8707745990788493377558) (lf 110510650499205)) (node (lf 11879702701) (lf 954865386523361338) (lf 1098993765584797778) (lf 11879702701)) (node (lf 8707800064226900869260) (lf 9298140890235679752232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 891820489163980868) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 927837190414786698) (lf 3416479) (lf 1107976775717404708) (lf 927837190414786698)) (node (lf 8120639529) (lf 5829873768000938803216) (lf 8120639529) (lf 8120639529)) (node (lf 64327672045637) (lf 9371900852629469298742) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461493) (lf 74770146426888) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 50029725442059) (lf 878296495806578716) (lf 1107976775717503014) (lf 50029725442059)) (node (lf 12819325087) (lf 6420178592157042720796) (lf 12819325087) (lf 12819325087)) (node (lf 50033349713947) (lf 725157614459142152) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245789) (lf 747674507313201164) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 819750800968704162) (lf 878300894926897196) (lf 137453047332946) (lf 819750800968704162)) (node (lf 44535120453701) (lf 9150566931048665137180) (lf 44535120453701) (lf 44535120453701)) (node (lf 761937) (lf 141301337702426) (lf 761937) (lf 761937)) (node (lf 3293461) (lf 1062927584633176078) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335443) (lf 3440925) (lf 1107963581578412046) (lf 1335443)) (node (lf 828759099802173576) (lf 918829992434565166) (lf 1098987168514752562) (lf 828759099802173576)) (node (lf 972891882211803272) (lf 8043591150937750011934) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1990885) (lf 141304022384676) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3162451) (lf 137447141048346) (lf 9597722763)) (node (lf 7852171315) (lf 1144024267454660680) (lf 7852171315) (lf 7852171315)) (node (lf 14966972615) (lf 7600896322462261133356) (lf 14966972615) (lf 14966972615)) (node (lf 17114734827) (lf 141300801011786) (lf 17114734827) (lf 17114734827))) (node (node (lf 7674638256168252850316) (lf 819744752043212816) (lf 891820483057057828) (lf 7674638256168252850316)) (node (lf 11585104751533025091634) (lf 9371720687753653223440) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564253847) (lf 9372026955618059157562) (lf 14564253847) (lf 14564253847)) (node (lf 1144050661371822262) (lf 115457848393736) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 990895282853224588) (lf 783715955963707422) (lf 9002956955159259398182) (lf 990895282853224588)) (node (lf 1564849) (lf 6641602571436743295004) (lf 1564849) (lf 1564849)) (node (lf 6241869901) (lf 141296639705100) (lf 6241869901) (lf 6241869901)) (node (lf 17114783967) (lf 7748515293456293724172) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 13221601413) (lf 3522857) (lf 7231871356900223533078) (lf 13221601413)) (node (lf 129754989985965) (lf 954870335466537012) (lf 1108015258624950322) (lf 129754989985965)) (node (lf 8634058124478159274122) (lf 9298077834343338311710) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 860199) (lf 13154656324) (lf 860199) (lf 860199))) (node (node (lf 112711552868493) (lf 3539297) (lf 16778215450) (lf 112711552868493)) (node (lf 30239992635415) (lf 1135020366734786638) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027448525) (lf 9371765743541136310324) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279994892218925104) (lf 630578717038575624) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 30238650343447) (lf 734173610880778264) (lf 1126010965704917028) (lf 30238650343447)) (node (lf 8389107765) (lf 6862891440528599253016) (lf 8389107765) (lf 8389107765)) (node (lf 1108007568620961942) (lf 9150539936938691559502) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 69827377979451) (lf 945830695518486536) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 122606218043535) (lf 1080953531370700830) (lf 16375513138) (lf 122606218043535)) (node (lf 1663171) (lf 7600869292068403839004) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 9529729038) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 747675606019506190) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852209159) (lf 3359031) (lf 135249997512726) (lf 40133852209159)) (node (lf 1450033) (lf 981884785264377910) (lf 9076897070334237114436) (lf 1450033)) (node (lf 130306960629963) (lf 7379508369780556333096) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906726091) (lf 16375881844) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789794823) (lf 3424633) (lf 1126008766681628698) (lf 43432789794823)) (node (lf 1107989974287310998) (lf 1144034163059310682) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14698586323) (lf 8855392017465150701620) (lf 14698586323) (lf 14698586323)) (node (lf 68727329169461) (lf 675614713312362504) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094462601) (lf 954870333587488792) (lf 11140923430) (lf 101715094462601)) (node (lf 4228341815) (lf 9150395792063801491480) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 9372081028500401651824) (lf 16711885001) (lf 16711885001)) (node (lf 9298289549712696230074) (lf 945832893064888332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29140078370853) (lf 927833893154439208) (lf 135253218738246) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 9297996768450533867548) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827023) (lf 10805755926) (lf 1827023) (lf 1827023)) (node (lf 3326221) (lf 9529868302) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92919001391241) (lf 3293509) (lf 891795196571336726) (lf 92919001391241)) (node (lf 11879686313) (lf 1116994973108994106) (lf 1099008059235991656) (lf 11879686313)) (node (lf 1695823) (lf 6862972516317008347180) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 107762944901188) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9346855575561) (lf 3539325) (lf 13288128548) (lf 9346855575561)) (node (lf 12416639129) (lf 6862891436130552741904) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771155) (lf 9372080996614564446262) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040563618513076) (lf 74773770305544) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 50031738740763) (lf 819744752848519196) (lf 7748515307749944885286) (lf 50031738740763)) (node (lf 17114325175) (lf 7379409283991684235292) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608357357895706) (lf 10805641224) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664527069) (lf 8707610877302113878028) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1384489) (lf 900827139401121836) (lf 16778215528) (lf 1384489)) (node (lf 57729259986953) (lf 9372080982320913285148) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827037) (lf 141304022384666) (lf 1827037) (lf 1827037)) (node (lf 3227927) (lf 7748515294555805351950) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 872488965) (lf 3408159) (lf 10066542614) (lf 872488965)) (node (lf 828759099802173576) (lf 981891932828155950) (lf 1062960569982206002) (lf 828759099802173576)) (node (lf 1486237360290627659) (lf 7379535385880762466334) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1925315) (lf 17248337958) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932939) (lf 3293523) (lf 945847186716147738) (lf 42333143932939)) (node (lf 12617973941) (lf 981896879892283468) (lf 12617973941) (lf 12617973941)) (node (lf 8191291231262545068174) (lf 7600977387255553949740) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16174932143) (lf 141301337882706) (lf 16174932143) (lf 16174932143))) (node (node (lf 14094090387) (lf 918823943845543952) (lf 1062957271447273508) (lf 14094090387)) (node (lf 137451705696443) (lf 8043591143241168617488) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967005335) (lf 9298140907827865796680) (lf 14967005335) (lf 14967005335)) (node (lf 113643749955257345633878072) (lf 882780298319118344) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52228882915351) (lf 837759151492251678) (lf 1098969576328986662) (lf 52228882915351)) (node (lf 1548465) (lf 7822194192156302082076) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 88520081686540) (lf 8389369941) (lf 8389369941)) (node (lf 1056895) (lf 909804097522712588) (lf 1056895) (lf 1056895)))) (node (node (node (lf 2617319431) (lf 3522861) (lf 8707610882799672016918) (lf 2617319431)) (node (lf 1062952877965025420) (lf 1116991674574110772) (lf 1126035154961088562) (lf 1062952877965025420)) (node (lf 59928551710789) (lf 8855419026968287068190) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121098345) (lf 17248600134) (lf 8121098345) (lf 8121098345))) (node (node (lf 6346382602072256233604) (lf 3408241) (lf 134148203626522) (lf 6346382602072256233604)) (node (lf 65424633159703) (lf 981901280086278228) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 7822257255745224917044) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011597390000) (lf 7231754255613330292744) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1252030384833748998) (lf 783715955561054232) (lf 1126015363751493668) (lf 1252030384833748998)) (node (lf 12685107381) (lf 6715326495137909162008) (lf 12685107381) (lf 12685107381)) (node (lf 8120901717) (lf 9298276019115222040654) (lf 8120901717) (lf 8120901717)) (node (lf 1702429936633724986) (lf 639588115316588556) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 999903581619609742) (lf 774711505823563816) (lf 111063828348996) (lf 999903581619609742)) (node (lf 42336097181701) (lf 9297969746852769595420) (lf 42336097181701) (lf 42336097181701)) (node (lf 1826911) (lf 882794047180668942) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 891790796242845710) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926016521) (lf 3391803) (lf 945838390623223830) (lf 40134926016521)) (node (lf 7583703087) (lf 1135007172595253302) (lf 9224281872839343685702) (lf 7583703087)) (node (lf 114912724033677) (lf 9297996775047603634216) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 17248993398) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044522893318) (lf 3539321) (lf 129749620686874) (lf 81605370723245044522893318)) (node (lf 3825655861) (lf 1144046257687216240) (lf 3825655861) (lf 3825655861)) (node (lf 16309182611) (lf 9298140896832749518900) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576213) (lf 7305586267904576503816) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 972865490711134344) (lf 1134996726496591896) (lf 137450094542886) (lf 972865490711134344)) (node (lf 4228309039) (lf 8043618169236979400728) (lf 4228309039) (lf 4228309039)) (node (lf 51133398212635) (lf 10805583898) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732084829) (lf 9395535884) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1315079681447600132) (lf 981891932425502760) (lf 129755928952906) (lf 1315079681447600132)) (node (lf 8412670172895966150788) (lf 7600977378459460927516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14966972575) (lf 10804822042) (lf 14966972575) (lf 14966972575)) (node (lf 3408145) (lf 115458251046926) (lf 3408145) (lf 3408145)))) (node (node (node (lf 756688309946753156) (lf 3539273) (lf 9002956946363166375958) (lf 756688309946753156)) (node (lf 16174686377) (lf 918844288233209928) (lf 16174686377) (lf 16174686377)) (node (lf 12322848423588720623630) (lf 6862999537914772619308) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104396091565) (lf 1098986072023400516) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 82208726765350394861289480) (lf 3441023) (lf 15838576676) (lf 82208726765350394861289480)) (node (lf 16711622837) (lf 9371648630159615164432) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771141) (lf 8043699252721969889338) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040562678857908) (lf 747672308289945608) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10404369013426366930954) (lf 918823944650850332) (lf 9224254833649393369126) (lf 10404369013426366930954)) (node (lf 9371806279240076607646) (lf 8043492070646436053020) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066955) (lf 1157533965012746248) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872513900345131196) (lf 111060070252556) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57727112241189) (lf 954857689941966892) (lf 135256305746036) (lf 57727112241189)) (node (lf 114912455614661) (lf 7527046288075924013086) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826977) (lf 2105380) (lf 1826977) (lf 1826977)) (node (lf 3408153) (lf 9076680867865308987406) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p38329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63408185f50346032c9a18c1ca6d74c2c0279369875a0ea4110530b8f4e1eac67a87ad19e60eb41d4930b0c9a316c9b48220a6bb1e9c3d68cf30f5233dc3308df50c0a0ebc1d18da901464d729b4c7a70f5a33cc3d58cf52616193462d807b164201f45ad936f26da18141d783a326d24dac9b98c9101424d729b9cdf5075a0e8c11f536b8f521e9c67b8df50f5a33cc1d683a31b52198c11f8c90a6d31e9c3d68cf3096a1eac67a8547039218141d783a3013a041c3f087e30f821f0c4008869116205540d58193178d06ae09987a90f4e33dc3ce85fd075e0e6c2d3833d0bea0e440d581bd18394c2e6fa87a70f5633d43d68cf30f5233dc5308a630c1e182c30293710cc619846488ceb26ee4dcc9b4846b08ea026404e80b7017a2c845e381cb04d6169c19e8e970fbe1efc40a818d261614142a38b5b09b24b0c9b553778f4e1eac67a860b075e0ea4178936f26eb05945ad53739b0a1e9c3d58cf519de14fc3d48cf70da21e7438f88d70f821f843d68cf326e219846758663192237d41d683a326da08fc74bc09d016e2c840e58e96a6e337d4753536f85de0bc462d807d16b54db6134826b18b601ec590536b8c160ebc1d48164a6d337d43d387ad19e61ea467b83cb26c733ac3308ea6a61737d43d387ab19ea1eb467987a919ee1e74307860b0c0a0ebc1d1850d03261b3c5e3871f26c6061446b86630cc21f046488ceb0fc211d405b8b2104d63a5e25a81069beb1e9c3d58cf50f5233dc30586051bea3a5c316862b1d561b442868cee9d2f194c3d387ab19ea1eb43d4860b0c0a1a2c74b930b0a7e150c6778ce9079614129b3c26b096a1ada9b2c3370ed54c2e74b87ad0f52194c345868d0f4e18141d783a326ca4d9c9858bc6a6cf37d432f87a70f5633d43d68cf30f5233dc3ce860b075e0ea42d3833d0ed64d8c476838d05de0bc43df8c5b16b622fc0b286b700fa12c467453658f4e1eac67a87a919ee182c30286cf0da2141c6775363867a169c38f876b26c323549afc8ef11d93a7e30783af075a02dc08d47bd90f24aec0ef41d99c1e39e401687bd03b121de4178831915221da3dec8310f7a0f2274bc7ad0f52194c34687a70f5633d467b8a6114c60ea474b92ef196e1b4c72c4e978d8a18a26fac7a70f5633d43d6863f19e533c674b8ead0f4e18142fe85871d3e15b46784ced99da172460e4dad8f4e0e8c30283af032e2f1c6d681851be94d760ca8bc68eab19643aa535b812610829acc7ad0f52194c345535789aa2276003889d117a1ed29aac60f0c1600dc0198416a6a7001c03387af0f9723843e5528585364a129a8c56d09a54d3e32483c6a69b1e9c2ee8612a6970dbc0df534986be0b7c1c85347a68e0cc41968ba4a68f2e6419d8bd6a68b0e4438e931110cd4cb625f932ca62f17f43d39316a6870e6c2fe81bea67f17d499f878aa68317d4967933fa60a22aa99ec34926654cee1dc853091f31f2447c92cea67309c40f6821ea66f4c1c3c7533586864cce0e78192a5070e941ca9282a6631b0c314532f84de08ea996c3cb081d4cae2a88506a6330ecc25c85d1264a4c6430984270aa20f7a97ac7ad25e94ca62fe85ff07614c9e1e585b108d91afe3d686bea64b16a42d583dea6471b1c969532190ca0e4298cc4b92632184a98fc6cb0b194c761d983dca60f4c1c1c8531b83aa085a0ddc1cd03754c66200849ea62f127c32d86a8a62b1f1c45b531383da0b4a988c7c111ad4c3e2fa881511de22b2986c865107323bc41c530b817a0652459c7c5116617d2984c5f9093d223e45a888ea60f218c982c8fb11f14c0e21385888feb238c3fa5301842e4bfe0ea81f4a5fb44fc2b79136a5f7155c39752f99136202e468880aa5ef180420b52f5898a1afa979c6550d25365e6cb8d950761385e13b83470469385670a8e170761215646c8854a5e31b1c31452ef868e0a820aec1d102b906e60e681b8a5db12fc975c3cb082d4ba640d83910f8a21aa973c7950d5d4b967198e310761387e70d8e1f07614b8e1b5831ca57f135495f87f4a5c318b4314416383a215640b152df83a2058a96ec1cd06de06e296dc42325b3220c44d52d787660edc7ca52d591a21f6a969c6590c514b463c886590d4d1e3e3cf85c70f1d4b3e3cf878ea59b23bc40a52cb8f4a1ad4964c3911182230c43452c79136239646888e4a58b18dc8d9489191f6224244fc4d30f73227c36d87b911991fe645e87f8a587183c302801b006a00cc23a52c1875a0e8c01b823ea53f4a7c21247b38f66001a954c09725511ef63de88788f6f001c3dc87b69013066c0c080df10121f6647187d8a57f238c44c488391a2220a438c87111c2212a95ec03103bd4aee3de8830a5730edc01b845507bd4ade94a8896a51b001c94681de8fd323843f4417f811a06140bf52b58da61b44959c2872556134a958c8a9113d4abe45e889ca55b135414492ab913e22a442852a9806e006a953c185004e04c2952c84b1053238441452a3852a0a1a427c8bd109d4a86211929f800e220c94ec8d10f654a6e01881daa52f4a5c1e248879152221a94cc43f08454a5e440929591c221c2949c097021203ba948c1dd251f001c946c82911c21eba945c02d012a08ac2219289830a02b2943c09700354a1601681dea507075412a5281896209a432786b4a4ff0eb41d481ed0431) (ReplayFast.packedGroup 6 0x41a698c7c50f5a1e9c25784b300ea348c1e58d309cf71f143d687a7075a0e8c1318235195539e603b807918c501ce1d783a90f4e1eb43d58d5502462d9c305816105d61ea46ab879d10ca207c19e81c70f8a183c1d68185028e052462481ab06c206b41c880cb01f2045c597407180e601c46314835918620d2738c39102aa219c400c8d9100137d643383908f8b1e9c3d687c516ce18141d783a310ee338c091819317e936c698683909a2f1eb43d3860f262e1ab240ec80111b21f823e2cd65028635fc6b28133013a1eb43d38adf15c20ebc00d8097013235f49a18bf5189236c43e2814903551f2612a86a88f8b1ea43d387ad1aae0cf42d381c70f3a18142fe83611a2e0634409881b0f921f1440e88f5035e1d9c2e287330b1a353268bc7a70f5a0e8c1cd8169063a345a42bc8fb10ad36c63d387ad0f52355c3d58d551b5b0ea41d186cf0da60a8c6714d7f8c160ebc1d4803302c935f630283af0746064a6b2c3af0752182c0b04d63838e05ac2e28d3da61e0632698c7ad0f4e183c30283af075a0e8c236842b013610a46a68117032a4d0c69e8b2f17ea3124069816b1b6134be46e88b5100934b604d801a99d3193c6744d1d8f5a1e9c12886a899d7052496f4c6b8da64d923e0cc6b0f8239c41fb8e7898c71eb43d38c630c9633aa631c7ad0f4e318c6914d0399ee22aa3f1c5f51002236445747c38f861f8a452c7c7114933de47d881c99eb194c3544cf38f561ea43d386c10e2e1bdc155828b19e31344955828499df1eac3d4861b0c4a1bda650c1d5043131ae3e083fb18d5298e3d687a90f4e298c6508d5699db21ec6574ceb8ca231ca596cc750c962cb2631c64d18c533a602f8d84994319946574a638f5a1e9c5314c6b87ea3a2a596c0611b09298e3308667195522fe13283c490ef0ea41d1829e902b0f24132c87703b907d63e387e680eb07d443d81f50f4e1eac69887a91a661eb46978605075e0eb41d483a31942198c753864b0c9a34746358221009e01ec03a8b2d102a2f940ca87ad0f4e34bc59684b503ea1ea46998ca10cc6358c19d82650f3a02740618a63020e02643ef88bf0f7e23b43b24cb785560a12648c64d1c9d316e3d587a90c16181437b86f90d8a1412445c60f075e0eb406480c7012e04620fac1f50f521eb44458690983b0f145adc87703b507d63d487ad0cbe1e9c3d58d311a6634bc3ce8605075e0e8c04e8b5b009e298c0fa8cc9066e2f1c7558d650c96193468e8c6b00f62cb413584b5020e1f7c3df88ed0ed6169c0c98be4978f1eb43d587a90c561bdc30e868a83eb07d4315935894c71eac3d38d310f52298c6994b5b8f561e9c69887a91a662d6c531c6d314c633225adc7a90f5a1eac3d38d311a5e0eb41d4822118d61934755862b0d16195432b88bf1d592c863e188c094c70ea41d18694917f1ccc3d387a91a6618142fe83a307360c8c2c68d030e7234b234ac6cf05511a4634a86150d21222e1d683a3046921ee1d683a3046d20560c182230cc602840648da88f8335fc6be83f31b091bfe38f83fd11b6230c43d46f98dfe185c37c41d9806a08820d5c7a70f5a33cc3d58cf50f5233dc0d58c910cc607646fa88bf1d5d07d61d483a3055106ae3d387ad19e61eac67a81f519d2192c6fa87a919ee4d8c3d387ab19ea20545ad82f1039207d467485430f5a33cc258888b26e602f405b8bc7164209ac74b87e10fc61f043e1880110d222c40d5815491af1f1c41b488b8f4e20545ad81f519d2013c02e8e9f164120563d387ad19e61ea467b81d91bea235c757866119d620544458a6114c6182c30283af0752143428381612582047400d80af1b59235e0ec87a70f5633d43d48cf7117f0ea41d186d3055232da40ac7a70f5a33cc3d58cf503ea33a43258df50f52235c67b41d98d9e222c27287a70f5a33cc3d58cf503ea33a432585431bea1ea467b860f0c0a3a9c3318661192233ac45f8475013a02dc05e8b21178e205417782eb03b122fe3d387ad19e61ea467b8df50f5633d40fa8ce90c963a9c3308ceb11160ea41d184fd0c5e22fc22a8cf10d860a7c37b48bf8f4e1eb467987ab19ea07d4674864b0c0a0ebc1d18da7032e2f1c0c28df291171e9c3d68cf30f5633d40fa8ce90c9637d43d48cf714c633bc368888b117e4b0446bcc910cc63a9a45fc3dd0c5e3aaa445c7a719de18143078df50f4e1ea467b87ad19e607d4674888b19d611d404e87ab19ea192c1d483a31d4e198c64880b7017a2c845e388d705d60a7c65b488b8cc20ef473d41f5a6de0eec6fa87a70f5a33cc3d48cf726d633ac3308d63095a168c985804f0f5633d4530879d075a0ea4753864d18b6087c0fa935d013a112460e888b0f7e22b445f85f519da2c8413586b299db1e9c30783af075a046407380e319d94d763d3936b19d64c2c027860f075e0eb408d935d16414dbe985804f0c16183c20b536b8f4e1eb4679936b18b64c2c02787a919ee182c1d783a926de198c6488e9f1642016c9ba536f8f4e1eac67a87ad19e64dac62d864d26e14db604c801a983b4c2c02787a70f5633d430583af0752151c9ba48158f521e9c67b833d0b4e1eb467984b504d6072c3d58cf50f3a0ebc40a48d78f521e9c67b833d0b4e1eb467984b504d6072c3d58cf50f3a0ebc368853f102b1c7c46a88d70f7e1f0440a87e1115e)) (q (ReplayFast.packedGroup 6 0x1ea43d387ab1ab201c41d683a90442324463a479d96b60f1a07cc3fd01f201e43d487a70f563564038860b0c0a0eb41d483a30552064c672864d18ea0884201807d0a1a2da40938d4687fb1ea43d387ab1ab231cc038419380f23aac70787a90f4e0ea41d1887a81f3183c0c9860b082a03e43d387a90c1e0eb41d7819302322cc43d58d5900e234943258dcb1b0a03dc6d342ef88aa084604c80c081f31ea43d38d7d17ee027430783ad075e064c08c8b310f563564038860b075205945b480f90776084420a8d248423151c25a826b0396192c02e810707fa1f9c437887e81f31e9c3d483af0752182c0b28b6900f2181428680f883271ea43d387ab1ab201c41d7860507460844325864d1a4a31d403e8b69032601e43d487a707520e8c17744ef80fa2da403c87a90f4e0ebc30283a90746065c177c2a917ee048c672421189de201c03887a90f4e1e741d7860f0c1617f41d6840d04221ad425a84a7095a2cc46a08d33022e115424f421189de01e47558807009e1ea43d387ab1ab20ea41d188c1118e230c437883710ee2da403e8c7505de084443dc2a90536339243bc80311b635843d487a70f5635643ce860b0bfa0bc42a3871d02aa1c040998536900f01c43d487a704d209ac63a807b166113be02780790f521e9c3d58d5900e21e7469284b10a8613bc5b48eab100e0ff443e88b5118a1ad4940826b18ea01dc598480780f21ea43d3860b0c0a0eec2798876900b01e43d487a70f563564305860507520e8c154850d19ca1b546a344ef8f521e9c3d58d590f3a0bc46928543009e21ec09981c902aa01c4258880710de22dc1d785fd073613bc2fa8805037e312a402cdcb034637ca277c0710f521e9c69284b1009e1eac6ac8543026607241788155100e21bc43f83fd07761e7440288b511ba1c7c03c860b0c0a13bc43b487b8f521e9c2fe839b075e07046258dcb1bba066c6f948778a1a351a3f2c8c50dff22d43f246f384d612d40814079875e18141d181930f4e1ea403c887719c903e60928d4680f31ea43d38bf70de61b3c3d58d5900e21e741d7860b07520a2c1758c5b0df20eec0918b6902ca013c07c8d2507962f1c03c40f98962192c2a186fe80f31bcc62d83af0752182c0b280350f521eac37c87a717ee0f2c03c8d331662028c43d80c901f11bce3d487a70c5633b43d387a919c61bcc672862f075e18141d18a630326222a531c7a90f4e1eac6ac860f0c160eb41d48221082e31d46318b2e9117298c59682230c5618bc3078605111611ac04c80bf0f521e9c5fb8ce30de633943d58d5900e232bc692864b1c1e075c0918c7500ee2da2657c7a90f4e1eac6ac807100f6338c63a86f30c9a3394597c1d71c1d222e11187a90f4e1eac6ac80711a66222c06486651d4e192c3268d2500f631d2531c62f0f521e9c1d7860507462cbc5318197195e34cc07c80ab17ed2cb63d487a70f56356403883ad07524d546bf80331a4a2da41108b2c99c70e8c1d487a90f560a7c37c4cab824a064c5fb4c739a4a192c72740f98f5a1ea407c807498c30ea41d1829f19dd298e307860508da11d432b8a62989323d440dc8b510352fd6360862897b3100c0424865a6be21925d3c3d508e92e1e1d1839b06392d9e31786288f7f1efc5f98bd902ee2e1a3dfc7bf185e05ac6894b2f875a0e8c315823e962f379473283151c652bfe3d487a70c0a17f42c685890caa1b2c3a94ae191ee06c43e3c7c7104d298e3d687a90c561a320d5c7ad0f5201d43488a6303552b7e32682ef11db4b2435b47c580e21eac3d38d1b0c9a31823dfc17102d2311211dc315255906b63d687a70d4d06ae3d383ad074636a411d8195832a2bfc0558b16832b028c0528ba680e31eb43d38605075e0e8c3e28071032a2fd207dc403010103e63488a631b5101c63d387ad01f635146f2807102661eb43d3860b0bfa0ebc1d4839b037a31240b580f91a9903ee3d387ad01f604945b340fb80e204cc6b240f981f205845b340f98f4e1eb42fe807102661ea46ab87ab1aaa1e7430586050a8e0bc426b85330b161c043998dad067a169c3b393610e3501ce26b850480e31ea43d387ad1aae169c03887bf07521e743d58d5511da01cc32f8c6b19c60e8c19e86950ed501ce3e28d9d1ca61e9c3d687c507460eb411f8cab045637fa038c7a70f5a071c3e287ab1aaa183c1d783ad0ffe01c45b3854705e20554027811b165e016c03940718c160ebc1d481610f4e1eb443287a91aae0cf40e387ab1aaa1e740a38149189206ac172836100e20e42039d36918e501c63d387ad00e2338c40f81c70f8a1eac6aa860f0c160ebc1d683a902ca01cc59781171cf2032c6d38185035901ce3e287ad0f4e099c1318c731c2e32aa038c865103e1ea43d387ad1aae0cf40e387c50f5635543ce860f075e0eb4175812316ce01c42f285431a4635940a38149189206ac1b083910366032c08b8b2f00e61eb43d3860b07520e1413380f918e606cc03e8c49028e4b7a039c7a70f5a1eac6aa80710a86348c2f2812316ce0bac432881f0f52355c19e81c70f8a1e746c88147029231240d58361072206cc13380fb18e601f46b640718f4e1eb43d58d5502462d9c17587a91aae1b4c46a87df038e2b7c570879d0c160ebc1d4871f025205940b08d45009e01c40a1801b00e639e45978d311cf6) (q (ReplayFast.packedGroup 6 0x4dce1449371909e1ed2064c021005e3bc2062c0c9001203129b7c6cb09c6143c987536b890e383a9b3c3450f094d960198084a6c70be4396534ba69603029aec2bb05114d6631991388b0318cc93742db8d96003400b931d07be138c2a5858085b30b6c1ca82d8a6ab0304137934b869a08da2c0c58111154d2627e931ca687157427184e51b4f369c1e4532d805e1eea993c63321d54c9631784fd07bd4c561e28c6b98d6108276ec2b91db94bee97d84e2a62713142a8840ca61f15ec2c08612a61b18cc8bc530b8c5e0f6a97dc00b07bd4aae94a83c48783134444d889711064a542108c6b07814aa66d383c4a53b00f401087b4a5031094757d2d909a53aae32c88e29d4f13b42684e9f909e0a1a692c56f1a493a5e15d8da89d170afc02481409cf70cac43647d78fae21e273cc03508064c7270bc2f110d9383e1ff83ea9be7010476c4d238046348a6eed2af09a9372e41283909b5b22544534da9852a0a126d3d295000d364601387b69b0b04240414d7d8e321b626b6c153004200f409f87f90f69359601d87b69ac70aec6b0c7b71ab321441424d578d8619643ac87570f2a1dc41d84d55852e0a126a8c7410c5135362dd8351032d351e3c986a691ab23549af87669a8b12ec13f86be91b310fc27588d89a83082401181da9a670aac97f4d318ade0fac23b8d25884a4b644614d23807a1eda68dd2b1105d344e12881f09a070fac1f683c49a03126c1f54cef89da0a5c6784c6b87da11dc1f54bd98d861dbc3ab48d189d623425b3c295050a2b7e95281de91df00a40ed48e387661b0c5b348e18e3213b436c48d9805e0f22468c02f1197134495b83c8919311dc21248c38ade135245ec6b311732c8445348b78b56162a1fec1c507f922d61348ade87bb0ecc1ee48b18b36358a454c03517b121de3d0887690df1e8c635486185ea4c4a38fc7a30e3d1c763d1871c831b071c0c6478b8f3e1e2a3c6c79f0f191e263cf878881ff072c07f41018396040238dc7a30e351d963d08764820f072c08341038396040a35bc7a50d6d05560e481548ecf1e843b3476b8f421daa3b1c7a10ec51da63d087688d671e94359484790de211a41fc86f107d209645a88248f7721843dd485390c2214a408c86110211fc643087f08faf21843eb45cd91521732407c8a9101d1fee45487fa8fdf22a43f747d591521f523e8c8a90fa122564618894911b230c44648439186210a41dc8c31075216646c8858914723bc451485f91de217a457c8bd1195203645e880c8fdb22f43f648ad91a222e23e9c8d10fa509b6471826c8f9b238c3e648ab91c223222fac8b70be9229e45885f490d722bc2fa4869915a17d2424c8ab0be9173645385cc872321ac1c847af90d20e42136c84904d9001e3d780068f771eec00347b18f62001a676c3b3255106be0e281ae836307140d84105839604120d9c1c503652b862588ae090fb1ea443e4ce58f564bea452c7a91149298e0e98a6290ff074c43f42ef806e0bba07cc1d101f1209e1d98826875f0cdc1d748078766201a379c1cb0de5338e3d29366995f0ecc9924cab8aa24cb2654c1cd2695324625f932698eb0bec977411b83a6046a08ac1d3022904660e9811887b70ecc1ed411783a6045a0c8c1cf032110ce1db8432838307340e041bd839a06f21ecc3b307b10f7e1d983de90cf1e9494043d787660f5a1f5c3b507d5138e1dc84e2885f0edc2174437876e10da0b2c1d102c9057e0e8815e82c307440b041f183aa07c2218c3b7086110d61db84348f0b1ea43c247318f561cc20f9c1d503e507be0ea81ee8e5f1eac397472d8f561cb2395c7ab0e551ca63d58728837f07340df479b8f4e1e6a3c1c7a90f051e063d487808eff1ea43bf477d8f521df2209c1d3082520de0e8883690670e4443388d9106521b61c885f5262a21b2639c5b908d5218e431839098e30e44437886c98c7025c08480c291f7042407646ed81221bb2420c8fb1081316e38b82d10a61312e01a84148f6b1ed400341938f521e9c0c94bf789ae1bd25e3c7a90f4e16143a848e7917a239a5d3c7ab0f4e01c46a8864d18e12da63d687a900e2352c39b8d0c96b7183c3028ba6966302542b98424965f1cec39c8078965b1ea403a8d010e6a33fa573cc990e6e32a23edc0d301aa3032376c19b0086037c003929d0fb51b7e36f86ed0c512b863d282690c9e1ada531c279022d23062ec852e882713241408118882310443048412914b0d443c1488b897e16ac30946b58f4a1ad243fc4c7022d21f637885b30f0121ee3d482ff0dd21cb20cbc1cf032d21de19e876890cb16643d085c5038a0cc439c817706b62b843b4483782920bdc07c48278c5a0f6a403c62d07bd20162a585d70972184a3f3c6530d5d15d62fa8d03036513be19b87a104b2199c9a48865075d11c60bb8739050643021fec1af0aea229441343d187420e7c26180b502350ebe3d0859f0dae1daa07cc54f02c101e607c8079100a39620c9c6c70ea503e63d487a70f56356403883af0c1e182c30283a307fa03e46a381930c9619346928c75082a01f46558b6881f3064c07c80790f521e9c3d58d5915ca2b9c038860b0c0a192c69283d10036136428340f987fa03e43d487a70f563564038860f0c16025c727864b0c9a349463a84ef08290f761ec83dd0c5a11c21fec3fd0806) (ReplayFast.packedGroup 6 0x1c543cd4cf988a64e7a67ac281023533a62ad816098b319ec35f4b8b8ab61cc25a4cb4918b204945c546e18dc20d2c31486590f05336e2c286cb086a00442714cd786f61a9a65cc5ab0b62138a64ec0c7018209e408c4c9b8cb6026422c843285b7010c3fa814080e301c416d4c9580e2355a5dfc07126dd222e038930e900b01c4445461380e220121d8c07126310c9e0388612864b01c41d842a7864a0e4c19342a5854e0e741524075a5764a6a038c07500e218749d593b496b302e462147ad99b62d640928bbe8f4f05ac5eb407180ea0edc03887ad0f4e196c354862903aa4eda649d2b11199318e68d84d298b700c4132c265078d300e4f289e10cc626fa5fec5cb06d24cfa5d1c3690f192da62e5836910d92b9e1558cee91b74c143c647a997c630cc0b48cfe8c0b32545cd816917fd17f662d8b9a87472db4601817117f90e6e26b858880eb4ed403886050bfa01d41cd8dff0b110e6e3d487a707460e6c18e875480eb01d473247c9821202023e2c66117450eb61d68cd68f57063437987c31031183e17885470e3a064e35a8b2111b501d69da80750a42348472740759c9e064c72980710f92181439985fd0b0e390c9da81930c1e39242b693bd0f8a2da467c87ab0cc201d4235840326d11eae3d687ab0f522b9a5c3c6b50fca0412596c2b7050902e6688816917e101c605c80711c852c5e2c684e295cf353c31f8d4a875b198c642407180e202e430285fd07460e6c5c38de51cca1634191857316d201d458b8cf90c82393a03ac7a900ea34ac39b8b2c80e3064c72980b90f5a1ea430285fd075a0e8c1cd843f00e238e431782371cb22e1c732875d0b1a0c8c6f285731a9619945734b878f4e1ea430a8617170e1d4a62dc16b17fd30be0198c62978f00b460e4b5b8ade134a58bc0b90326183c30283cd08d52026441860b812a10921fec03107890f4e4278284817302e430b86150f5a1e9c9d586a91c7e4edc1e986391cbd0f4e3d587a70c1617f462d423b8ae208ea03cc8ad0cd501c6038866100f106b604d80f2817306b41e9855d0c2a11dc05c8bc707fa032c2478d1704822c5c6ec8de50f830244021880887a702e430a8bc70f521e9c2fe83a3073606f41918b1707fa39946f28dd903360f4a1fec1ad092a36ea1e9cc27185a0ea639a8c2e83b3024495441ad8c2a06b205cc615017206b20d5c09908aa10ca05cc11d026618545e384cd0c3618640c987ad0f52183c30285fd075a0e8c1cd8523063e02e400d809b013210a42168b17262e06fc08b932f032e06ac68c8c95193a2e6464c8bfd0b46170c39a816b06d20ff205cc52307460e6c30a8bc7063e047430d861903260ea400481d907a6135c21a8b5b258632ac05c8d7f053e2c5c3e08cb91792048c5ae43d383b2064c3d587a907520e8c14f86f90c6107661d1839b0c2a2f1c18f81930f5a183c1d6803707a6076496080350236346458b8c9319362c4c6748c4c98c308dc05f47c98f5a1e9c30785fd0f92318432c86a7093e347431a86371c4931863e48cf50c6a3a423e4ccf50f9235242908c609a9333d43e48ea50c0a17f42c38e9b0c8a1eb43d586411a9215bc6fb47c98f921b1c6904d31812a34c26ffc6cb0f930ed432c87c91b3b075431447c98f5a1e9c32c86a70f5a1e9c1d6839b093619643e44d538e021e2a69ec6c70a6534667298dff0456367267ac7330c8201c467a87350c8a1eb43d586050bfa16346a44cf58c821eb43d587a919e934560e38339015634f267ac6451aa507661d683a903b1337e01883c898c331847564cdd8432020a60ec29b03b9064e0c98e4e974f00c460e4affa56e13420c9d3b31c8634843298d15170e064c67a8aff1a322e9c732927f0f892e9e5c38193174e1eb43d587a90f4e1c5c30b86c90d1a39943e28c751cb239243d587a90ada337468786d31a2133763d587a90f4e337466f92b519c134666908653170e064c58b4aff970e4ecc57f4d15875a0ea41d1839b25c933ce1288218974f194c31586c1174e1eac3d486c10dea13947248cf31c6531be0148b6698c318cc75a4c5f80624a5a5d3c3b90c5631843144b2f8c5618a23e2cc5f0f8a2cbc5d34c5f8f5a1eac3d48c6f165e1cd468a8d190c9a317a637c7a916d24efc3268c6f0e6e31729dfc7ab0f52353c39b8d0ea77b0e8c1cd83229a4318cc72f4d1f8ca618a267cc7a90f4e33e469087371a3d4eee94a83c6a7734e8c35953b78f5a1e9c1d6839b04aa125435353b3a7664ed671f86351c9d4ece32b93aa978f1b2c5e353b183aa4bc23dec7bd07894ebe0188814a75b07dc94d53ab8f5a1e9c24786a69bbb377443a53a989ae140a9d3c0910f6d133e27484ce8297052c0de53a5a6be21a295ac73725694e8e5908900a743195c04c845b086533d63d687a719e94e7e32b8432a73b0be43974dc186f206fa6dfcdbf1b82184a9cdc2f705a93b7e01f80491dbd34ce1208d32a7331d9c9cbd35f26414e5621f83c9084613942ae84e2a7270aac0f95391830a02b43e987b2a71f0dbc18e538d867e0c729c5c04326e937be3da880d02f937b66f78ded07614e2636186f10ead4e1e27486daa70b0ae4142538389821afa7b8c443087e3dc29c0c55502c14dfe25d83eaa6fb4c1c3c6537b9106108a9bcc6ab050203ba9bbc43f07914dd63d992a9110631aa438c871050d)))) (q (q (ReplayFast.packedGroup 6 0x25469252c7868e0a7a597c6c1165d399e1a7826f046938b636386550eb138ae21a84b7086d388632a86c30eda1d5a703c03507b137a63da87ed109e04c40b882869bcf08e44fc4ddb89d60f1c43a8dd9a55e367a6e9c5e10f35374637a82ff0df936fe25b86cb19721b2c6ec84e29b3f13ac2694d998cb610da6c7c7ed105933be0199286996315b462bc4d3258e1cf2609c6351b4923be11588ee969b073c0e88b4d024a2e5a5fccbf91d1218dc7114bf98c6a18f47154bc386120a1a267c4e9277a133a5d5c63d1c592e3e15b8cee96ef0adc9564b6383a607340764b5d8c7a38a25a8c1d3039a2d2e24880ec965707dc03f4b2983fa2e9a593cb271b722be430681d3039e0e8430883ab0112378c0468d9b05de38dc594823708b6195c06093b70066103c57680529653074c0e681cf018a109c0764b278122378a592cadf050d2c6e1fa8052960f0a4c1434af99c8202546f14aed9c7a0fd46bb48179c5218f474347bd8c1a17fc30886071b7e13ac6e3407380621ef2029c60d03a607340e7860703a200746c78d9b0066014c57c8aed160e04940918b251636143437586f10d9e2ca459582f10a8e0cf42d38073164e05ac0c68de91ae2377c40b82652622082438f4b4387420e64191423d867a1d9a066c49501d9014e6cd8d8f039a073c0e880cd16722d0c02981671bd207440e680cd1686073c59c8d8f1b36014c0b38ddf03a207340668b43039e2ce46c78d9b00a6059c0e881cf167200741d383a116a20f1c43c87f1025e0a4c6f3405383a207345a181cf167200cc0058009003a074c5bb823d16ba05a46b88ddf1756014c01f803d019e2d2c6f08dd11b5e36640a7423d803a00cc5bb81d1039a2d0c0e78b39171e2d8c0b58d711bbe2eac00481d3039a0e8401f80cf1bc236bc11e80ea97572eac003812927752ece1d383ab04412eae003882903a6073c95481df0872088c0624b7796ee2e3e0e881cf16720e9c1d0807316c22d46094829f16a12dde0e881cd1686073c59c8b6302d637a2066cd9b0066363c0058009003a32c45bb8d7b00a2054c6ed80cd171e0a4c7334b8f83a207340a782ab1ac2399a066c00b03a207345bb8d8f1b3600cc6bd81531bb6053c02d8009196218342ff83a703a60e84308860717f2399c14f82931826315c06681ed01d636fa5bbc01d0012002c6cd803316ee016c6bb4b7799620e9c0e681cf075607441328b77171e085c5d581ed029e2f0c09b8dd69757073c0e68b7719620e9c0e983a101d62eac0688dbd053e0a4c5d94cb1874e074c0e681cf075607446b9815300b6374c0a78cb116ee2e3c10b81ed01d6381c5d54cb183a207346b981531ba6053c02d83a703a60eac0918d9f18ae304c10b81ed01d632c4703c0d11b65367e1d383a1053d36660f680ea84cb0494091826480e7183430380729b1f002c00483a703a607340e783ab03a200d401b8d691b322be45bb8b3902a6016c6c78b8f029e085c0f680eb1c0e2eaa6ccc035006e35a46cf81f71b31367e01a80371ad2002c00483a703a607341d083ab03a2367c0a981231b1e053c14f8b1b1826315c10b81ed01d632c4703c0d11b19367e01b8d9e9b3300dc1cc83ab074e0e846cb8d99041236926cfc39907560e9c1d08d9703a20a7c6cf829316a136661d383a103a22d2c091829f18ad2fe61d381cd039e0e841d583991c0e00dc6cb82171ad236640fe8b8f17f2059c6c94e07874e07340e783ab1c4235ec703821703fa2e3c5fc81671bd14cbe25e932ea7ab185c30e834706961a4a02bc057078d0e6e2d485cf07354f4e2b884d4847b093418e423984720e7c11e4e3f808e11e471f87b2a7a3021403f854b098e0c9a9e7c26b096a1ad240ec6230c321bd437d834b05f60c9229cc2f10a8e055440e81048a6b14e42fc8534a79b0ee41da83b70bae127c304852ea7971844306840ca7930ecc1da86010c0610329e3c3b9076a10f62a5852e887710ec21e886aa6730bd499c53c585e21c6a0e0c5e103814b7696e836f0a3e06fa9e1c57109a54f0638b85150e614efe26893bda56e0f1a43ec34b10f94ede04d849108651ab635586ad0cb233fa9bfd2f526fe1afa9dac76d0ea54ece32e92f0a757196c9cfc49508654dbe2a6872885970b2c97f53698fe221e29b1c37d0bc206fa99fc5ad0f054bde25f92f708e94cbe13980e7022d4c661f983c4a62f174c3a7879aa61f1d543ac86c30f094b961bb879aa5871a9c960c6af256b09d435f527f87d639262e78e489d6b176c6e04eada74a1d9a752c5b9032d324e2698c931af9019607b80649d37119c20b4e9184a24bfa239d21307ea4822237c4730c0611ba732c349018d397e03b81649cb31c5c729c54d0e61393e180814e80cf054c03348338ada1092105c833041539262a58804884b1094721d2d909a91c2e17c939d0e621c2c5974e3f91064d6a200c45108020c9a71cc5df0bc21aba719c27706820c92712c1851bc137fe1e48df7a56e134a6f2c5db037537662a48dbb8bae0c9a6a2c6a90d5e35140f84d7f8b0a10d23cec0310f39355e04b8109006630bc0608d4f869a4cca6a5c6a701ce1aa26a4c71126c534ae2a6872e9a430c0c3984d1d86ae0b7c9904839907208b2624c5a70156199c0c68c490ed1346617586d30e3533fe2ec8cfe9a2f03c40a6c5db029a0dd40de4cff86ee) (ReplayFast.packedGroup 6 0x192c1f0804f082a2f22078c1d3039e02e40b58af7166e07341c28369034206741b283610f7e2ea45e0869d28322f4c5ea84b50a72016c0f68b8c817303c430883ab01724ffa3b0c5cb17451bce46a871e817307440788b5f0172343c2a382f10ec2073c5e881d31646073461381c307420eac13584b50de6069419c823719311bce0e88b5f03a62c8c0e68c27034206741b283610a7232d4673804f00b64ce462e41a5834a12d413585f1831221b20d2c26b034a068c1c886ff0de502e63b080f103a22d7c0e781d31646073461383870c1a50742f882ed05c60ba462e8ce719824fdca0c8d0d0f7e12d42e58d2103a22d7c0e78bd1039a309c0e186cf0dd61ba468480b90b421504756476181e218441d587a527fd17c60789423283a17c40e88b5f039e2f440e68c27070e18341d381c326424d7c0928d090ec21cc2a11c1cd184e073c1b483610f7e5064673541d839e03c45e881cd184e0e843038335067a3304a0e80b8988304946844bef8dfe50423b0c6cf0dce02e42d387668be3074c591826b27ee3432078c38703a607340e181cf168e1d840b4832f161a03c42f285f10bda15042a38c3d18821a549fa87bf282a50845f78c70a84318340e682ed05d22fec60b86eb1a41505630683a7039a241447b878b0e021cb436786e728294fd630683a717e31c343974695839a073c1ab835d183650643df40f1839a1d840b481d3161a0cbc5a38387074e070c0e783a117e22fec02d826705da50843df80f1187e1e9425a8d5d06ae306ca0c8c410c9a4fd408381230fc2305c98886950e3d4fd60e681cf07420eac04e80a1047e0e8a6aec2ed04ce016c1c886ff281903c60e981cd161a070c34d869d187203c460684a90fb60d646ae93f4a8432d1c17681d3039a05a4586826700b60cbc0e1879f06ba31c41c88185120a1bfc08385e70f192fc60e6876102d22d1c5f882e305e2306c620941f8e22506aa0ec6e90f09506e30683a70e5d506630683a70e1e1cba5f8c76102d207345f8835906ae303460d81ed83da505e1d383ab04312fc63b0816903a607345868bf117df09ac5f754158ece310a5f8c76102d20734a0b8c17168e070c5f8832f27ee30fc63888f70742181ca0a87850de2049461e54178ec2048c5a354158ec205a41c381cd039e0e841d593fd188621dca09c663046e0e8aa08c05d096650360c2810697e307343d28befa7ee30fa3b0cb47039e0e84303876117e21e145f794098dd21b9c5dd812717d52fbe30383a1039e1d845f887830f0a1b0c0e68b7f06b6262c4c48b470c220eac5f786bf17da50243a1940d06562eec3778628a81f0274083540d839e074c57e826b0a8e0bc43d186cf038631c446f863f0e3d502e0278414a813073c3b08bf10c0e0e843c187850d8619643ac54038e061e2a3b0c1cd039e2dfc1ad8b4706621d845f782f1039e074c57e81c30c220eac35f8bed04d612d496581cf0756184435f863f17d91d8619887a1039a073c5bf835b03a62bf45a383870c1a0e9c0e1861107561d843df86bf0e5e1cc45f687010d9e09ac3c488fd120a4d7c638876705d2167c5dd93fb8dd62faa3b0c75b0c1a17fc1d383990e1a1e6c39686590d861d5a1c3c5ff07321ccc9fd879b0e1a0e1a2b5c1cd039e15aa1c3d3fb0c0e0e843998783039a073ca0183870ad705dc0b8873917090e1e39985ff07321e6c38081d3039e2f541c3856b168205ac57b84b509522f4c34d8bcc8ad72cdc2a382f10c0e0e8439987830f4e1e842b5856103a6070c0e78611075622cc46e86bf0e361d84436940502d62bdc1358bd2a80b074c0e68b0504d630a21c3c60707421ccc3c187a7166e17fc1cc879b0e0250141c34bd5839a073c615816b17a91e9e0e681cf0f4d50160e981cf168205ac1b28af7175212d434e8bd29683074c0e68b05096a12a4614869b18452cde0e681cf03a22cdc0b58b40870f0e141c183870ad615840e681c3039e18441d585471166237446286bf0e361d743598c2902d62f4aa01c7330bfe0e649fd879b0e02181c1d0878303a607340e186110756074435f9407280a309c5918d1116be343c68687a1067a0bc42a3826b096a500c0fa8c7103421bce0c286f2a80b074c0e681c3061a0c4c5a381691882310c5869405187d501e0e981c3039e07445e88bf117de2bf459d8bed061a0c4ca02c7a105e2151c13584b518e2500e46f88c70e361d74359540197de05a462053fd82d2169c6214b47839a073c0e88b4702d22cea9fdc60707421ccc3c181d3039a073c30883ab0f7e4fc49f78b2327f609ac9ff53fb839e2f4430383a10e661e0c68885a7067a073461385cb06d21e7c0e1861107564fec6388905259e1c049fe93ff8d7e34329fec1c303a22d7c0e98b230c1a0e9c25a886d0a8e1cbc68753fb83a22d7c30683a705c60bc46738d0f27f31c4439753f78c220eac35f53f5820a4fce3e187ae9b9704dc1718dcb03654fc60e681cf0e761cdc5ac53ef839a073c39a87a78f4e30b29f6c3a1075608da9f5c7911cb14fa62d88549064d4f9e0178129079131861d583a1039e074c63053e58b562f629f1c5af26654f861f583ed277d448627684eb22412026404889aa7bf173c29853dd805200c422453db822e4d9408c53d985fe1bac398450181221eea27fc4ff0a020c9a9ebc45308694eee1688e909a4b)) (q (ReplayFast.packedGroup 6 0x1ebc6389321072220ec4468b2111ee2fbc0d28d5d164617c46f1818b02d207340e98b0d065e02e432f85e30d662fb41178b590ed2068434d869d0fb630e2117c1d3039a378c0c58169161a0cbc5a380b90cbe073c33f867d074630cc050822f08924f741324b238386062c1979321034a1ebc59087c303a607346f18169161a02e432f81cf0206028405183a30f521a043a18bec834b074c0e68de3031605a4586832f0172197c0e784af096a1ea45f686810746028441c418b9bc602e41d381d3039a070c0e7839903a229cc5388c2716be2c8c9ff8c41283630643d18547281a18ac71093d90f7e0da42e581a51a1a194c0c58d070d3e32d4597825d01a21ebc6e58843178209140f082d48317070c6f181cd184e074c59181d116be506c60c87a30a8e31049ff81cf017250343158a7114e638849ec87bf06d2069468685cb2812197c25480d30316098c64c867f16b2169c45988f50ed5062e3d7886d0f86062c081541b8c1a0e9c39880b90c5629c453992ca988307445af82f105d23064660941b0dd63102a0dc1d116be0bc460c82e3178218346a4540981720e8430386cf281234443c0865503a22d7c5388a730c1a0494684850d0a0e18b4a09c6cb0c515026a098c190da633043679408a8271b3c30683a70e6150360e88b5f2812048c6605409874e0e84151540196421aca9ffc1871bc54e963b584af274923b613584b511d94fde0e781d315fa2f446f180b904c609ac5d0867f17d94f662ff83991d621e6a3b1c5990ec54d1633e93ee917312d445c8ce2a61f378c9878b3701723884367865f039a073c4bc897b1c2e1efc9a286e70dd22f3c0938bb0a68b07340e78b7506d217143d393ef0b324d143b1530f817238843678de30cbe07340e7817102ee25944b38e170f7e1cec2e1835d261e2e141988765268b236c475530f839a07440e78b330dce1ba45be812716e130fe0e681cf1bc602e4710898b1312385c3df8b4728124fc25f6c1cd039e2fb40b48c3ea597506c758c6c11a3d385e2ff83990f3635463298b2e9833378c60c8d0e96b3378c0e681cf16b1346630683a70742181c09281230546141c65f4ce7a54e1fa40034c7582d22eea60cc1cd039e50025e0cde3039a073c6738c1902d62f023dcc2950f721342622c09908692dae3c8875896c719543418d5091ab19f435348bd8d4a1d52422c13705c60b123a1c26b0d651bbe13584b511791b862a38e168d47195c04c845b086902e605c8de28753103c02943879ae20fec6f841ed85e2151c9a241a183421ce439b8c4483430ea461340f1812e2d8a05cc60d074e074c0e681c3039e0e8430381d1070e02e4078817702e22ccc57793f717021e9425a81a103da1efc351835d0f061e345c288fd260a1664198935f10921d9c2a386cf0e622e0a0f6c1a1039e02e4078817703a607340b88aef27ee2e0425a87a512ce25940e183a10c0e07b437093cf118a22cc2cc8595170a2df43c187850e861b7a370c0b901e205dc0b881ed0342073c0e981cd15de4fdc5c084b50f4a0e1c30683a703860e8430386e10e021e443c18eb1170a1664198866310d221ac1d1935f26221d9c36787311706193468c8b6b18ea2dc2370c1cf039a18341d3872f0c7e2e0a0f6c1cf039a0744599854727ea2e0a0d0c1cf017203c40b88177039a259c4b283a10c0e0684198832b170a2dc43c286ef0dc1068607880b902ee05c40e681cf0b861efc2e08b7b0d4a2dbc1ac81d116664fd45c182f103a62bbc9fb8b81096a09ac0e1863f259503c60e981cd0c220eac0788b0511aa4fdc05c8b3703da2f542a381c3039a073c0788b750b3621140d087bf0b8622cc46281d3160a30a49e781cd01e202e40f68bd50c7e30a20d0c61107561afc0e680f1108a02e459b81ed17aa151c0e78b750b36070c0d088b3118a30a4a02863f0d693ab60fa940c834302e40f68bd5039a073c078899f13420e1c1d08607075615a42e08c230d3630a43508ba303421e0c75894130f4d06863c881a0974707341f4848f183e192c74a41a18c1a17fc1d086070a5e14dc365811d0eae068427141ed908a073407880b9039e2e8c75681ed0b864fd43df4845839a03c430883ab0f4a2112756c1cd01e2073c5ba80b9166e18342a08c2527b2048c6084ba3839a074c58286110756235625a884483db02e40e681cf01e22dd42cd81c3116623d40f648458d7e30a20f6c0b9039a073c0788b750b362cdc1c3860d074e07b4367873083db07340e78b750742181c11e8c2d0f0a1b9c0cec125184903c60e981cf017205ac57b93f717a612d40e6819d0f7e1e7c07885c5166e0e1c30683a703860e84303878d12061a8c3c187a70b3222cc2a38bd503da1cc2351c3a10c0e196498741ed8d9e23f49af89030386073c2cc876711660cdc2a08bb10dd62f3a0cec1cf017205ac30883ab033a1afc5e9419d81e202e40ce88d503a6073c0b58af71752034425a826b0f4a171459b81c30a8e07b44598845118a091431b86b483db073c1d086070b322f5c0f68782833b067405c41ed8e8607b20cec1d3039e05ac57b85c5166e1a8c3528bcd01a607b40ce88d5a7ea2f520cec547033907b60e7897b12f20e8430385990b2a2f5c5e781a18dbe1e120cec1d3039e2bdc25a826b0f4a18340e18611116621242fa88c5112207d435a8481020a) (q (ReplayFast.packedGroup 6 0x308c34d8c29039a073c5ba81d3160a18343088ba30e8623144638bef1d5a502c60f418b81fe378c30683a7039a062c0b5817118561cc40c58de301fe05c40b581cd185602e431581cd1342267c965418b81fe378c30683a703164c3c398418b839a073c5ea8177170503fe6f180b90c1a0e9c0e981cf01fe262c4c48bd115fa067c131826b17422fb433d818b18321cc4758872e831703fc0cf81cf03a62bf40d08267172a09745d7838d039a2dfc0e88b3b0732151c0c58155026604dc4308bc4831703fc0cf93f716b2073c0e98afd04c62e8405c8de317a209ac5f6868117c6168c257838b071e07345bf865f03861ffc400935f10d61da42e4818b17cd068e0cd81a30fc605520d0c1cf03a62bf41338312833f07340e780ff16fe074459d81d315fa2f446f183a7075606940cf819b01a2034c5d78be70d4a09941c4832b177608bc60c854703420c340aa41a1839e03fc0cf81cd16fe074c57e80d1175e034c5f386a517a2378c3df81a103460d6c46d87fc84cb07340e78de301fe06940cf8b7f03a62bf40688baf01a62f9c35287bf0f3e06840d1819b17a20d6c0e88b3b0c1a0e9c0e1838308f6306413288631bea4c14400878b02aa1c042a0872d0dce2faa23dc54705e239c21c1c1cf01fe074c57e81d107062cea186c04f00b608845ca41a1839e03fc0e68b7f1bc606945e8835b03a22cec4c4898b0172070c1d086070341067e0d281cf01fe2f446f181cd16fe0d6c0e88b3b1312262c05c81c30742181c0cf81a18e660c343c086cf0c564f643df879f187e30642a382f11bea4c440d0419f83a2073c07f8b3b03a62bf40cf838380b60c4e5ca804f176506869e286330e3d067e0d281a1039e03fc5e881cd16fe0d6c0e98afd017218341d381c3020a1bfc0cf831318321cb4132887b1c422eec6b3832b07210c4e0e781d301fe2bf40d081cd16fe074459d83a7073214e4099813705ae2f120cfc1cf03a603fc57e81a1020a1f7498286ff17a207345bf835b03a22cec6f187010626306429c8137033e2f143c587150f7d0c4e0d281cf01fe2f440e68b7f06b626244c580b9038609941898391065a0cac5d08bbb0ce61a1411787070c510c4e0e780ff17a226244c58de3017207343d2879f1ace2fb43df86550e820ba633b862884cb07440e780ff16760b8c1748bc51776506411741a58342073c07f8bd11bc607345bf817306b6074c57e8b59034a178c2d1859f0f522fac13283130f7e1d541c185e5020a1f7423d93051aa517960e881cf1676074c57e805d00b201445ee92a908fb0f2c741447b834a09940e780ff17a22d6419887a1039a2dfc1ad81d1167602e432f860d074e070c3ef86ff26be0e443b282f10d9e1cb460c438381fe073c0e68b7f03a62bf40698be701a22ebc6f183130f7e069413281a117a202e432f869f0ec24ee45f64313839e073407f8b7f03a62bf41898be7070603443528bae870703fc0e7831317ce2d640d2859f17d607346f185a30f52178c5e883310f4206845bf835b03a22cec0e98afd0386372c5e2941918320bc43d787c3020a013c02e8bdd07d232aa189c1cf01fe2d640d2859f17d607346f185a30f52178c5e883310f4206845bf835b03a22cec0e98afd0386034c6e58bc52832306417887af0f8622540828103009e017404e8bdd192232ac20c83e108f909965ac81cd039e03fc5e889891316378c05c85ff07321ccc39b875f0f7e1e6c3298b2f1cad06960e780ff17a22d6419887a1034207345bf835b03a22cec0e98afd1bc6070c0d287370f7e062c5f380d30b92372c3708bc5283230620c5c7330bfe0e640e681cf1bc62d6407f8bd10e6e1efc3cd87011312262c05c860d074e062c3508b2f0e62501a0d2c1cf01fe2f4419887a1034207345bf835b03a22cec6f180b90cbe18341d381c30ed223ac47a88f7260a31c417182f105d22f1460c8bbb28321efc2e5878b11661c042a093fb0e5906860e780ff17a207345bf835b03a22cec0e98afd1312262c6f180b90cbe18340e185f30bde12bc25a84a90f522fb45f386810cde19f45ac934703161da447b8c7105c60bc45e2870b1831062e6f181cd039e1cdc34d87be81ff378c05c865f03a607340c58b4702d22c340d08265034a0e0c18983590d2a30642a3847b16b24ff443b88f111e623dc40087c30bca3ab40aa8185024212a437680fe8bcb378c0c58169039a074c5868b47034209940d28359181a0d5c2f28c1a88f7378c0c58b4702d2068413281a50d2a30642a381cd039e0d743df8359181a0d5c60d81d3161a0cbc05c865f03861a745f684b50bda0e8c3448c33014616943ed88c50dfe223c4598103088e11ec3528c388fb7074c0e68b0d0be312d43a145ed896a0284116883d0dfe041c2f2c04f00b64ce45fd426583a607346f1818b02d22c3405c81cf0f4a1e845f68c430cfa19fc61980c50146356a0d0c1d3039a378c0c58169161a09741358c0d17da1a740e981cd1bc6062c0b48b0d04d62fb405c81cf04c60e8c33f8b590eaa068473141a5839a378c0c58169065e2d1c0e181cf0742181c0d285e50bda15042a38c3d18324fd4a1087bf18e2505439993f10dce1e020d2c1cd1bc6062c0b48b47034a0b8c1788c1b283e3062117c0b90c1a0e84303887b0dd238b43c041a583a607346f1818b02d22c341978b470386) (ReplayFast.packedGroup 6 0x62c07f805102e207440bb8b330a8e074c57787a30172197c0e1819d07020d645b7819f00b22e143b488f5116612d434e8b8080b302e40c587a31bc603fc028817102ee07340e881cf1666151c0ce838101fa1efc0cf81a3107e0e140e98aef0cbe070c02c88a7164206945bc81f503420e8a0fac0a50459069602c865f039a073c0d2419f839a073c4b289670742181c2cc85970b2a2e145bc8b7d0ce22d8c36f8780833b07340e78de3031603fc028817103a205dc599854703a62bbc3d180b90cbe0674463819f07460cb413181a30bde16642cb8b8516f2069633e86b31701068e47b865f039a070c0e785f50ed201645c2419f839e074c0e68aef0386067c2fa84af096a2de43408b80833f07340e781a2833b062c6f180ff00a205c40e681d1039e05dc59982f103a62bbc3d180b90386067c1d1819d034716642cb8b850d122de20cecde3039e073407f805102ee070c0c587a302e2074c57781d116660bc40cf83a30a8e02e432f819d170a068633f86ef1701067e196826318e106760c58de301fe01440b881cd03a2073c0bb8b3305e2151c0e98aef0f4602e432f81c306621da463888f504d6098c4598b81074612bc3408b7881fb062c6f180ff00a205c40e681d1039e05dc59982f10a8e074c57787a30172197c0e1873b0b860d7407e8b850b320cc43b488f511ee22cc63884af096a098c5bc8b810d020e8a07ec05106ba03fc2e1873b0316378c0b881cd03a2073c0bb8b3305e2074c57787a30172070c07e859716f219f43448b81074609ac196937c81fb02e46f180ff00a205c40bb805906ba170c39d818b039a07440e78b330a8e1e8c0e18849260a500a02cc1cf03a6073457784af096a2de433e8b8080a3062c3d180ff1bc602e432f81d3039a070c0e78b370a8e067c367862b1c4201440b5859b160a267c4d093d90f7e170c02c805d0966069407e88b30716098c47a876b074619fc3d3405981fe07340e78de30172067c3158e2100a205ac4cf89a127b21efc2e181d3160a166c367818b166e151c3d181c300b212bc45988dd03e9016607f8de300a205ac0e681cf0172067c3158e21133e26849ec87bf0b86166c0c58b370a8e1e8c610805901fa19bc0918c11024a18a43718c2481fb07340e98b05038630a4a0284b5034101660e68c21183e1834308804f082e0f2c0ce40518172067c7108de301fe2cdc0e981cd039e2bdc5ba81750346017402c8051179203f42cb85950ac22f2c954847d179d03f607f8de3039a073c5ba81d315ee2cdc05c819f0c5638844bc897b27b21efc1b485c50d9e062c17885470f46070c07e822f11ba237c4598c71095e12d45e58bd30d0219f49a3422f8a8e07d638193c481fb073c0e98af71bc603fc59b81a300b62e340e68b750172067c3158e2112f225ec9ec87bf06d217140c585470f46197c0e1826b04c6097407e8bd317322ea442488b30cfe215c47a87a710de08ba0d1c1cd039e378c05c819f0c5638844bc897b27b21efc07f8b750b8a074c57b86cf03162cdc17885470f46197c0e181f505822f4c0d1838b04c62e64340867f17964e943d341a3839e070c59b81d315ee07345ba85c505822f4c1b481a3095e09949a28bca858309ac25a81a283eb378c05c819f1c4203fc2b08e62833f073c07f8de3033e05ac59b82c10b2e16545e7830d0172378c07f82c1033e05ac0e78597179616545e781d315ee07d45e984b504d6062c59b82f10a8e197c189819b02aa5004401430d839e0c345e5431383a6073c57b84b504d6183430381050dfe2314671864b0a1a0f2c5e4430d83a6073c57b860d0c22013c02e92eb17910b060e981cf01fe378c0cf816b15ee07d45e985c503162cdc2a387a30172197c0e1863f117108be0e780ff1bc605ac0e98af702ea062c59b82f1074e0eac027805900a2087c99c87b703c22f044288137050e0b020fac1d3039e03fc6f1819f02d62bdc2e2818b166e0bc42a387a30172197c0e681c3061a08bc2fa88a7116607d444688f507122e641318383179619f418987a7268e1cd443687bf06ca1a745d44389861a073c32f83a7074219fc3d3886f05522ec21c1c1d3039e2bdc306861104c602940838449009e01741dd841717910c4e186865f039e1a0433e93470ed21e9a117c0ff1bc6067c0b581cf03a62bdc0c58b3705e21e8c05c81cd095e12a45e58bcd0d022e6434d82630f7e0da41178264861b073c2cc85970f4e19f45e541a3834617d40fa810484cb074c0e78af70cbe070c2f784af17961a0433e93470f4e31c447b8768833f07340e98b051bc602e40e7819f280a098c12e83a318121a0461084af0d3a09920cfc0ff039a073c5ba859b03a62c140c58de3166e0bc43d180b90cbe070c0cf87bf045e099425784b5095230846148c230d0219f434f83a30f4e302419c876906ce4e5a132cde301fe07340e787bf045e170c5ba859b03162cdc2a387a30172197c0e183a10c0e22cc47a88770f4e1e0432a87590d963462117c3a10c0e1ccc3c093ee834b017425981a19d5a17d20cfc0ff039a073c5ba859b0316378c59b85470f4602e40cf81cd039e2dd40e98b050c1a070c30881a118521a6c5a0869d184621242fa8c09112207d475680d50902504402783e1082a307a0d0c65f03861bba0cfc1cd1bc603fc59b818b0172197c2f385690b82))))) (q (q (q (ReplayFast.packedGroup 6 0x30fc46c4d1d9a362f1a68cc12f1b1e2f1a68ad2bb178d3436025889c9a0f31642fb85fb0bf2355c66d83cd0819336e084800b19b533d631a91e699e713a4377c56f012a1bba671c56f012a13b43774cb7801600440848cb701d6177c0de8393072e08dc6124cb78212002c65b84b708d618042068ce299d318d487e4ce38bce020c180827119e5336e2f383138626020a65bc109001600449aa8c2e90e700b414d84f3025e4da466f415d82ba01fa03cc07910e5310e24a8c42995709cc1924c438062310a62cc01118b132563158c758c2a1e4496092d098d707dc68947af88aa1eba62dc4ed005a31142ae84d3112e1fa4414870b8016004414d870a98b3042494980ed18930de40de4c4389d6004430a8c41886e10cc2ae84391bfd30fe9bd8872987309e411b40bda66602f461c4c3da66602d461cc5af188905760ae81610ab2020a619c6e50ea530ae2a48504985317dc3008530984b02fc06185b92665308e19293290c1a14c25a5c03118b620541f6843916960faa610c469064d307e80c86332039306e04a8fac983340343199010982f20c44438c6b07f9304695884d090df18ec4374c0d81321f6c19384830865302621f937497fb09ec14080c297f71a6c1f548b7886e10cc2e788b697df12343ed4bed868e08da5eec3fb0412316a5eac1cf03a602fa5e9c5490a191f463e8882e9783012c3db4b3b80622cea371c1c50dc51ea6456882a8843185c59642c1858210843d484f3202a14843198bc091bf4dc4143442189e6237a1f1c88907c610825e4c2cd178b093c97f4bc189e6406a5d9c6170c2a1c543ac8751068a4b8a5d8c37b0e2d2ebe1b583248fb7113c3ed4ba98132113c21984bd174703046a780c28f5313ac3d44b8b86d62e2a5b8cba317522dc40b88c16975305dc63a4ba3976233040b58c10973310dc7158dba971b0b1c72781f297170db497f4b858c2a093c97f83770d5d2e0e30186090a192e063c8875096ff08540f94b7d86f21aba0ddc5d503752dee060834d0185057e0af8b5296eb121c35c86ac968f3fb43198ff285832d1c1608b6f8a422da67f08b5f8c663f9a4b3cfc30c663f12422c27302310b0646f884505822da414d803112ce0a1415581f303ee077462d882d115e1b643228fe092cf0a6c018885110961fbc418882912ce04bc1e381dd200205441f681f726ca2d7a5b4cfeb0c6a3fb21e9c1dd04670f4c4164231846608c41924b5f8c6a0fd47694b47908a2cdc5a38fde960b4aec4298b04968f3ee40188b4716be40247da8b638ade34c426983ed277923b60189377087e21e4476881496bf0eec3188fb900620a6c5af887910ea4aec42988af03ba1b640fb864703e632dc7f64b5f853600c466f83c708720fb41f58b5116b3225c2684b51905222ac0ee81df0db607dc111875b03e22d2e34f8690968f3ee4018874096830a5458248ed90a623b259dc829252a22ac0ee83c70ca21b6259bcafd1fb52cb63c88716964715bc2114b0d905e2144582c8ed03b92bf631a8fe092f70a5401884d10f72225c414929503be199c66f4967806220a494a934f178d23b60fb93930509237e801863520290b061608fbe9173185c168879103e61c5c28c8d20916b228426848a7880a0faa452c5a90b6210d244ec87b112b2284461487b812a1eea43bc8770c7618cc7e848779faa21be31b901690d713cc6e74861813212142278432909316142c78dbf086d21167e486371fc120fe414884b254520f62b780952541107620e84d29077079c142450b852a2cb2284c50b0c02142241cc3bb0c611ff631b8fec8fc707fc1f98c5a8fbf0fd40fe8c5a8fb7116419347c98b1601423dfc3150ae24aca3d7c45b0c611ea6279900e8f4f09d412a478b8bf2162a38ec55d0e391d96247875f88661d0e93f84368e83123c9f0471d887210d2385c131250a060c383c223018d1c0e21c83ed25511bbe44e84d28dc71e7c5b446e18392372a23dc1c908f51b7e0e588ec8d43072c37741ed839207b234ac0931c7d1a1619788388cf707145fe46738b4a3452337c7a3116903fe1ab80fe8c7f0cac68e440187fe10022fac051192908be25b822e834b09ac0d245f386c221122f6c33b1891179e01987c880e3186c038419d8dd2067202cc54700b108f62d3823c843b195c9eb421b843a0e9410d45e58a8e4f122c8c09b1695163e32e8d7e8ad7197466d4569898a31622b0c5a710ed12be04d8b5088fb0df46e941c186fa07021d1c5571a410e3e1828b8a871b15346a4438b899233d21c4c30519d10e0e1b89316870316ec452431386020582186c3b51b390b0631a8fc284cb0a4c0ee422f8c06182425c83db07b218bc28341f5872e0e9416941a5896a040c3f28742834716442fb858e83430b4497f419f8a86192c38e419d86960bfc3c086010e61062e137825481ff0cac16f87ae81fb0e941cf829e8173055416288570ff90166178871c80a307340e780b90cbe378c07f805102e205dc07e87bf033a01642f185e70b822dec0c58b8506621da44798b21039e074c0e68aef0d361d0c5c0418b839a073c6f180fd0f7e03fc028817702e202e44b281d315de259c0c586550e822d8c3148b790d0a0e8c06280a51b35062e1d08607031506760e681cf02e205dc4b289670742181c399856b0317385c3c04059839a073c6f180fd0f7e) (ReplayFast.packedGroup 6 0x2fbc21a53fb84aa1aaa9fbc37304a94fd631991d6a7e320c4958871d8e3a0f229f7d0d10c6e42729eec61527b22c323a1c4af0e8530462758c10a7b3004441892b127af337c38ec71d09a54ee631b9152a74f00441288e910936053407953a5808614029cfc0bd21ed4e4631b9150a6f70c548ec536982ea13529b2c445045601e29b0c0bd225218540088e0d0ec931860058011091e1d9421986070c22318423a5355817a47429a7c0bd21514d1e6f887648e874edc2488742a68b1804304846b1aad4ce671c81bca53302542b79298964702545915329a21a047481350e189da134a741c28104fe020a67ac02f09e6369a671c02d1a1902f631a80bd236531d6913811d20c123a63c886170c2a1d445d986e508410f8e9688c750d7a4bd205ecce9017a0f8c08e8cf487c73a0c6a940bd87c602f46e5802d09da43842b78ce309a6013431a88e8a5d7415408e91eaa54b412408e91c09d0718d41f192a50c7a1b3c01690af012a2f047414e3f88f21bb21f1c63507c523ee0cc88fa87c70f8c71f91f29a0f44e408e902e996f32dc68352c1838e07240954d2f80b234bc0aa4ee99eb23ba46178fb287c70f8c0188ce887c718d41f15141a1fe18ac88047e3a3d2047482943e3a54a4bac1f192c10c561f8c89c9141023a13cc8479329205d1f8e960862b254a4bac1f191f309e6479c08e90af0fc64ca604a8297009621ec5e08007119e21443f486db0db20a141438131025e0aec18a805926c21582990c7f110a64c5e098930f82da0a1a975c635254a4bac87e90af19c62d6c02688e8a5d74b04971c62b23e54b6e9588b0ca5830f8c8f84e71823a41421f1cdcb254a025421f802f0c6a0f8c96091e7023a39c2965c0950ade4b6c5adc4e916b54b0627583e6a54b02f487052778f221d4a927d2a726d20f228c8c635232120e632f88389ec700c40158f628fab1f5441750e18c6a47721f1d2a90f760f8a863c6cf0c6139c60259050817b02f467447d789e62cea056c7d7015925ee916862b245d02f64bd811d017a354e31a9050817b012c6a98e71017a18d401492090c5e18b485d922f245a0a6c863501b8bbe06f2738c6351aa6012c05e80291ce2493c80d8bc09ce300a41498e710c5e18b48709277218f0234115928c9ce300a4738822b251a023486350dfa1c218ac86f4d539aa6393a04fc0310536027a6a9c6351aa60a5405e8031249e1fbc418809f1781493e14a8851161a142c8ab409f89e604c404f83c89aa718d405e804b1aa648bc018862b245a111411590bb011a4e426a9c0bd23e618ac018804b0526372c0468d53251925ee4bd8e4ea46b152c0424e3f8c5e38fa8cfc29b2469339e046829b19cd407604687baa03702346e550158fd2212a1f3c3e7277d403e7af802b21e940261288d44a00701fc43f80849fe7111404692a89fd709ec35f4fd58f2235124bdcce912f600a405ec0bd0c6a3e0a7dfd2a5050d3a0e8f9915711af0a54586420f841e235c463497b9b9625ec08f4d53845647c24bdc63d0c7218d44bd4c5ba2b208ac7b6497ba2ae47d470b93bb18863f823f1c29320a20fcc3f183c7206620c470b48e9a562316a26dc4eb116902f630a88e90c5e18b422a8d531d06032c4bd84db01793ac60c0880f10a115562a885550bcd23a631a88e89d070f843d748e9a38623a4727c635236535661558e90966f174c2c5497b92f633d2474c8e907c21ebc7418b37005e35640238011210e024462184f3052e21446d3828708720c542c791049ab3356401880471d62024462187b5105e1fb47274eb18c7a42626acc29500622c344188c4309e60f1c1f990ae966f3a0c474802f220204744748b37216641548ad82931ab12cde4748b3721653a0e474897b23d63ac44bd8e829d6300c414a8fbf161a3ac27dfcc4321593ac631a863d23293ab601691069ab30adc6218d589c9f13cc6d384390e1509960168264966f310c70b48e999d218d41f08e4f166e46cc315861510c212546c7878712f6185400884370aba479c2c291f7215e0c5439f88e910a62c1a727ce4f19d13a0e31a91389c9f18d48e18635006246cc31a863d215e310c62dce1722ad310e02393a692f718d431e83e10c2a310c317845512f6011c7278c5b21f9393e8a0919f21c200b49d38e4e9ce3493c315924c9c9f48bc70b91409c7f18d48e14e17805a37fe1498b0c988718d462191c29beb4bfc17a81f09bb709f46ae40df8336037a6ddc0470a01311608480be98870f8462186151b763114017855d1bb6367c45080470f7602448434ddb8c2a36ec1f08c43188a00c42ae8ddb07e613ac0188047116a1eec04890ae9ba718d48b44dcb8c6a42ba57fcaff19bd36ee21c88d081bf1f643fa80df1a6605026c7c615258535fe0a8812e98872cdc6218ce89acf0fcc77b4d5d83e24bfc17a8220993b443c10090e492f7357459b47a989d225ea321c08100fe0fb40fb8ba680f31ea45d383fd0c8601e261ec13b25591ea6324864125361ea433540bd8016004421980bd097a046464e839f187902f60058011018603041a680bc8f5f004430a8b370f5e4e7a6aec0110c2a4e7a68cc02d053613b468c4d5b852e04ba26dc1ab08aa31142e8800b09b5354e005801118c12ea642988e889b715e426d8ba9064e102e2058e069a931eec6f488a109a523662b78095087e)) (q (ReplayFast.packedGroup 6 0x17dc3008c5907d2336a385c441249d17ce279829b0062002c439881502a22caa2e6c6cf1bb513761608227013e13748d742db89e600c467382da8acf462426ed40b1fad0b6e279829b0062002c3db87bb000e369c41788790fd210e460e83c7025e1c2c0fb83ed02a2054c16d42c18272027c03c803100864e940488879058200c400387e90f6e20bc005829b09e6339c60e8da7078e04bc0fb81fd08720fb40a8870b05b7021475e42c1808600c409c8091000e1fa43db882f0f624e9443c819b013e01e4005829b09e630741e3812f03ee0fb40a8815305b6021477f4227813e501a0bec637244d036e06180c701ea060c06d841b02f904e6852809f80f21b3c0188227013e04e4024850b10a21edc31b8091011a02548ee940b058104e604f8079044e0a5436780310272024404680950582502c8a991dd161a1fbc2798b3b0262212c9874139813e01e411394230272010c41584dd044e0a5427991571676212c74b852122b9137609c8031052a2c343f78043044e4e9c3678fb3058104e614a80310f6e001c58687d722ad027ea0c9099006201e43d788cf052a2c3441887ef1072089c09c90b109e64b0404f8131025e337c1e386db0b4a151421c83ed09561e8419e83eb031a11dc5a888131032206c966884b10ae223447a8869050e0a1474b85f3088e1da42b387370b9904e603c8839044e0a5426e8b41027213cc8508b3b10963a5c29090a2827300f4021829500622c343f7883109e604c40978cdf078e04e421c83ed16ce0fac11180ab1eea3ba25a0d42322aa01e426e8043044e508c9d38fae8f5f4aec4298b4089bb0a5401887b7000e4a344178851119a1fa40ee8287050a3a5c130832d056613cc59d812f0db61b643d081ec844f02f43ea934f044e1b3c05e84dd011a02547be87af2399137605e915100624d3c14a80bd161a1fbc41887b709e650949538cdf109610e47ce4227852a00c405e8043044e1edc4288b0d0a16454226cc4dd09b233527d9c4f3254d3dd621c8031052a13cc0978131284a04e44258b6710522cec5a880ab1ee93e764148b3b0e163e7241cc0790d9e20e25c2cb0d2131089e04890a880f301e48c38079044e00c45c28fb32312437c0248c0900f242f28c4c095235d437e5c290df00f23f5c9d3914ca30f461c8da50df80f2437c8c3c62b236d437e03c91b5170a01e4a2090bda35e3ecea018b8580f2501a474c3fb00cd01e6113807911d22e1404a8091182f18dc8ee940b1fc12e1647480490c6e2e147f0940b182e385e97191f0982f00c460491dc970b012401887b10fea0adc0cd814091d302f43eac63723a101e603c8b85044e1f544748079274e3f8c3158fe480f3089c3ea88e900620eec099800b0022197c03c82931f92455ca059153012a10fc1578c171dfa20bc13281df03ee088c1158f6d268a0424612807f073a058203cd3a71c2e500c03c8fdc9c2f500c8ee8095087e305c70b4cb784120992474c031008602440cd80070f6220a4474826503ee0b6c5c2d43722b123a604880310086001c41487b103360eec30a865f288209940fb82db18c2454a16dc1f305560b6a3eac227017a2e144748fb5012a106401883bb026602f432f91d11fb60a4c1578f13196e3df4115928b0faa077a474c227170a025401880bd00861edc4748e17217923a61138b85012a00c402187b50ff21404444819b017a10fc211855d0ae6050415d91d523b223a48eb4b85817a3ed432f8fb3026602f47ed91cd22a218540088251092a351421b8b8501e6174c0de50bda31218ac8c34fb5a83a474a7d9c031017a454404880431f631edc70b48ad812a302224cc49909120c9a415cfdf274e4552334c0bd239d089e113866921be02f441582b7115a10fca2086371f620a4c142885110620ff4476c3ed1a0122b631b80bd1056436430a8011268d20ae31b90d08cd318dc85d42af9a4608244178264845347a431591ea844f4264a00934f044e08a47da93a71f6508a6a00934f215e01e485242278062010c04994410f6e385c85e40799c2e1fbc01882932582221c418843f11da0ff403c84f107da19243208229044e0fac1328477105620b420f88ad109e19a414282870f421ce415982af27315106018843f27155006a00862b216550069a79401215550fe1f68d30a87b18dc87e543b89363f22a1cc0bd22a13dd63858f7496b313a414a8b3b16b150de315915aa86b18dc8945433a74e3ee2a18c5ad0b113ed63158fb4a85f3ac4144441d800620c4958841d079150b66088e16a8570e5c11b4c3f987e0f22a14c7bb1129437e31b90dea84f11dc85888098ade20246cf5425825e04e414250bf8f7622d285ed0bf0c5642f2a11c4cd284304cc08f5221a44218ac90f541f806243daa0ec62b23a9506e84c94198c6e42ba639cc73017d5036115940ca82b4594a08c63724395036046940c85830b047a1540d805e11140c280ad07913abe2b78eaf1645502e30a80110e85220621f8880a81318dc8725407817a46b2a02c1090181303631b916297df2fbc2c1857d1819500e32f940187764ffe30a8c609bb70b047a241d98086076268bc49b04a23a44689807b1bb6345a03dc49b04a23a446898d1700f60faa9fec03121f93ed69d38fb4a55720340c04881964634c444083ed25554e2e049938aa7734ee48ee4bef886e) (q (ReplayFast.packedGroup 6 0x37a49d38dda9677006400b8b3a9bd336c408e901e9bbb336c6d8423384660992476c43f0ace0a4c0188b0510f23f7c47683c49bb742ac69e8fac9b6342b4855843f11a13556a1685669a7b10fc2b380312715341e9b48e8a99cf0244021819b19ce1ed2681c57118430c542e6c0910086066c95587b4883f15bc21f85670b9a11dc721841e8b9b0fac1f68ddd07f9159e2b385cd1841339e3fc814099b70eec32f8c618cb6318266ac6030bf612fc2c58430997f428431990a298eb0c840284c5981263f2261fc659266130862b384eb21f210fc60b83c10126126c7dc4c1da59e1f1e0d987c71209305e01784eb27c13046247865b0d0a18a445b85ff0c1a34f25c2c573084525ee31d92708acf25ec2b391e692f7015c4bd84df8032005c26f497b8ace42bc2b3897b1ce12d9e21f8095262925ee017807912f52cee36592d292f7159c8989143087e025431d937521d6010c9d38fc28277060409d828880cf00f403346ad893609443568e9091d3024c9ba47ff807a23a23b4c6fd0dea1d9617f8d2a8e8300ec28045678ace18cc03c91ec8d0b196c3b244df89be1a122b3c5670cb6015c00c801709be18a2342c65b0c51159e29085670cd318cc85a4567823a01e42b3863320ad159e319802f0c6e43e4877843f012a345c9ba80431f8906263ad8188845b0c5488242298cba504a0c4c28b0df901e62968521023d015e05e8057215202f403c8057235901e602b80bd23a201e408e802f00ae02f430a818904520a4c8e784eb045a3ed459d889716b64732176c2972259062603c811d005e015c05e8615031208a414991cf09d608b69ee93d922a220bc11642c7909622ac6be4229817a015c87b418980f200bc0c48095087e08a408e80570cd108a6275856f187d062605e80572399050e2b78095087e30fa03cc05700f202f4825405780ae429402b81430122159a0a1c7410062015c5c284eb0452050c46c82c6828708a45c284eb028604743a0803100ae01e41dd897b0d9e0a6c5b382a50a12136c60890bf0fe24aec4668131025e4a9c94293870db206240c382ed00aa09842a381550ffe4d7c3428769197e1ccc1534229970a13ac3a0803127c2123c5c284eb0e8200c402b8143045214b49f0847718222334404922124460a6c6be4229970a050c29683bb0cbe23649ff805704512e165c2814297df18cc9144b85823a015c8d84b678e8200c460e92bb09b5050e02b8079023e133463a805700f2050a3a0c057211201e402b932909d600bc9f084770e822024885474180f2015c2e69328858f4f84247921c845318cc91141438c661484833405780ae00bc0a182930452136c60892bb04ca42bc0ff8b848453015c114811d215908a602b8079203d050e8438057805e01e40a1865f04520a4c16384f300ae2d4459d884b1aaa1d0408e8b6716821ebc467852d1afa47b25b3c2b90a5a47b23a0c0790286197c163805716a213cc1148293005e047c3a08b410f5e233c6be87e38a42415a3a0c079058e050c32f80570c6e2d42163c229028618ac32f807916ce385c26d942d2576456c116c1ff04c908a60a1865f00f208b402b88ac82870eec863802f02860b1c3a0811d045213aca1393e08e830b1c03c9052858f050c46c82c7023a14b4341d1ed05b718cc8f342c78286236403c811f0a42415c3198b50845b45040a1822d023a14b446c807905b6341a116c079205e047c29086332061059e1638b7e828700bc0b3814309d6136c3f892bb10a6015c8a08e17052650b413292c1254e04c40ef828703fe081c102818701bf08b41878e1d1b61015e60888cd09b6214c3f884eb005e01e414b93870db2037c3df8d49025e04c414382f10a8e05c42b08d9f11e2225c400929500ae05522e6c02f09d61d020a1c16700f217345b384f3052e1f8c456814316762d420a1c0790c2a0a5ca05802f0022212c1438d5506120c541558683023e391c7ef91ef0122001c022803b16823c5c97f81430ebd1a0e30b86150022047482c85850b1e1a0c3ab4b6784524bac08e862b20a52d4673891e69683455408e903282cf500c0b348ada04a047487d4167805e059a2e6c07909b1059e03c84d902ce454ca1690f882cf136c0b38c1689b3413408e91da85834adc1e24143801600441f481430a2e02045f7932e82cf011428040df805e304426d88510fe24c5a03cc5cd00f222b40b3908721c643fc8a090f30c5613cc14b82a501be010ca1940df82ce037c04a802f058237a426c4167915a01e40249087228243cc15b8166915b22b406f802f087e01e49c5943321c522b65a0804900f200bc4569086968301e431b93612261059e01784f3052e355442688510fea1fbc3db813102ce0502595c2b71ac121a631991b8907300ac7b2482b8c6e479a40cc2b726e5205631b91388be700942f9470ba2d218cc8b745f387f600f495440df81be01e487140df8b9a01e42f98fb900f218540088043005e421c87c8dfd01221d7c3d8847701bd17cea0590f88b9b01e49cf44dd88ee340a16dc63322790b06a11807921f5089e31991ec81b700c406d413988c2308206dc29b09e61c2a04fc4390122002c00880da80f301e404f8139044e0b0426e80490ace0b6a26ec2c1044e04e404f8079006204cc26e8095053613cc16d803d0e1617349d38f6f1dfe04242f984391aae) (ReplayFast.packedGroup 6 0x35540d08743076e2ea49d98133099a304432d8bf51b7613a426888a1274a3f22608c3b7013630426aad43d0e871d0c6aa81a1186718541f38617091e1e4496886af04ea09541ca837306da4f0461984208e870edc6aa865d03424ecc00987431fa7197424787910d0a1abc1cc83ab04a935567e98d5522bd407604d86849fa73f4c15b823a9fa718dc8fb4e8b808632fa6fbcfb71a0643c26ddd1a71a063f4a6a4c63922b91fee8ff8cf323c505e69018d0b23c505ce02487fb197e21449ae817302f24afa696c19b1339343e04c868482e701247458173197d342e2b78095062a22544088853027621ea595c049165531060ea9322979f2c1445a471d914221e438e4ba980262dde6fe86848e87004c3a1485b833626d2404c08d02761e2a39ec28717521cf239fc1d5076e34b21f3c09b0e85015662083e700aa216a1f3c05524e109b63b692f2848f18e48dc405580aa20248d6805509d600bc8d983f3277d076e31c91e2830f18e431a91f48287475c080c63323a101560a1810100aa13ac017826d21f1040600b801900ae040432e92f1028601540b6c6392205050e0ed805582da050c017829300aa20248e6856f25b6367a0a1c14302db0a4c275802f09b61fc44298131050e05b41f3414380aa040440480570032005c8a8863b179e19540a14055852613ac01781010cba2ddc0c38247105e21443f88265050e04c4097817100aa367c44b929507920f1c1f6873e98af00c49df4c4180ae006400b932302012f3e97891d696ef00449f848e58c76475a44cc1c7039204b2126c2cd049a4bfa42ec6572399111e2b684468e7f10e40058011052609940ef812f026207dc11180ab02a2060c06380851d7504060808dcb0e7d216e31c90b4906b18e4851473f9012040485444479bee4dda1f3c3e71a910a3e31a91a2830f13ac0178293048e4c846a441018202061c31a91f6851b18e4901426d87ce1bba123c879114200449eb4187820220248ec41018202393c0c3420d8cb62fd2080d4231aaa08340f083150202061a106cd55179e061c5bb8315020315c401784eb1b3e1efc44c889b112e2284146828f1016239494a88531b7605fc39f828906c60c542b88c570f4218e41e383c9058a18d41f383f507de168c42e885b10ae216437786ff111e20d442188ff0202111c1068247259e199c33085eb04da218a5e7c63d030d2dde18a857116ee239e31a91568f1700ac80e4645a43218cc90941db901243da0d0c7d522a1062642788e7050e062439e41878ae220246cf889b11ca4a0490a81870e7a00bc27585711b3e225c94a83c9078e20a4404912b0cce19240ed90f6830f202490a82a7005e15c46cf8897252a13ac94083c70032005c26683bb030e068c68485090c8a19246878c5d0606154c6a8872e830f197c2b88d9f1136202c404921502fe0a9c01784eb112e4a5494083c908720f1c25584cd023e015c00c801700220eec20c8657188210d42e8878b0b16164c2d685af088e1a2c6858bcf111e1a7c0c388f50c521dac36786cd03424e420a1c4eb005e47340a191d2a42b0c548d6512ba42a3554895528b862a05fa940c80923a149c640490a8a4bf15bc8f2478b8b521e2a927c57124bd1e2e3c585049013133440452218eda1a2a3fdc0490ff61eda8c3d3a51129401e3199006a25b13a426f50dfa35e38c43424c178086024c3dd4b7589363a44128807b07d6152c5ba84169013037c4048c16a18f18cc90e4c17982e123c8d74809982e11dc40490a4a17f2ea439f48ed80861a0e04987b681bf23b406f8682969b2d3464247ff805e1ffa85ec633233120ee9ac913c81bf037c47690a10526136c95d885310760992850c63b2205341e17a82d48ff71fec9588d06a11f0214040827d043132fe15d87b526ae1fe4427814102ee4d7261fc019002e30fa06fc4eb005e23b420f8cbf211e425414984db0fe24aec42992a7258204c4097826503be0a1c142818705c6098406f5095a64e43ba847d42d202b440c31990fc997f32fca1690950c66423a3d7c03109d21ebc45a4fc586e20c727dad2f902fd3106275802f18813ece3b686fc9f4318ec7cec63723e93dd601e8153027d3dce31991e29ecb16240284ee980762272738c2931609057e099804f02a6057a734c7f109b5390e80a82849bd33dcc31b8fa09bbb066c0c048198092206260dc0931835137e26f93e09bb715b49ab4db189d213426aac29309d61efa69ec63720f5336ea1f8b3a98c318dc8284b678b6a141259dc4e9277a2d6a3e4c3990c0e0e8419087c889bf15b423b928089b309e45f6441f80ae107c26f84d9083e0044342848f182e39a220fc079083e13648a6863b2371107e9d384d9083e04748d78fd71a7a411a20fc4d91b6246bc20f91b08acf0b4408f44dda0660aec8ae44d98cbe0eec63084dd00ae2cec26c84dd023a159c0188db105262d9c4298b4127712d9e1438285062a416415b915e89b3159c0188db105262c145a084dd099a015c9d38b3b09b247947ee83150086024446f44dd99b613725a0c87911122d9a26ec8ed09ba047c0998d5523da18ec5a04d558ace36c4149841f09b6478c8a98853270923b6296811e89bb336c2b3803105262c1443c88891aaa476c476843f09ba4d6a6d8c0571b62137c6ee4db19bb636c485a863b213136c62908db09bb7)))) (q (q (ReplayFast.packedGroup 6 0x21d495784d122aa146c28e8d4922a11ee60ea8625002e138c8aa81d50026188470d8613086e454c21c87a9a132230c96c8b228db7075470d914d21c6003430d80130c42456c5ac86db229e3dcc8aa88ab07be1ea4951885125621ee48a988c321311ee672484510c2610da3d4c7b903aa386c5ac800d0db6453c30d88ab07be39242a587a9229a438c8ad82950c4a18841848fe5147242d456987570da2457c568873705fe2b5c386872ca16b16dc1a583270f0240762ec87589fcb0c240ea8e1b16b2003436d914f0c3622ac1ef8e491ee645542a587a90c4a004c3108fe50b6e0c9c30985d9086e1d647f9d1530ada457a7f2c1d51c362d6400686db229e186c45583df1c9237dc1848f7322aa152c3d486250c421d5c8af873b0ada2b948a985d908a20c9a6fbc3090c4a0754310875b1bed1ee60ea8e1b16b2003436d914f0c3622ac1ef8e49229a3dcc8aa915b21c6189431084d10f722af4450875b10a64a8c1848df78e721d5c8af48ab83aa3dcc8aa86db229e2d6487184e50796134444b88ab004637dc77e4f7383aa1b6c8a78b59229a438c8ad82951c36189400b800d0c36004c31088af0796135c27c84350c260a948a98a331472106c51748af87be392427146db83aa456c27981d521c645348ad8b5907da3f948aa8031052a0f1c43c88752576214c45781df0db63fcc951875b1ee53fce3ad822316b2075470d8625002e186c31084e31c922a6c349866722b13dce18481d5229a189431084d70eae3dca7f2c4e918ad3dce84c831522bd3a2e0b890989c5b15bc84c4df788062fd2455c4e503aa438c8ad914d052a186c31088291156077c36d82230eb61a4c8ac8667054a28ba5acc1d516b2455a383c1df0e0e3db25acc1d516b20fac6854dbb83aa438c10d8efd07ee08244e74b5983aa2d64685c63522a12d663d481d522b6386c8a690e3001a186c2eb8d0b22aa2d648a78d85a63a4fa41ed4d0b83aa456c8a685230a420b6426e915d0e32143c3948a5c8f5307548ab87a90c6a454424383ea8f5307548ab915b1a1645640ea914d21c618d4319915122ba14841ff91550f52453a685c1d50c4212fc25c84c522ae180c30d868f0d160d3c3c0863325a24572681c1d521c600c4011914f08123bf265fc7970e2d01be0ea88e703aa2d8c0ea91510c36003498e914f197e45548a6852d206601bc84c4cbf87d60754871861b001a4c748a780311c36453400985230a420b6481984dd0d0a2954524943b22a60ef49c54bf591ce4542597c45507b522d60ea801a910308ac0ef46e186c21b82350c7a50d411b7e3d286de8cf71e7c33d487b83aa2fd2114c3b7045121861db93b280cf008403348498cba212207dc03501f51fee32d88608e8700cc6c2417980de18d49fe817921fa39c426d417980de18d403781738c7a455a037c74302e605e40ea806f004a00c4015801d000601547af8eed0b223ee40cd90fd21f215bc6fe81d5076a0eec31988951a62440c4088407080a149c0c08327061208b432c92f11a061b1c3c886310ede1d4a3a1c173076a01bc00e805502f2075400d8031005602647af4591876a4a1a0bcc06f0062438c0378031287905cea0f806f80de22d40b98591012a22043a1817910f61fec61991fb1d163f8a3fdcb2f16be010c65f87fa965f47d47458fe082f31d0c0b985911a160eec0bc82bb16ea339c7f4474382e61644440874306122cbc43d8d03230e3f8a681c6c7099a19543c885271c5a33cea188752965f220468581d5076a0eec8fe8b750ca62cbc7f49201008633ca5bac6ad1a262dd466ac27f26fd30f67b991dc98671b0c32a862b0619164643d85911fb921ee68b8173a77221ec0b98b63a2ba18cc8ab4173a77205cc43dc743062a0c2443d915f0d8e2d8c274915b18664e9444492990cb21e449da915898671b1c70d8527287619643c883eb25a214543ac8753098a16b4193487b8e860c5404a8049165621ec377828b1112139427492990c6e47dc8f98e1723e21b1c7d94b7786820c7245ac143116a4e9468188a111122ddc3a18b5b25320c248ec91d523a61b1c3b6865524ed30463b68750916b06845bb8fdb21ee1d0c18a91d923a20c245ac91d50d8e196412888b496ef01bc8e648b58f221d4c3b68d448e8722742b78095187a0604248c80b1136230a037c74300de22d42c883bb099a01540998b6903aa0edc1f3809b0922197432b83eb0a96335429984170bee173c6778475086122d60a1806f8e86304432d8df7186601bc9d288b509d2010c0ea83b717ea45045bb80991b763d7a6fbcc3300de4e9445a84e9220101be61983bb099a0154099806f1f7130ce32d8591186536ee7f983ed091e0faa032c3fb04120192619cc330f5e0eec2668055026601bc0ea83b71fca2cbc6dd80991fc64d947a14dbb9b721a12619c3bb099a0154099806f1fc216469d284da80df1cfc1f3809b0922149c126865d07d614540de8cd5082e01bc2c84c11a1ee304461980911fb530ce32d874318223f6c2758043000e20a49d288a11b4e10e4269855d085e11dc376824103e207dc1324c118cb61d0c12681330136094424a933901e51d0e3a18c11186635548ae82bb19ce21da6aac4af203930ce6088743230a18cc8c54c118e8605ce0b98f9c975318dc93e47438e8606846aa8ba9186618541f38df69753) (q (ReplayFast.packedGroup 6 0x15748aa92b309a62284429828506ae438c01688970fd204c4197812f05c620a470c8e1d0e020b1442b886322ae08140ee4587840e01bc0ea8e1b09bb16a42a485cf064d081e0ea806f0aba1b6c8a686250c36081c8aa84dd0b5a15ec383915f213220b40c4c315031113760ea820722aa455c2ee882d109e18d48a8852303aa2d648a682850b0e13722eec1d51c36177403785cf064e1ee4103915521c6455c5ac86db0c4a003430d81dd03ee082477e93d10b0e192429b8405010612f41f5464982ae1cbc37d8f730de9161e0ea85211a150c2e457931c840f0754871915700de173c2ee8b590aba1b6c70d8625001a186c26a88971052081c37d86f50b5a0d2c19387b903ba07dc1048efd16464f42103cb5903aa4534037855d09aa22844298285050e0d5c44b8829099a438c8ab85cf0bba1b6c70c8e1d1c360c2c2d686e9064e1924182872f0e021c3452187b903be07741968205040e1ea44318587260a1ccc3c447b983aa438c006861b0f710c2e1ab830903aa438c8ab806f0b9e17745ac86db1c364534312800d0c36188437e82ff0e5e1c04386875322be0c2c38383270b0e1ea40ee87b98062340c98e914e8f53177403781d51c3238748718209040a081c77e886310ae0b1409993df080a120c1f5470796b201bc0ea90e3001a186c65785af0b56453c38392bc8c932d6403786db0c4a186c37e8a35128216b409289730bdb0d4499945dd83aa17748aa86250c361b6c2a686fb0dea0d2c14f82fb05fa17e43008e1b001a152c9e8931d1dfa453c8ab83fb09d62a122eec6250c361b6c2a686fb0dea0d2c14f82fb05fa17e430081d51c360034287854b27a245446dd91568307023c220842280df07548a690e30c4a1884149864922be01bc3f7885103062f0c3ac418380de1fb441681d50c92457c871802d229a0a4c3f885ed002618843d4843522a61b6c70d800d0c36060c18493891c4228bc8ac841b087e28cc0ef914f0bba19941ed84ff098a28f20c1c06f0fde21440ea90e3160e4532037c1d521c600b48a682930bda139409887b91f7e1b6c2f681d521c645341498183005a1ea403786f103be1c1e0ea90e3001a186c00986210446031c3498c5a80df0754324915f21c600b48a6829300de004c31087a9086a454c36d8625001a186c37b8a2f0eda456422187068f731fc40ea8e8a8c930754871914d0526192442787b9050d19260ea90e30bda1b6c00986210f5210d48a987f10ada455427e914f229a00b4272882d10ea09941e3864922ad1fc62f684e50db607548a690e305261fc48af8871229e13f48aa87b9256521c60ea87f122be1b6c2f690e3229a0a4c51c86f10f522a7c0098621086a454c30d843f22b21a4c1a392c7072a0c7c3dc8a708fe31b6c2f681d521c645341498a390de21ea454f84e50026188421a91531c361894006861b27121d44184833f25660a7c8aa82fd05f613ec27e84f712b217649e889dd229e0c9c77e843f00c2456454484c50d1517b60ea80130c421ea421a91530c4a005c27191550db6186c03786f5001a0f7c8a785ed087e45643b6915f0ada2fec8a645ed83aa1ea4312801709c61fc48aa406f8f521b6c0ea914d21c6003430d806f07da17b41ef914f11560a2c3748c17153e2a9c1fe8df710e1305e45582ff0db61ba40ea800d0f52186c2f683df229e004c310843522a610fc8ac92c70d2522ae0ea8625002e17b42719155001a1ea430d83df229e004c310843522a61b6c8a686fd115610fc8ac876d22be15b45fdd099054e3f92455c1d50c4a005c2f684e322aa1ea43f8c0130c4210d48a98e2d153d17b60ea87a90db6453487186eb0bda0a4c51745ed8db61bac373806f09ca075400986210f5210d48a986db1c3645348718293005a28e4520841b1bee28cc3f891550ada15bc143885110961fbc41481310bda077a3f8c4fb0c2501be0ea80130c421ea421a91530db6386c8a690e30c4a005c006861b07b6453c2a6806f22aa138c3f884fb0dce1bac21f829322b228e4345841b1466175c25d832680df01bc45584d080df225c94a806f03aa004c31087a9086a454c6a4856d22be305c266854d21c6003430d83db229e00c436d862509ca1b9c9bb875122b223045fd868a9a9307548a690e3001a1ea430d83db229e1b6c54f8a89077a2af43758d48982f0754871800d0f52186c1ed914f0062004c310843522a6455c85a84d5151222841f9915107d614b4a1d8c17206542d60ea86db0e1a1ea40098621086a454c312856d22be1d44373806e9fcb0c545384f7386960a7a74fc37505a935261498a3896b307548a6829321c52c8e17e829e95ff156c182872e8f7307548a6831521311ea621c86db03aa386c8a690e30c4a005c30d87b90bee18042d88cb90b6e1bf414587a922a6114422b87db229e45647b68239006208ac0ef8a03141620b46fb8e9e8f5307548aa81d50f511ee60ea914d21c60a4c0ea914d08721ee43f891550db6438c006861b0c422bfc8a7931d09ca00b4268889711421fa44298131050e0c2484c831502e2457c9c48a3895ff075421c87b90fe245548718aff1157139403747f18db607548a690e30c4a005c00684e309ca13f48a7802f0526337c9d7887903ee1fc40978151010a3bf410491568f7310e40ea8e1b21c612fc2a583270f7213941e5914f19be) (ReplayFast.packedGroup 6 0xe6470a83151bbd00e601c82a30d0e2d7440b87c895cf4a8c011937080731a1c1518039002e02f4547c7c910c2138201ccae70d0e00e415187c91756205e0e681d103aa0b440a780bd151d1a1e15183e1182910b61498dfc807300e43e482a3177a18f4308858680730a8c1f08c150c22183415183e1081a1f2459e83a703a607341d581d1029e0b44343862b0432021c58e8039085a138201cc1d303a2021c029809d007110b61d586110d7e186c30c86150036026c5d993f7085a1aaa343c1cd03a21f2459e814f05a2184430682a307c210341d381d3039e0e841d583990d0e2184009800d063a08640408b1d1cfa2534532897d1236273c02d81691ae11a1e0e681d10f922cf40a782d10bfe181c2c48051061207440e6814f05560a8c40b863d0d0e4ab259ec60d05460f842ff852f017a005c54742a3969214b46a08b3d054601543e48017177a2ee25a4cb3d1a82015400b82a3169239ba59ec1cd03a2053c5aa82a31a820e9c1d08c150d821c4414f8e0905262cf427284eb0df618bc7374c158c1a17fc2974bb99d0218cc73b4b559a8207340e8814f0a5a0aac5aa80510aba13544508853050a0a4c70986331c192d561d0839906392d265de87c8967b07340e8814f055633c259ac03b26ad2b9e0e681d115ce053a151cde31a820a8c14b82931c210a8e1d083a70546181c306850703a6073c1d581d1177213ac2768e7f1d1a03ec6c48b3d166a2bd402d822116912cf62ff81d3039a073c30381d1024a061459e8dab02d60bbc2c48b54977307340e78bb9182a05ac0b492b29a833a1c2968d40977b238c32e84e08f9317fc3e44b57977a04945ab4ba580c204ba40bc1cd03a2053c168852d102d2a3e4308a8e8f8b1f145d24d839d3233d47394d7ba64602ea58ecb1d15da39ba6a0cea30c663a725d3ce8f0c663a225a9c6391cb92ca63e687b0963b2bb473b83f71af52a3e08e84e0923b39743198e4c8d0f389c714856f1bc113862ff83a10c0e0e6434342a983a6073c1d083ab046e08d448e80cf076618b401b80c100261382067c91d07560e8411a823703a6073c06782a90182004c00a84e181761954270862885530eac1d08235006638dc04e860d0c22105c5478052819f38dc48e83ab074208d404e82370c1a0e9c0e981cf0c22181c0e8862b0e62033c06080330442105c28682a900a62c747068ea91b060a6c2798b5300c22d2258ec3a707420aa40e781d107f635cc6c484f3053633643288b48951f39341fd8d76819f0eac1d082370c5638dc11a8223074e074c0e68089012e2ca46fe8e571b722a3c154829b09e64a3460a80cf16392d0e01d928f1a812ca60178e36951f1834303862b0a1902ee2ff86070b1a02ea541c29b04122d224d2c3a703a60eac0e8821900fd247633a83a1075608dc11a84671c6d1a1e18e8f64800f00c40e981d12552001c1f68829275a021a102c6c7040919d61d083ab015e08d2186c1d303a2020205dcb4300a102be05780bb061a10e41d083ab046e116c33a8687174d0c361dd822308721844303841908d611b432f86750d0e1a0405d80af16520c346fe464383a607344d2430d861a02740e981cd1b3a190c48e89a584a203aa48ec6110776183420784190bfe074c0e6849f15da269448e8a8f1506034c0d24e0b8aba0c240284d9d9b3a1064270c5ff0c0e138498f85ff0c0e1622270c3a107323a12186c1d5076a0c3400d80551c8e0e841cc84e09653181c30883bb083211b405d84391bfa088c1d383a107560e647058e1f1aee2ca41fd8e4c9c17088c3214ba78446382c3218e0b07420e6489581d5174e0ed4186801b00aa3a4c270c4e11d0b0c740284ba79b023a141fa8ba704123a52321c1d303a2190a895cd811c16389c59483fb1d29435e3bf933f1bba1e0a867c731219b354435f50cb8a9216cc19350c5872a42d61c9829ea13f0d2c3c0508b8a0a4c2c283501ba0364334927925aa03740149338573219d40162b7856d21ad3fce9d1878c9fcb09c403f4faf9292252c00d4f73869a08d2655c37319553a86261846c9d1709e411a49b1936226bc00d4e7d9346269400d49a1933e268400d47b989921ee273ace7d1cea13cc7504e7d89d613b473e4e5b83ae2fea721d3630d5d38be72d86331c9538b671d8df78c6a392a095c12b1c5e0a4c6fd412b855638bc0e481c71c8637dc0954e1d8692065a6fbc02d1bf5377627d87a89a8f0bdc6a34ceb85ee33aa6ddc36503612ebe1798bae9a931db432a8e210ea6174c2d485888597093c1654d478a9e33aa685c5a90ba60c9a681c0911bb932be7d790050ae6404a60bcc1718b7316c2b785712489316e92585732481305e86590c50ada430a5fdcbc3212e42342b6908a97874bf42b98571225d2e067f9919b213e15cc8c74207914a081a5acc5ab084e1632591c5ab0b19050695f8140915f22bc8bb84ed22f522be27984eb232d22ae657858a90e314d4299854b07d5215e075901b01dd211e19582e710c51fc642389048f730a0408b47a98d8a138a383c37304ea0c9236dc5570e51192624b8d468bbb054c010812e89a7145c162c165029d081e2a48b98840b19645c0406f840a01bc10385a909ae30aa102c5870c1217ec10386db001a13f41178e0f0a5e081c36d84fd0b0e17ec304800d045e383c298813309ca07548a68b5900de))) (q (ReplayFast.packedGroup 6 0x18f42118e26819b0e841cc831d0736014205dc0bb000e0ecc0069322810f002c1514075800e0ecc0ea8a8f0d9218a432d8007076607546bd4053810e00740298007039e074c17780cd076600e430685ff03a201d407d8081079a02ec6208536810f01d400e89a480eb00840168d7280a7001c0e981d100ea00a40118da500a635a203ac007074e074c1d083ab073207446cb8e0d003e35cc029c0fb0c6a2d4a003c007026a014c0bd845b02ea12bc06d8e37010e369403a8dc8810f2eac003813500a605ec22d8175095e036c71b84390be6069c1f68087061a35a46b780758056061403a4087975638dc029843901b617cc6bb801d034e0fb45d5800702ea074c0e88087282e0fac23b81a903871bb46998ce6835304d46c88174834f04d40ba84af1756069c0218db8834f04d4029817b08b6036c71b8439255200c40158d94800f38dc09a805302f6116c6c9802b175605d42578daf0086357c06d843903a607340e181cf03a21eec3db8879105e08446b8823f010e07dc6ef83fd19be0774003853d09e20ccc14c812727ce08945998ae90352069c259886c847f38dc09a805302f6116c6c9802b175605d42578daf0086036c38142119c6e2eac029843901b608420bdc13501b6014c71b843917561844303847501322ee40bd8d71042317cc6f8417b9c6e04d4303861100a611d404c8bb90cea00bc0ba84af02f6036c21c92a90f621fd46d38bd5001608441f68135095e38dc5d5815304da066c11f886a84db04f45d5423f89ca04d425780530f7a1ea421383ea8423014c21c80db026a38dc308860708ea02645dc802f02ea12bc0bd8da70f621fd45d58d6f033601d4092813c82eb04d40298e370cea1844303817508ea02645dc83a917a905d671e80db026a014c22d8e3702ea00ac60941759756012c0298e3708721eec43c93191c99036e6f180911b7204d406d808d1b3504d609a823f164e09b471b860700a6183410886cf0a1a10e45d581cd03a213cc0a9887316ca2d140ba8dde84db35c404a8d80847f38dc108813500a610e45d58cf5007a35da108c0bb1cae1844303805308d6195471b867508da35046c58d8882f738245d541358c2218340e9860700a611b401981d11c6e2ee4040846b0176103403f83ed012e02240fb8e3700a610e45d583a707560864619813500620ff4954887900864aec5e38dce826b38dc0298439175636cc6ef80f1805e076206dc49501e101d65d580430f6a203409a40539c6e014c018802b00ea3654066c1d3039e2c7203ac053005600740e981cf042237ba029cbab07420eac029809d02f601d40cd823501b501d60bd8053019a01d411f858f0ad60024272808b1756010c3dd887903a607441e383ed01020e1a11fcbab02f6010c029808b074e0e841d583991bda1eec26d417b9bc6033403a8bab02f6026c1428dc702f236f20bdc0cd00ea163c0bd8dab1b8d05ee03a80cd0cba10cc2478075019a197421a855d00a602345d58e3d015f012c9ab40539b3601d4066865d013202bc5a484330c1a184420b8053091e2bb206dc0db17fd01d603a8de2826b066c0bd8e0b1b39036e0e981cd039e036c5bc80a11611036e0e981cd039e02ac0528aee80eb01d46f5878b1112023406681cd039e0aa406d80cf1c8239446fe8441045617f421140db855237ac046807501b6110467a8e5681b71834303850d011a074c0e78e991b0606142798b9f15f5033e315826c80eb2eac0248e1b00ea190c5d5803d1aee002403a81d303a202045ba93ca80eb2eac021804b009203346da8dc31b8a36cc09a80751b9a30cc6e780cf01b63632067c009019d01d65d58043007a35bc0e881d3001201fc0fb8db30096370c6e280751bd504d65d58043009236d401e8d6f1b66012c6e180cd07420eac0e88b491b1a11047088c33047e37341158b4f026a2ffa708cdb301b6373a03ac22b00ea2d02704c03d008635ba6f7c0311b2937ae0e981cf163a366a6f0c5732541375e2b985cc9b57026c9d54bff83a607340e78bff16da028c5814da3975601240258e229b3b010c0cd8dee8c3b00b49ab43a995da0ea21eac61d0d2503361d08399063e01442ae8bab03a6073c05d80cd1c6238dc7318d9b1bc602645dc8315018235dc1ea801d1c7a17346c8c4af1b7103361d08399063e38c405d80510aba2eac0e981cd1c6e398c6f1802b062a17340668db8977300cc5dc8b489b17004c0068bd49b131b0c30886070c52238c315846a9a8300540078bd499e319541d992e0982b18ac68f4bbd80524a325cfc0a5173d2ee633a8bd496af073c0e887ad0da22d5a5b0c12316c12eae01c8dd6974f18b49f64b5d811a36421d4c09d0c1a184401b83a896ab13ac62b4b539b4600a47044b4983a6073c01980c0967b37ac0c28da2963700c40ee440f8c5a1a4a1eac60d0c220f841ea40af83a6073c5ea80af018100e601c8e3087ab103c58d40cf83a6073c06280c10132033a142c3a1073216147424039850a00e4291811d039a07441ea814f05a22e9a1eac039023a0e9c0e6839903a20f52142c0390a4a2d4a066c09b01990106020885105092c7615480c4902f004c9694233852608ca343c453104d0f560a7852505a90a8e1ea84e28083203c2ae8b270b0a1edc0208d711ad24a2c6c54285850a0a2418480510b0a0a4c1d383a10756) (q (ReplayFast.packedGroup 6 0x25a449a897712f21e8c13081fd03fe0d5c19681ed057e11ea223c61b001a0f7c60b844709f613640558125127913ee4ff80ab1535111e5fd803109f629bc0b88f591eaa3d5c2238f5a89f7005c0068013024a13ac7d781711ead138654d84d9824a254219ec0a1014627e20fcc2a503f216dc2dd87770bd907e61a380a90c4a186c0e8c6f505fe0a7a0b7c6210d5504be30d862103a208e2054c61b0c4216c42d9812f02de02740548239068e0746345827b046905be27085a903a204bc2da85b30b62188400988a50516180c30085f70c36136415286930d9e1bac11192c7068e0e5416e82fb05fa0bcc0b78989131e24d44b4898d09f6151c3b188f1262220042f2871f0e0219444be8533082e04cc0f2c04f02a905be36785930c1a079457187a302420c7452f89e515a6071c2c981d50c422f6453c816f17f62e041978357031a07e497441e58d9e17dc2c98621067a1dac09088f111ea4c4440d818d063a2f640b78a5715a2179438087050f362b5a0b7c1d502e205bc5e18b81148e272c0f2928c8c1b005c006801312b2257c19e876b11ea206c0c681710c0f0c747d744e18b6a16c432f84e10bdb0ad411c44ff863a1d5a27dc7330e720c7c4bc44d98b6a16c47c282b5801a004c06084d9018d074600b8ddd054904be30185f703a20a92054c2b50b6227e427086210c3616cc34985ed0c42004c452861b0b6616c434984e1056a27e427f85b512da02a4272828b2486077c417882d0fde20c442783c7054a188430d85b30b621a4c00988a509c2487c0ea91930b6a0ad44b68a0b067a139414585930d9e1bac3b58a0911e204bc2a1938526224f12270c5b5056a25b42d985b113f218840068013018e16a445282a50dd6138427d8607088a110c0c290c28c0f3dfc5058661140e280c3128621087e106c7cb89fd0ada3e6c34d87508bff111422191be856b0ad415245fd9f0a17ce8ef85ed8882471227fd11f088244ca15ec0ab1f090ad6310861b0b6616c4349800d002616d406385a90be60ad419f8bd909fe0af45538ad314f202ac0b88f58857b3e140558a9f057a29a227fc989131e25e415ec73923f90ad62f986eb0d9e188430d85b30b621a4c2da859303aa0a7c16e82fb05fa0bcc27f898f131a25a449a89770f420cec3b58261039223c447b8c712622179415e82b522d513fe14f82f305f617cc07e86eb0d9e188430d85b30b621a4c00680130b6a031c2d486030b260ce42fe8f8501562a7c55284ff13a619342f645fd83aa2a9c4f28a5f0156079c7bb45f381fa188430d85b30b621a4c30185f3154e199435f8adc8be716c42d980fd0c42186c34986030cce198c2f6c6bf154513fe14f839505ba0bf44a885470de61ccc39c831f14d113c64c7866712fd138630185f70c4a003430d81d107be16dc37a44db86de4e32257c00d03aa18042fc854913fe15342a5854f0a2e145450489f5127a0b644f884af0352020413e821905f6136a26ec93d13fe136e09389ec895f075410d89bf0ca2018424ccf071e7a0ae4791446d84d6041222dccff0d5d10b600a8816842b026c04c8f488427084c10a8050884f16ec2f6440188023bbc14b8ef888030a4c14d8f2487fb3cec77b82951e450f3e363865916d50ec62eb83db096e0c9a1d6c7770df90eae36284fd000d0ea610c81a8874f2944529801a874312e426292d0873329f453f8628861715f40294007800e0c2a1c3c00719550c9e0038d84864b001c8654321800e1c1a103c007040d0c360038b9885df001c68542a9800e1372151c007175d04e600381388533001c3af4285800e1262136c007109108fe00387da8463001c6874211800e1a120e9c0070461074600384fe839f001c93f41cd800e20720d4c00727a1069e0038e4882f7001c6df4175800e38ca0afc007080101c60038070826b001c5df40fb800e222a06dc0071009033600386128177001c1d84075800e4d32029c007064d014600383248083001c229880700121a1201cc3b30c5e21ea003c91d007201440038075074e18bc1d082a103a6073c0e88041006a02041e68ba7079e031471880070c5a39446fe842d019a366a01cc0510756184400380750c5a1afc01c860d0bfe181c3e4858925a2123c29840518742181c00380750c5a18bc3c2839900a2081419040418176001c03a83a70756088431683a10c0e18bc3c286170c2a0e6429084d700a60c7402080db24ee385206dc00700ea18bc26b80530c2a185c29080bb074e0eac11086110c5a1afc1d086070f0a183439882a107320c7411b804101b649dc75940db852a2eac30681cf03a22d5c3d6815f075a361a029c3a7075608841d082a1039e07446bc8e031cd62a0c73640418e6638f400381cf03a617fc303858d05de014c9c98040819b08ac5a640bb80720e9c1cc82d3000e01d4306862f0e620e842108c7500ea001c30683a70c5e1cc401c839905a617fc30384210b1614845fc4075800e0ecc01c83a703a6073c1cc807505a602ec17780cd0d92196c31480db01f6148459e40fb873200e41d382d301b6001c0e781d305de366c31e8e2481b72eac0e681cf03a225dc49a813712c9033605d80750f92001c1d98039074e0e841d583992646004c61184af1fa502ee2708075000e02ec06683df087214841d08399063a01442ae8af900a6368c3dd88891c7a) (ReplayFast.packedGroup 6 0x16d44b985b1145e161c0068013068227b4063866701563da21a0c00d002608e41a0878a8ef71894310875717f5161e2c384fb0ef6197c053800d0c36004c31085b70b5a16cc3de8a2f086a0f7c11c89ed04560c422c3c6030b0e13ec1d6877b0cbe029c3128017001a186c52087db145e16ac65c85b90b62074437e8a3506122014368875f147e119498e83a30472270c4f681ff04563e0a402d1eb005a13ac14391c71096119441488811f0d1f6e05384fb14821dec32f86030cc2199c51e8feb13d91f2632f822b0886379a3dec00d002616ec06380c1069e30e23d6c9ff025225b23c5cc3901811dee0fd84fb85260eb6962806e857b029c312861b075907ee05382bd146a189400b800d0c3607ec27d86fd0eee1dbc2db877b21ae0f7c8f484eb238907ee05382bd146a180c3008625002e003430d81fb09c6001c07d82a7145213cc3b1d1ab23960c5485341fb814e0af451a875f03f613b48f4475f89e613b48e042bd814e003430d80130c4216c42d985b50b5228bc4b981d1088e27b434980c70579074651c8973148218943108a290eae074227dc625002e47e43af91eb19721d8c27185b509f51d8e8db80a70c06180407d82a7240242cc18a8a2889f7029c4b9861b0c4216cc2d486931472111c27d8a288ebf47e405386250c36004c310875f114a16c42d985a923c21a4c51c856d088e1d5c900475f814e28d40fd870789d6471a33ac00d0c36004c1ef80c71f3213cc7d245bd868208d22c9c30104311596149829b245d13661cf839d0431118e1a7867f04f608da22cc293233d111e3128621031b0d040c682a68677128c20d847e83f7003430d846307bd07e69fb8a1c815307f40ff8f18814f189422382a5014e188405493e5067e16ac0c6cfc50ea102a605385ab0ebe06340fc81fb06761ce44c48185014e16ac05481f903f60cec39c8abd031a005c2de8625197242b422c846309d6429a22cc09d04490cee0fd875f014e16ac2de82a7031a027400b8625197229c44bc81850bfe115c112c4d9210d07ee3af82a7031a42dc22c85930b7a07e419d82a50d9e1d9c47b818d216e1e84145806f1cc246ec882830f005208940fd4459830a25e20fcc75f014e16ac1538447131e29e4569817103f22b9439d90b683f3111c05486250c360a9437a82ff0bee1c3485a879a831b005c3af80a70b560a9c2de86251972111c054861b054a1bd430085f70b2607e44c78a7915a60ce40b8818d215a42dc40985650e7633dc572870d0a661e6c23e813306aa06bc4dd41f9814e16ac15380a908b207e453781d11579116600b875f014e16ac1538625197225e44c48739216e3e2422c860da4be47ba0fcc0a70b56189422380a90c360a9437a82ff0bee07e414f83930cea1ce439b860d15ad19d631284470152186c15286f505fe07e414f8393014e16ac15385f714e21cd453d860d8e1a1e6a2ffd0ab0ada42b22fec147037907e62de833b0ebe029c2d582a70c4a111c054861b054a1bd417f86cf03f218042fb8593047a23d440d818d024a0a7c1c985fd14e225640b48165136606fc7c4800d002631122fec017001a004c0b8816b1f5e26840a383888b7b029c2d5875f088e07e450585bd088e029c2d58625054a18849f28751067e3f122dec5bd054e27ca2deca0312da07460b8860c814f1d7c22381f90152180c006861b002618841ef85bd018e1a4c0e880a713f2282c4b689f30bfa028c48885ff0cc2281c14086748bff17fc342d1b523fa0c5485845ff8afa17fc2f945fd83f2111c0538a0b0ebe27e4310861b0d26003400980c70c063e1433080fd0d09029e0e886210c3607e42238693001a004c3af80c7015216f41ef80a7131e2a9c53c80ab1f0a0c442be870286231c1c7bd424389b23d42053c1d10c42186c0fc84470d260034009875f018e0a94367828b0b260cec2fe897f14d2090c3b1876b1f0a47f447b80a7038e0cec3d0806f21fe46d4112831103f731c40fd82ad07a51d8e12181d10bfa1d7c4bf8447001a004c0fc80c70c42186c34986030cc62a8c3b1833d123e0a0435f476394d23e247af8f79062a1362121c1d10bfa29a43af897f088e0a94367800d002607e406386210c361a4c3b186030e6608f447588410486198c55180fd0d7d190e115943d00dd090e3218169134e4d8c0658f85067a247c0718a1704b20d6412145fd8c42186c0fc84470d260034009875f018e02a42de83df0cce1e2c2be85fc8f17199c14580a9088e1d7c006801303f2031c310861b0d2616f42ae81d10ec61e1c8fe878b12f202ac7c690bf050d1e2e321831523691d8e31286210ea61d8c33391fd0f160af44c8478b8cce1cdc15e89788ec729a4555873723fa3e24115910483a30cfc22380a90c4a186c0e882a48ebf189422380a90c360a9437a82ff06920a7a383c43f1efd1bce30d800d07be29a437985ed0be63e92381c6ed1f111bce53c866714d11bb67bc83151ea51a1635f8a068ceb27e405184450886244408b8dab237d190e26c90908c2703444b846118c7a406a306c739216d17b653c8a770da229ba27dc1712165111e15285ad0b6e02a42dd834b03f21ba43bb876f088e0a7a26ccf53045642c2223c0130c4210d4312801709c60e5417d82fd05e60c7c2238959157a04944c44447801a004c06381d517f62e04223896d131a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0c17f82f907d629fc52489cf07c2294c24c8a7d150707fc7774a7f94fe018402e890e94ff0fac5298a7d1e4e18e47904a7d94be0a4c31e8ef294bf28944e18499057207fc77d4a5387d6075478686391e0512660ea8498942f07fc78083f31e0526467798d671de121b64368eee931b0c74532486580de181c77681ff1dcd181e18a8f1c8bdf0c744e543e180b6018448d40fb84161c9c00b800d00260c0c17f82f9060a0e741ca83e113220fac4c680fb129a25144a0893907ce169e141860687cf25dc239886c81f71c9c10583e100e2189400b82ff060a0e741d283950b4e08dc11a80b3274202dc07d831f07ce1b9c3768b1687cf197c03886250c36188437e868b0992104c02980cb0552176c1f385ef024625e44c4886512c903ee03886250c3618843b6868b0992014c07d89bb8f261d422d3c39d072a0c742d349a5a5061aaa436c1d510d925f62398f1f1e420fcc791447388e60fdc1fd920492ef3bbc88483f7221d222e77d82b91dd521b677f81ff1e45169e393820b07c22644038830305fe0be41ce93330b4e25f44b9896912ee25e44b680610506075c77745a783921c9c10583e113220c0c17f82f905ba222c0918125144a270c5198a29145627b451a826106ae151425286e714821e842d3886c932301c42638415131f146c029498d801a186c9a4491d938e018452443e184161c9c1f084c3074a0c1417c8723023612060388053002e18842ed85d9029e14d41f58e9b25850f86391872705f20c141f083eb0902224e2ed852e89030fac00b884887c3082c39386cf00e2189400b800d0c36004c31082ff060a0e741d28395098e014c08d8119082a105c04e80cb07c20eec1ef85cf0bb617643738751063e4b0c999865f07ce17bc2408959126e21947d745ef947226644328a2889030cdc48e889309021dac479888d024625fc4c084a3089112062f785a309022a6248ec33726be1dac09185a312fd0f9e520895f0246263a105c7230e4e0c0c17c830504161b9c1f348f5824625da46ac0e725050f9e038800d010a01fc263805311aa10341f3862111d7175c2ec86ae87cf131c30d8621073a0e9494180e702120f9c11a8c910bb21a4c96148d5802e100c27e886a90e701c4029840d0a361412105c72700e20c140068303010a01fc26380530e46186c0ea82ff05f20b7437688d507be21cc0849283041623ac47a891d144a28344e181e3261a45f248ec91d024e251248ec91d024e261649c81e3127d24760ea90e705264582475c12911d523d647a8a25141a270c0f1806e91eb003403f88f5024e24e247ac1d5024e251449a893f03c602cc49e81d709d643a2105c00d00fe013c0ea8a55146a27644aa8a1b0392096c0f1835f0246261405989ff03ae0ccc6fc820a90e70c140068303010a01fc26387270c360bfc46a83df081a01c402986ed0c4a18841ce83a5072a21fc11a8197276e173c2ec831d0eb223c44398a3513fe276472d8abc91e325b44b989691cb62622475c125128123561ce88d51d4a21ea46ac00d00fe02d443d488b865e0ce419a8c7e90f721ec440ca3512aa048c4c2487b90e6111c4b94873824a111c4a0486b8bb621260a78534902f075417a88168b2709fc0ea85929083075468342eb8daa0bac38d48318c6e48c240ec6210d5d206e3d386a6850b01c428b8284902f0ddc16a48138a2606f2402c63d00dd1f6e13882548f7b189431088d50ea11eb603883eb0ef7175c24380528ddb189400b85cf09c5161e0ea804f00b6161a321c4b70185161e10d89c2888f04a4093893488871eb44f64341802e00340098a7102d626820e8c1d5043506364f089e30c96273a053c00d0102189430d81d517da08dc1ce834f042e24c454986f71482279402f840080e3188405385b30c3616c4038818d0d26003400985b5018e22942c381d121f243fc22186431bcd074605385b100e2063400680130b6a031c2c38f5e80e3029c2d985a90b0e1894310875703a20d0422380710ae643cc1168a7080e3005c05385a91bba188400988a500e2161c88582972269111e00b80a70b5207446ee86250c4216cc3ab80710b0e445414b91488683005c05385a903a23774038858721120a5c84942bd88fa0df429281bc831b188405385b30b5218940c641d18c42004c05388a50b6616a42c386250eae1dec538844721e60c5484340a78b0e189400b800d0c36004c31080a70b6e16b41ef843509c60af43c58abd03a227fc5fd87730f7a08e20e8c0a70b6e161c30d800d07be005c2dd86250b5a138c15e878b1536261400982230156031c0e842bd8c4a005c05385ad09c6188400985b7086a186c00683df0b76161c3b782bd0f7a0a9c11c8bfb13122a7c5018a7101560c4437691fc83f70a5c88841d19ed601c42c382971ec1029e31280a70c361bf4038858721e60a5c88040718b0e029c006861b002618840fd80710b7216bc2da8a2f07be10d487a843f21f101c63ed81fb014e29042c386250c36074437e8a3522021d742768805220a43ec03890f483a31f6c05385a906820742402c7db0b0e029c312861b09ca13cc37e91008fb7161c0538625002e003430d80130c4216dc2d685b307be10d451c84e3146a1e2c3b78bfa8f17448488d84f32275111e88a822d212d0d0605385b10b52290430d86210682111c3494341814e) (ReplayFast.packedGroup 6 0x21ce00b800d002625347d7805f063e241c26492d08bdf251448e805b098e245a223ceff1e160a5477540fb800e03ec9b7420b8bb21a9a07dc0fb05fe0c0c4e18305000e003439285ef088e12f410545ef8e4a01c42f78305001a0c0c4798085098e014c4eb82ff138624e417c89c7000e004c31085270a56176c2e7840d132610dc4ee813711ea106c4e983cb10e523d683c902b052a4172479c0fb05fe0c0c4e1888d800e1002445c4c90d4d17be18180fb05fe270c003800d060a082e03f840081f70c0c182893905fe270c17c839d072a03ec401820b0bde131438687278c421a9a2f7c9391006271c006861b07d6273c02e890f09860f6c23982830bdd082e2a680070e5103ee2a680070e520c1417c83030a9a01c402985bf009e24e44e383a50e02149c38685db082a279c4c989cf06c604dc02e890f0232032c60e400780e20c0c1828727000e03ec49c820b066e200e25e84b90ed7243c2a0c05d139d082e003872700e2175c02984bd01f60c0c17f89c3060a24e4003820b0c3618841ce83a5097612dc19882370d161b9c439433193a62784487800d0c36004c31080c3137e1a3c05286651d8503ee003820b0e461c9c17f82f9060a0cc422384bd097212ec07d83e10a820f844368a4914b6193c3b3c2931ded17ae15d82b71e1917a60ea8ee11dae07fc76c45e3841240f2198c071144a250419b84bd097212ec1f08a2b066228f2223c071066f175c02943318c9e126207dc007096e12f42508305066e2542003c7230e4e01c4312861b06060bfc1ca80070b7e014c07d89d70b8e17044f389dd0f361d1437e84d70a5e383c28240fb8e4e01c400385bf00a617ac2f485e30e461b3c312861b05fe0be416e839501f6289451985c70b82290c51c879b07061d143998a290dfa29041ab833109ae1d9c29788f707d631c42638267122903ee1ca82dd060a0be417f83030d9e1c8c105800701f61c9c03885bf00a60e7422388030b8e1daa401c86d14a20a0c18e8a6c8ed7082c17c83030e46001c39380710b7e014c1ca82dd060a0bfc36780fb088e1dac26388028ed7001c2e082f906061c8c39380710b7e014c1ca82dd060a0bfc367820b01f6111c1f585410c4a186c52b8a610f3614bc3a2846789ae1bf2223c1d500c2016c10184470b8e170423384c7123a2a5c544828307062992233c917126624a414183831231111e54084c71245080e64e81fd041245a207dc5eb0bd2178c2df8017001a07540098945128224e44a985c70b8225844ac879b07061d143998faf12be0a0c1ab832b10da1d9c64e88f7040631c2003c20b0e461c9c18182ff05f20c141ce83a501f6001c4a289411272241c4a984a9066e2544223893d046e08d42338461082e1504240c05f1299111e182800701f6254c48384a9066e2544181893905fe250417c894504161c8c39386250c3607540eb84470dfa4bb41f5894d00be222c4bb444786060c14003893905fe250407d8953120e12a419b895105f2251410587230e4e0e743738955088e12042a0ca7d10d91206038805f129a12fc02986ed0901111e0388446866f0c14483830312720bfc4a082f9128a082c3678071001a004c16e839d074a0e5421c83370dce25542a080c3088f065c2234541802e00340ea8013046e118c32f876d12b60c7c7d7828306ae0cac43686df0412327219bc90704ce072c16e839d074a257c3d083370b46150449e8237046a197c04e876b11e623dc3e18c7102060d7c0659283127d150621c800d0c36004c310822303ae029433380c30d263da2003c0fb04161c8c39386cf03aa0c0c17f82f905ba0e741d28a531262271c4e189d7121e12a40038235137e0ccc131854113a6029447a86e713ca22343338f771f1a0ae47d3454180e212fc0298417079627640d385db0bb215044ee899313ce16543714007860624c44eb80fb121e12a417c8a5304161c8c3938625002e003430d830514fe001c4e94a7f813a0c0c48782ff13860be44e381c904161c9c367800d00260b741ce83a5072a10e40618237111a1b9c3b6846313b20c7c4f085410b3a272c3d2826b1579223632f84390c361884345888d13c924c653f8a5301f6082c39187270d9e003430d80130c420bfc17c830505ba0e741d2839500b6245c48a8923151e0274549891f0186128c11b865f15a21b9c498868b111b0cdc2d184c50ed6105c47983bb111a1122568c9150392189430d86fd124e1db423185410b3a0c7c49689190f4a09a455ec3571cf52a4e3128017001a186c003c4bf082e0f2c0038480951f24540ea82351222075c64e8283063a246253fca5301f6200a52fca5714720a0c538486583fe3bd2401c20b0e461c9c18182ff05f20b741ce83a5072a2194373880311eb270c439c12713b1200e436880314fa049c52a480390da01c40ea8a25122a28cc52f8a350952099c7868541057604940aa89731006065c3e1940e90cb01c4312800d0c36075400986210dfa219427e8873097e1314219868b046e030c0cb8a7f10da23d452f8a2f1e0a3dc478448f594fa23d253fc9c3024625a2432c1d510ca271c4e1849914fa18dc77f4a7d94fa0ae41498efa94fb07541498eea90cb01c42828865082a17ec297486590da01c431286211c1e0aa402985db0bb214a43a8831f10ca3b6c5238137133d294e07d820b0e46)) (q (ReplayFast.packedGroup 6 0x7cc0f88d470482211406e8aeb01d236da096ce19173e37540348d75007a07240e581c51bf6008c0fe806302571f3c035c7f9027901a66fd88991c6a392c5cf8dd50392071c0e2802d00d2386402481ff1a3239543178e7909ca04b43f587f5027901a644c8e35006a04ac26681c907d607cc11781f715d234645dc40018392072c1f68b8700d600040344bb98c5e39525d7c00904212eae2d88052974f16e40294b87970e37ea422c4bd10892e7e2968e2e913337ec0188e6909d622625ccc7cb0fe52e1e1048e4a96d71e641668e5896cb143c0294b57806200947764b53833630b25a7c5cf0b190dde1278d4506ee4bfa5a6ced11d8a3b3c0bc8ec696930edc9b64b458d960ee49694b3d805e009c0108ebe9667480c31991f6964f15c42b991da963b18e48f64b178c124c2257dc5d515de162c0d1809b01d216ac21941418576050257cc26f046e4e8411a4aef8baa3702214c00907b210a41f5431986560a0c31f885f06312bb645781fd0f150e46130833307210a8e19f82a295d3175c1934ae58cba238a163c297058e4e12570c393073e0952422c0e710892b5e229906a8e9715f43a58053098a1a9a569c68f0d261de45214ad1810a01fc263840c957b1aac38a86a695270e7c1d282a0951f11141158072917f0fec10488be9503449c14a9262840f081c2714a7f821a03b253ec58509c5296e046801f0f69245e1be8916948709fc17a8050865f170c3cf81c7065e290a529c27f219a348240fc7910cb21aa211ec1af103e4d7c28486cf0479290e39d937c841f2b8402f864f041d1fc696787f1048927961b085c9036526f620183ea930b18bc36292fa8e2b0dec3cd43e989f22614301860107d21c54499498f8d16399c347498d872e1e6a38ac4f9130a0fa430186010bee185430b862d0c5e138c008811d017a10d429b849f0e2a4fbc8a8898d2212483c90b905b242600b414d8095009207fc948498d931a18dc83b498da86a00b4149863724ba025459547159d22094438a8d44930b0f641eb800b0c2e138a218c42f0862185400483de92ef123c707896189f213d44c7493387be312c1eb442d885a084233cc48f086e10bc2168457089a19e41f586490a96014a3f2c36b02e91cb61dc83b717f629cc4da898b02d2421a236d3cf0fca11b233bc6770d7d168637387308b371b9c396453f8a7e166c5f0859517c5166e2cb859d17d514fe2d085a50b36349a175c53f05d515d62e4857487ab18ac1ea86f4922f17840de48f78b6223ce25f8052911b00cc04b8c2f069a03023f0c4ad0d651b86386872a8db71c34695446d896a11b2348d0f723a608ac7be45eb8872199c1de869107b23e622d3c33f06da014210ec3df100e363a082ccf90c5a087405d868681f700940158eb6800f04142eb810500e20c0c17c830501f625142d3891d000d169e2ab84818972014a003c2ff05f203ec5128305000e00341818085080103ee08280fb000e01c418182ff060a153402984a1097a12e425d887307c2100448a8a3d0902193c515448184ce075478388f303c628321f0c3e10902241a159c1d50bd621b2082c071020a0acc2c3c54d00a50ace15980fb0b0e21b43f0800703aa0bfc17c83050b4e17a415b8447128204dc2ed89988b0f1f8408280fb000e01c4006830305fe0be4182839d074a01fc04285570db6014c38085bf122e1afc3cb87e72506038c28e80cb021208d447b858712a62aec4fe89ab0f3e0ccc13086e08b0f0b742c38931039204dc446493192c224f449b879f06c61e3c1998261038a4c1a2c3c0cb00e2014c2d385bf05ba24c449e858703ae409a498c1c9126222364de89950f3e0d8c446493180e20d840d9882512061e3c0938507159123de4a08a33148626641b1878f026e1f1a3f0c2b3020a03ec0038071001a075418182ff05f20c144a28a2503921f8447b84468fc30c1417c894503920bfc512810501f6001c038800d06061f8447bc07f010a155c36d805311ee245e31087970d4d23de3808a5105ba0e741d286bf0f2e1f9c530928301c61e7c084899d046a0da44f8888d8f1e0ccc13093068fc30be417f8a250566001c31b83fc857f0afc76e8ee28dff09a41308a068b4f005c2ed814e857f07542f582bf1e4d0c7e4c2894485670414038854d00a60414027831f01f6001c0ea830305f20c141ce839504060acc2c38061123a0a0c4c64587802e0034009839d072a169c4a2431f809e041407d800700e20bfc182894100c228ac2ab80530567155c39485270829041607d82ff060a041418f89410b0e018448a84c714550416182830310e6182407d800700e2003430d80130c420bfc4468a33122e28ac08284c9098628f421983db145e193c7968f35077a106c51a93a91471041618282ff060621cc4468941122e28ac2a28a3305f2289430484a101f6001c16e891511ee099c94180cb020a1ca443687dd0fc21bfc3809305100223140aa8867056628f43c7869d1485245e30480070c421314353870d0e5123de48a8a3303aa004c50680ef03c6035476548f3a506032c5c34873801a01fc2638084863f21cc263830505f20c0c07d85ef0c12001c00b800d03aa004c1ce83950e52080c1d08283063e246402d8fae90e70c1417c830301f617bc304800703aa0e741ca872904060a0c439806107c2299426492d1063d) (q (ReplayFast.packedGroup 6 0x1de406282a1053a093c33f87810772187c1db872f0f2e0b3419086af0ba22fec1c4caa1077a2afa166c54d049e031415083b9076e0e242739131227245142e7856d0875093e181827f1a420ba4397866d049e0b3497f467f84f619fc35f47818ebe1e040eb8a37077a28c23c0ca01077a27ea3afc9db077a27521fdc3b3076a0fdc1fd91168dd307cc00783b3076a2b4419786e91389139e2a683890ebe014c14e82a1018a139c3c083b9076e111c0d1843a8f03188c30f87930eb21744357475f853a153415080c50b5a10ec223876f079e1ca2223c3b907660ed41db844689cf0e2414e80c50a9a0a8495a84e700a616cc2dd8777071e1b92273c4e715fe16861dc8019076a21aa273c3b907660ed41db85cf079e10ec223cc1707e6406a21dca3b14e60a0c52c4389818a07cc007829d076a0ecc2a6840d059e2b440418305071e2bfc140866d0d7e1e643bb80530bae14ac3f3824104a60e2431a83b518190e261d983b5076e484c9048fed221e487483090bb006238fa167c3b3076a25f214ec0c5076a0ecc2a6840d0542003c5338a2d059e292c141829d071e348456889d103e6080c1fe8a83088d0a7606283b50766153420682a1145a299c1678a4b05060cac3738a87053a0c0c13f866d178a0ba214ec6cf076a0ecc2068a2d14960b7c1dc86230c32187c1db89d103e6080c1c486bf0cfa19fc3bb839913ee014c0eb85bf220e380414e910d22163814273885508750e264e8800f04ea0a0450a808303c63bfa167c0c5076a0ecc2a6840d054228b400782f9273a1cc42d08a87059a27443af82cf04f609d414089f703e2020c0eb90fd21c6080477642cf85f219b416783888ebf0ed41d9840d0ebd0b3617c827f0cda0b34174475f824e253a374c1f307660ed419789910dd224ea390c3b3076a280434b89da8e13003c04283b3076a100438384730dd2251c141894a8e0f0ee41d98a8705862742374c3b3076a11cc03089cd05062722372c3b90766067436ec98712ae048c51b46998f3e4d02062c0c505430d2c150467789264b0a235c67d08d503160628677000e01c42a6872f0f2e014a34bc1d7065d19de062867703aa001c338846300e2004c310854d0e62168402985d70b9e1bb4251830d0fee109c4788123024a28d233bc0c50aee01c433b855b071214ac0294677818a25040ea80070ce224e417385770e02118c03886250e2239644a2872100a6175c2ed893112a519c613f82188cdb1afc3bc80508aef001c69544a38c424b0a197c32313220fec1fa912886473bc488e820121cd0c6e18d8bdb024e2ce218dc12916c10ba61818218833b1d7c38391ea818b1b7406286c705d20e7c1d2831b0e6218040ce87848637031436e86e526450ba606286dd0cee4c8a062c6dd0e120312161c78b0aca07fc0f988ae841b075c2008f6704023d720cacf6b05263e3a062c0c5032a067633682e8832b1afc1cf877e818b067436e87010e421b9437390cd14a618a41cb8257073e09ec13a82810cda19c41c0933f0d2e083434c81950f3e03141618c7919022e6c6278c9f06ce071c19a82e7266d0b0e380831b06460b0c197431b97c6331c0948d2685870c6c161432f997633f40948bca86371e7c1ae873b0f1e23f4982885f06362e442bb8bb4858731945ef8cc519f60b9c1ae832e818b031429f870106460b0c251878108361ba465e8d0502522f32374c41b0b861e7c1ae873b259e23f4982885f06361ba42bb8bb686370cb40b8831a8f033dfc05580a515ee2bd4578873b03ae44da251c78109460d741b38cb489471e7c3c784a317a233040948d088f032f9c66681291a69128e48087c3260a128c3f88577172a2c443c08c548fe3128c5dd8b1f19661e0605580d5020515de0eb8dfb108d0b0e3cf870105862e8464c8c8718a6328c0e3835d0b8e23e442342c38e02170c38885770f020b0a2bbcb13192e32346268c7701aa0d8c0f187f08587170c1ae873b259e23f447f88a310b215dc20d8c8318a231ec64782e703c60a0c16147818b861cec0b88b9717122bcc0e588da8dd32e5420d8b92832b03140ca8be517aa33220cac1950dd23dfc3c0841b17e604a46a146e999c21ba46694bd5825234a23c0cbe9025234ea374c41b1efd1b763c08bd50e5e1cac30086dd0c5219b435f839f0cb21ba25eac781074a1afc33686290dba4dba46dc79f06ba236c42345958b2a165c2ce8c6c8b2b31a42ca8c668f031b9433b83a50e551ba63c087830dba3052338c5b70ce21e0a150c2ff0dd20a825e1c1a70b9e00dc22f8326977f17ec30485308a3b14749688bb98982014a5cfc29b1afa07fc68a88ce970f18f4037862896a7112c0294aeb87e62d5244fcf1307763bb403781d51e32086c20881ff07e6273a44cc6c30c563eca3fcc7790dea4f5437c47f78d86195460847f3855210ba3f5c4fd0f511f3e2418e0e8f97146c27c805288cf3c6c3198f18884713b414d889e854710fc62f8422827b1d745a9412d8d8a1d24233412b81fa0a8a06ec0110c2e146c271850f085215e41ff8052810f12e426380ec80d318bc27e86c507ae021c98e40019bee38ec0008e450a4238ba000ce2d113238d40e481c5173e375403484031aea00f4095800080d32e7c6ea81c9039607140348d75007a04b41f58477027a1fdc3f992d50f9637ec011806303ee) (ReplayFast.packedGroup 6 0x1aa236ec00d0c360f6c5558a9715921ade1de86768d33001c39844598cca199c56e41fb88b207ec8a3469783aa27845468a070d2e28f2343c48b00a50d0e1a1831c8cff11141884341868205c40b489b28cf71e943d18ada8cef07541978677041207f48bc467783aa19b4796467386f60db43a9466d942e26422dfc5d5195109a613486b68b771d5c2e987528b3b07140e58b008a7f3b040c28ee685ff1b0c3b688990c561bd417f853e8b2b172c3e3878885ff0bfc96345638b56173c029455b81a603546054025804a22fa2abc5ab0ba24c0a29fc0cf0caa18ac3b6868d09821b0c37a889905fe14fc2d5855700a6174c3a9833f053d155e315876d0d86153437a453f85fe1fdc7108371067e03f402841ff86463cb40ff8f008a7b0a5411592a300522b7a273c0330b2112ae32e8585085d11c6229862d0d0e15441ef4447852e06521fdc00b15d10fbe2b88fb527850f966319284875f0bf49c043aba07a0ed431a9038874700bc01690e6871f17ec32d86768713025c084885686ff07541da80df00350d762688fde8637057c1ef42f981da312407742e987721b2468f42d18c562b4a167c01100120b3631783aa858722e4991429d8046359212dd13b052e443210fc21f20e213ac83f421f89da13cc835412984121592007c27f0d7e003c2a6827f06063484397862b0d8204a20ebd2ff043105d62c5842e8253328468f400f84fe1afc18180c5076e186431183b903ae1a0410f86fd071e1cac39883a3059a18042fc853b025216246a787010c32188c37e83b90766197c29f825b058639d40078a45024e258a007c019001e005414e8175259e1a6447e935f059e0ebc54a84ab15510b3e51684ab146105d61aa835d06d205d44d042c38032003c00a8a87153a2b1c5658abf136212ac39a867a843f154c10f830327f10a762e185cb1369096e1ba821905a206f210fc27f0d7e075c18185530e5e0b3416185f7077200641da86531852087c72f814f049e1abc1bc80e303a6298a127c3b5076e039424f423d81c63ad210fc3b905860ed418185530e5e09fc35f81d7059a30a409980c50b5208142fb868107664c4c127800f076e096c5e4821f0102051c153837f0d3e08f43088b8084b71a0400780150182139411183b907660ed41db827f03ee01440ba821906524bfc74881bf0d3e1cb412d823d182e406c94d879d07e20fbc1f9882f053a2ae44928983135a1e8405188b0853b0edc20d83e521b22d747cf423d87720ecc56a8a7313162b6455989b5053a1cdc2e3816904790b36181870f0d3a4bfc33842c384fe075c35f86810aa60ed41d993130772003c845429d94e60d7456c425b94622aa44d48aa114d611c4527424f8772003c2da908a83af0ee41d986230c3209fc35f8653018a1a4c127825b03ae1bf212dc303001e088417483b30c460edc1c7872b0e620e8c0408b6b0c023a8402880b506a5093e181861905d2188c5c580510686093c37e838f0c32188c37e86e4849f0ee41d981d78b62154c28241298c46396439540c584b60d14062830304fe0ba45c58050818b031400781290aae156c1db83b308d619fc00a808503ae0a0408d8427018d075e094855b0aae031400780850542154c12d8345076e0ecc235867f002a030c1278d4d0dba075c14e800f010a0b0a14ec2f9064207c414e412984b604a415342c383e60a7614e893b024a25aa14ec3b3076a0cbc14e8a171e590a7602f80611211093e00780150186020c1d983b51a9a1b740eb875f0f020ef44c8805f1241075e18d8a2c825304a4062861f0f26075c3b685d72585075e12d874902521e4c2df80c507660ee4374824f076a10341db846b001e0a8433f8729071e1cc43808ad105f20a745168a37146229145138e750a7a12ac2ce81d6853b07cc1dc83b30e0e1c841618e750a7a27542ca89e9139212ac0ebc3630d3104a602981290ede1dcc39883a50d7d04a6062867f076e0ecc23580530b760ee437482a10b5a093c1da840d053a075c4ed812912d50a7600a800f018e0ee41d983b7145a28dc51889ef12ea28ec29e84ab077a02ac62d8da125ae3e5c2b1867283af03141d983b90dd2014c2dd867f03ae2804094896e83af096c02985bb0b5a03141dc83b703ae0ecc23583b5081a1ba43ad8309053a2fec1c48a8a853b0ee41d983b7223644648928cb10ada04a44c5425b818a0edc1d9846b001e0a8433f83b9076a1534206824f0dd20b34384825b00a616b43bb876f256a1afc60b81f1050228ec4ef8a050106075c191425b818a0edc1d9846b0772153437482cd23861c242a6824f018a003c1da83b3081a0b3c04182810d7e1db4391872f0f2e19b41dc86e9053a0edc235867f0542187c273837306ea1abc2e88447143e28ec4ef8aa1140a2afc4da8ad904b60ccc17384ab0b3a14f437142cf8a9a03141db83b308d60ee437482cd049e0a7415083b5059e470c3f883fb13211fc61d983b50fe218d479547f184120a4c4e247238e12031418282f90e461682384c0c5076e0ecc23583b90a9a1ba4166824f076a1034150800f071e1cc456882f90e1207cc2738a37138a2bb479646e98dce16cc281446b8b6e11aa166c54d049e0a7406283b50766103400782a10cfe1d7c3c086e90e620b3413a828103e2020c19746e9860a0be437442cd8a9a1afc3bb80530eda)))) (q (q (ReplayFast.packedGroup 6 0x4944ff86eb1412194429f42df80e2186c310876d05fe033c34685491771098e1078171001a020431281d50c4208e417082350b7a0e743ba82170ea6098c370891b07c21daa131c6db11f9083e0b8800d0102251c0a681d50e6625144a68907126a098c49e82390cbe0b844a082df066a083c11a85bd073a1dd44a4821712be0d5c49c87a10ac2099c9cb420f84ae09dc137827b12720c7c107895a85c30d1c07e823484c7253448384b3126a003404089470142074449c83e105c235ac13142b1856e0ae4697426383aa0ce413180a1020e3ae41588ebc8b8329743288a48875307540068081043608e41d489cf127226fc487818d12d201740508ec08753003404083e1062f219478c420d8c36188434588bf0d1e1dd411a8a9310f61ba4192417192d61c9c48985db00e2152c02984c5112619ec436894f028e188400980cd097e10cc25083ed029a189430d873302e24e3c3ab875926c6032c077898f1cce1e1405581c70df63dfc42f886b09fa255c4b185c10622293418b8a2e82e300342ed80710a96014c25f84c5019a189430d81d5002618841c9839f073a06fc1d480ef2636263c11c80ab114605c41a286f711b608344924171844a08e4055889910d625fc0b88a6892d7244c497c07103211c9e489889310da253c0a380710c4a186c39387450dee0644038887b09ae4caa489c621002601c42ed854b00a612fc262800d0c36030448984270d1517064a3892f120e248c48f85470b820cea4b1c957034a248c20d891e92af2ad420d8aa292a7062c3554913801a004c2ed80710a96014c25f80c301820d3426280cd0c4208dc13786aa9127001c2a58bf10e4f176c038854b00a61314066872690db253c0a38621002601c406685db0a96014c25f8433098a003430d81d51126001c150868b1226030c15280fd1c3a1bac05583df07524c6c75d80a51f0a300c22c886c9127176c038854b00a612fc2628893117e0a92449c5db00e2152c02984bf019a003400988930186244e38f8bed126206fa449c621002601c406685db0a96014c25f8433098a189430d86a706fa0a9444986f507364e349c448938472176c038854b00a612fc3108013019a10cc4a78147098a1a9c0c880ab054a4b443128017001a186c378874509c60f7c4a5889305f610140528ebb122604944b4805b1215029611c893d1272254448380a506220cf24a7c5db00e2033400982f91bc921b602d891e88df003400984c3017e11ba374c071001a186c5c186e90f09122624483ea87ef0f9c1fb89c28f170bb490b829b22111d9e3b3886c87ef075410d82a5001a186c98e840108e60bb41fb8a85025227621fbc1d50f162bb42b283f7139d252e312861b054a0a7c3b886f4928f072c0e4890692771a740774931802609e413780ee924f004c310824b26f124964e18c0303f524860ea8e9e8a83246c197c3e1121e150449c412983aa018419781291281246e2008a3f1386246c515447383aa11cc10189ce9237194478c4881833a2202489c95513b2016c4934909833a27645618ac10c9a159487e43fd801a021449c89c3139e0634487805d07f923f6312861b0eda1bda47cc071266523c64ad893d0cc6257a18cc31913a5236e009800d017e27b44b989c3147a290448a80a10cc60cf238fc393285502ae38f80ab13f122fe30d86212441200e00684b90102186c310868f0026030c0ea821b06620f844018ef71d821f2479c43318972003425e8083066224e245cc1d506ea4e6a458c375108121964328adb0c9e2a42432c64d0ca22a32401c1d51e6a21947824331896e200c198453980b614e244cc61b0c421a3c0558f851132228e4b689ed024624f244cc621002610cc4358f7f0cca106c55a431993c219944df40ab8e3e02ac4b641c7940e27c44b689f3122227b450187a504d60d5c0e381710631217e30d86210d1e004c00680bf044a1c7c42f486b953e2b343328f8490bf3dfc7bc8f810ade297a38fc85f01421c7a42fc90b014a25fa07fc9e1138e272c4e187a501fd1ade006861b07be247c48d86b7124d2166783863d1e652156327866124d20fd479c471f8156247a22cc4590e3d0cf60ea8f771ed207f476140ab867a02ac48848479222017449e407783aa09f403b82168fe3029433281a48f8f00340ea83010102086a38fca070cc2282a31fc69d01de4d8a0c9c1930e3d0c5e18b866514d212fc5324317865a09ac0e58357050618fc42f83168f0318f47bb477786ae0c623afc65123411d260ea8621097a17a435542b185624fca19dc33b0b2e36b239bc48b0026188407784c90d551cb60ea801304e2085c53f82548e531ca44cb80d512191ca606c80d312251c8600387208e47003426484c501051c860ea867082270034310879500a21af408986ab0972020a2d1c01301d612f4079459f8b3e168c54d444b8c1201c400680130c421414117844b08651c3e30d8621096e12ec34545e984e609522f1c00d03aa423a279c1d50bd213cc0fe85e289e707542f49023040240ba1f3c61b0c4a1bec006931d03aa0f9c3c5832f15090f9e30d86250df6003498e83e7145604a420043e78c36189437d83e70cee0a4c51a8a3f09e613ac328926e8e131e4416a470783aa1c1c10082091f6d1c1e0ea8fc303fa3f42176c29305d91ba622e83da8dcb0adc03746e388c6) (ReplayFast.packedGroup 6 0x3fe07f811308c6028c04e80a700e2189400686210e660d541ca87950e3e1aa4353865f0eda1a241b68373019a175c39887590e2e020c3d6886500a614bc25084d70d6e1b74133810312021f0c590810704d2017c54641038ec21e244dc8705133903fe089834f08c6028c04e80a703aa167448789e104d6040c13782370cbe1db434489d30fc2069459080cb03164a0c9fb836d25de03fa081c9e1096a09ac05389930e66270406881030fba4c1467b812f0e8e1d144e589dd0b8a05dc6dd412f8ec2279a089c0a300e2003400982e100a6044c2608bfd01820d3435c8236822701c417080530146029c0ea80130c4204bc38f8113096e095e0768952841f189431083430ea5044e053801301460b84097800d01820d3411b826f04ee0e9438f807100a6005c0ea86210d561aa440f848702260b5409cc2c50a6d04be30d862102721a2a051c0a700e218940ea80130c4208e405186810d120b84097820f00a61c3c07686ab0ce6062a107c12f014608e4344820f0d0215242a68285001a153c040854d04ad04be13c8e8b05423dcc1a3812e841f152c107432b8a2a014a170c6250c42173c4dd42a18472028c34480710c4a188413c84c30b7a16ec029425791fa075a107c0710c4a188425f81a71376014a0ebc1d504360a841fe412f8a92153c43d40a38472029c31280130c42028c231827b025e16f47b98393073a0d1c3a9869d03ae1ee434d80f283af188431287530eae16ec00981d70d3610ca0ebc0a7002603ac038800d03aa16241cd82ff0dc2083c16a86b900a6075c2a7854b20061502107c52501f221ea051c2390c3618844c780a30bae1aaa106c7291356248c0688a18814708e4310861b0d160d3c03880a300a6153c2a581970419028e11c88bf0c42186c345834f046a2a4c13b8257072e029c4c78013069203ac32f8071094218245bb819705c2028c198836f06b2083c486892d122a07141ad87a50655083e05387290cbe01c40e5820f06b603444b88a0d1442286419a82e7019a1b7c3278a12841f029c0388733136e26644d587a5019a083c3bb8ceb13390d661f081cb06fa26dc4cb89990f4a0d64195c2e706564b2435943e1921a05a4485437d82d2184a1b7c99f1232034450843318e0e3b32051c993121e27044e989e11386272c4b480d1065605a42d280a30f550b86038800d0c42020c06686aa847b1c1c76940a786620b840538621047a390a198c2e1066216fc05385db00e2189400680130c4212f4029836f1bca08f40df93630a260e4c3a993330aae1b8c063436f80a6153c08b811504fa06a219cc1d50bd10cc617085db0c4a18840df936306de1d62170c0a70bb6003430d80130c42039407182e10c12152c193833107c21d1421b833908d61aaa19cc0a701ca1884009833107c21d1421b82e10a9e152c19c85e70bb6003430d8609064e15240ea821b06fa273c4eb89d913a627741de841b237d0df6170854f0a960ce42f380a701ca0cc41f087470e8a176c1be881307d615342a4807107ce0a941a58e2126660ad218fc31f00dd0f8617085490c4a153430d86f50a9e152c19c85e70bb60cc41be8813014e03941f582a503a20fda1d4c071032d0e2e142887a86930d3c74543398672029c072862105c2152c2a780e30d56178c1c54339814e0b842a585db001a186c304832700e20cc41be88130a9e15342a48625074a046c0d482fb0df624bc4404331814e0394071881c85c3029c07185db00e21cdc02940a78bb601c4053854f00a6051c0098de509160be2096c70d0a6d029e09680a7069223e2150c32f062d085e0ea8f411e8a0ae47a64171801a02040ea84cb04360cc44328802825b029c21380a702e2189430d8621024a152409686f7000e085c5f88752842f01c499a412d8a9201c4312800d0c3618840c893350a1a1d5c5e183da824b003404080710c4a186c0ea86210dfa4ccc99a839f073a1d4c10b86e10a81029e00685db0026049406080a7025a21ec03886250c3618842a4805308be2e0c61586f709ae001c5f88750825b029c009800d024a02fc06085db0c42118c1a78689046e09bc43d8325096e1aaa053c013001a049405f80c102e204b43ad82a10d1203f405342858c4a186c142412d8bb601c4312861b0c42136c3a9875726c604b402982a90a9a0a1637a82a4825b118425b893117d9049609682a5025a05c400681250446176c30d80130c420b7c14282a10de20ea498e80fd27061afc05584bb1f0a10cc18884e112fd0a162ed812504460b7c09684db02e2189430d80130c421d4c3ab9363050a0b8437a82a9073612ec260843285c301c42a680530d3a1cda142c3a90e1a1d92096c12d10f5098e0038e52825b098c00681710bb601c430d854900a604b428683db08ba1a641d4412d8bb601c42a4805304c6049411181710c4a186c31082df0752001c3738d2b0e1a1d4c3a8812d08960e6a131c00d02e2176c03886250c36004c310887b0a92014c25d84c108660f6c845839b0a1a098c37b8771271e18fc3ac42638c42004c2ed80710a92014c26084bb08660e6c31286e70eae1d4449d92dc824b05c400680810bb6049411c82e104c60e5c13b827b037a06fc4988285041e15242a6881305fe0f9c1fe420f80e2014c25b820c824b083c0b8800d010227d44b68847114607444df89f5054a)) (q (ReplayFast.packedGroup 6 0x44c3ca8841029e0a942a4887b0a96153429d85f90c12028c038800d00261004040811704da143c0c88427071202d410f8b17024e25144af895512a213bc49f4127824e26bc52a8a85155a286c5628361026e129406c859f0ae9045e13e82a510f601c430d81d50c4221c429a869b0936045c10c80b5073a1a3c3c281fb11e211640938a9a841f0a942a4854f10f601c49998393041d0b862f181d0858b01c400680130c42014c65086bd073e09c413e86ab096e030c0cb42a1801a02040e8420b80e2004c31080530566082c0ea82a08567122c445810285430db43ed41d78c42175c0eb4263847a044c03881d500a613641314269a50619c20b2c609108201c400b81d5002618846508301029e05943d6853682270a94089421f8f421e8c571420383aa13cc1598137040625744a682bb056e1d7a0b2c0cd0a96095c02980ed098a4fea089c0710c42044c06681650bb208f40ebc3070d5e0db418e41658226152c03880cd0146029c30d81d5002618840298257094212fc04384c507421a3c35386ab0f2a2b84941878505aa1cac0928165134e27e45268aa515462a9c4e981c506c20ccc331866e82cb11640fd4125933227b448a8a3d146628bc06987f0822701c4089839f024a075c35d878505c205920ebc12502260e7c0388621023205960298071266609a2092c113074a0e5c0eb80a7002e17ec3048129058a0cc2089c0710226153c0928393073a0c1c0298165025300340418723021a1d22092c1130a9e01c4310812900a21e5410f80530bae049210fc7950c42098c1b6820b8d5212ec357412983ae044c094854f0f5a029c03886250c421ccc1ca82dd000e055c0bd821f00a614bc10586e909ae13fa105c017002609b405180a700e218942719333063a098c3a282a1061e1324260869d04150c3e006861b263a246c23984a10026188433d818d0d2e1a342378925018e1bfc22186b500021bcc11288c7065a0c3c63842a1801a004c25d84b7097a1c3c0c688db0156031c2b28f6684c7028c03886250c3618843a987850d721a9c25b868e843f04cc3d6807103aa18842eb85d90a3e1abc28383e704aa271c4c989e313ce032c1b187050b2904a62a787ad02520e54003817b054214da0bdc625165904a6310833100a2175c2ec8125847a0db4357411383ae098c0068017014e053c30d811302f64c74028830706621534134820f024a0fac287869b1212087a092c11303ae098c02880a7060e005c0a7833104d20d4430d854d001a0214304817b263a028c310812512360f4434986bf124a13cc094815312990cc631287ad27d614da183c2e1068a08f2107c351041d098e003830682f701c400b800d0c36152428685070f5a0f6c26b817b0a3a14dc2ec82e1047a1ef49b3411383ae01c4312800d0c3618841c9879504c60cc42a4850d0a0e0f6c26b81130ea1098e00680850c4a18843538263031a1aa44228717065e0ff43b3849914490cc61c98071266621ea0ebc6250c42075c1c9879506e60dac35486af0eb212ec154883727c621ea0b8c4bd096e12ec0b841d7871a01c400b800d0c36075441b808506621524286850707b6135c0bd851d05b2147c02984c30982075a198c83700e2075443d84272666083c1ce8708856b07543d685150a2e0b62150c31d04790a162e581b283db1e8c0f6421f802e053c4cc8a25146a250409b821e84f326644f68973147205ac1214195888e065414d8f6084d72654068891084d315242a782a510f5095e2a584c700a508f631286210b9e4072105c00d0026031c079820d01563d0a089c67d0f0903fe2a6854f0e2e053c43840a380e2188407f80a3019a152c26380530bb2095c17040b7933a294406c8a0e8147028c07f80b704f201c4006861b07b6044c088820b047a178c042839d05f608dc13488fd17a509a611e800d022602142f180ff05f6028c059887a847b028c07f81130222042403886210a9e014c2eb82e104d2118c355420b80e2001c2a68d2b0bc6014c29580f8825f014c08cc5d70415044e08980ff108a09a412980a3021602cc13c80710c4a188408c84630d7e1a7417081d30ea2014c00382a90a9e0e2a08cc0a301fe042c05980b700e218846a585d900a615242a7887b054a22fc15a411381fe044c05180ff016602dc05380710026168c07985d700a615242a6854f10f60a1415282b508c622fa089c2790c42104c08c84bd0d5503fe05380130226090407580ff0a9600342a780810c1215340e8832f1e32063413d86bf025e1f9c10687910c663b52097c0ff001a182405180710c4a004c310846304f61afc34d86810ea64cd4060411381fe152c006854f0102153405381d5002604bc0e8823d065e044c783418d90ca0632089c113034a219434f80ed04d104be09780fe847b03fc2a5854d001a153c04081d1014e004c23b80ed04d2270439481a5047909a631281d50c42062c339879504af118c35341a59426288c32889c0825f152c006854f010217e430d8609064e0744097832f08ee3c441f5889e825f152c006854f010215340e8832f1e32044c0548eec8227275c4e0869f031903fe0898463014e01c40ea80130c4203fc13b8219072a1f1c066825681ff044c1a784630146029c038800d03aa004c31080ff0206062c35586a900ea041e25b93330181040e076849d0d0d) (q (ReplayFast.packedGroup 6 0x342a785f900e206a405a82df0c121afc140832f00de3c6415f85c1138d0296000854d010e02d405185f905be153c30480a7002e004c05286bf050203ac58b826d021a05ec424410d874a0e5c00081d503ea02ae28c82d4814b00042a6861b0c4a02d42a486fb0dea153c053801703aa1884354881f0f2a1d143d48535029e0bcc16a4087816a000405185f905be00342a780a700e2188404380a5019602ac08681a908261aaa086c0ab014e028c00080b50bf20b7c2a6861b0c4a152437d86f50ee2021c31082fb04fa4b9c02840ab8002029c05180b50bf20b7c2a6861b0c4a152437a8771010e0294065854b07d64a0c1c3817b015601ba085c63d237902ae31e88e4814b029c0518001016a17e416f854d0c3618942a486fb010e152c304854f001a01c405281a905f6178a052c1d50026086c05280f3256a06341f5806f0c7a4742052c1d50436104c0c68fe0810f152c006854f03aa004c076808104360cbc043820d1d99021e0ea854b0a9a086c30492b500bf063478c4001816a028c053800d0c36004c31080870002017c05280ab0866033c08584c90e46131406183eb07b60494348810d024e17cc7bf833d08f2275a093ca99134e034c48f410d8d2204341158ce8824b26544fe80d312210436310801308661a441888f7f08f22a62085c0a50002032c038862100a608f447581d5032d02ae052805f016a01c4260856300a617643fb84a2814b01c4310812f00be00040658087016a028c0538625001a186c0ea80130c421ccc2fd82df022e4b44353928315c21e5412a874905aa042c25f843301860294439840508122bfc21e83a9015603f418e86fb024a135c0e381271ed20a4c7c640a5821612fc0ea805f0bf64b4400080cb014e045c94186210d4e1e5416a80b5002e003408680a509a614ca093c22506220d044bf40a580be17ec00680b525a2042c25f810d26d6028c00980010196188435387950e92030c21981d5014e045c94182d515c20b7c043852325be02941d480ab1d763e1418c84f300b617bc09b890c821b1044992843c8217075402f85fb25a2000406580a7022e4a0c31086a70f2a0b54043801707d604a409c405f810e02d40518071019a175c02982df001a186c25b83db097612f404180130186121c242810b137e27d44888a0713f219dc02f864f0cfe3ce2085c61b001a004c06186270c4a18845c38690800302d40518071001a004c00085d700a60b7c25e84b7018612142458126800301c4000810b0982014c2ec81d70479042e0008087014e01c4009862102324b4402984bf09860fac0818577031a400431c90168003021c05a80a3014e01c4006861b0026188421980cf02ca249c08181c902324b44353805304ae1284244810d02160f6c29780010aee082c3a281fb13f2269c54f8a6902ee0892105c0b50c4a186c3108bf70ead07ee05a80a3014e189400b86210bea1d5c271800709ca1bc433d8697041619940fd420b932a27f44fa8a03141207142e485430675000630d800d07b602d405180cf0c42004c21980a70c4a005c3a3874f09c61394000845903f626fc4fa8a071416215433b41fb83aa1a442f98ebb1f1a3da47cc8f7705261f7a000c61b001a0f6c312862113f2274c54c8aa3134e0e6454f8aa70d2200043d288670b9219dc2cc88c507e222ca0e4c013014e0594079825300e2040c2648053047a0c1c18e416580e20754310816500a608f408c88eb032f0db43d34165816a028c0678621002610cc00681970d4e1aac3ca833902c9065e31080130866003426481658186049e7dc8fdd1fc61f247a141178c421aac264820c822708ac7f14087814e01c40ea80130c42021c08985d700a60acc25d86a904e24a0c10c4113810e02d405380710c42044c02985cf0fee4b0a089c6210d4e1abc03881d500260acc1344087814e01c400b81d5002617643ca8791102e014c08982710d4a0954396808709120c040a78536822701c42ec805303aa188408986ab098a13243e386708227029c03885d900a6168c05a80a305be1e4440b8795002e003430d8013019a1a6c25e84b7090a121c06183db118214dc0a78301022601443b8892f0156049c7bf8691022e1d3c19f8279032a059479f82931e890656016900e82cb075434a84590f01045e05380b5014617d426b8116824f27c44f5826b042d044e00680a30026030c038839f032e0e7c00b80a7102e053c05185d9016a0b7c399831d0225045e12181271f0a045c22c89a6824f00345328a6f14f217ac534411782d213c47c2411381560e7c180800d0026030c312861b053e34ac37d84d7038e090c1a0886b12ca05dc4bc40b5814601c4006861b0026188408982a5016a049c0b285d9022e014c1d2827d04fe0b1405f86ab019a12dc24280ab0d1e0f6c0ca8bd3146a28bc188867482cb049c05a8113014e188413186af0bae082a093c0b50226029c138811704c6075c1054117816a044c05380710bb21e543c8816500a502d6152811300e200340ea85490a9e152c43d820f0f2a045c040827d016a09540848190816b028c15285490a9e13740538127022e013c43d8071016a0ca49994127838a072449b411783a2044a05ac20f0f22044c3ca88410a9e153415280a7016a26645128a3f128228341b081370f46096423d40b5802e029c2a7820f0f22) (ReplayFast.packedGroup 6 0x4942d8851b0bb211d43fb850287ef196c08c43e7821222320aac2f102a90f961f28ccb199e1b4466843e587ce0f9469b43e78daa1b5c69f43e58da634e21f0cbad1632028463e43d18ee61dbc3184273914a154402940e18c6e3dba042c009010a01fc070827310fd0ea60009322874315740c1439b80624dd21ccc03316910e467df92bc871b1ecc3dd888310f24e521c3d381072a0e7418e43818bb617f21bec54f0ac50dae1da933a86b30bec2d341af8b9206ba1a7c54b0a610cd610981f0817b40b484685cd1f81015e05e834f00ae0cd487e43518c6e408a19ac351066a015c456435180ae133408f86330a5a440a035c19b0122054c035929c869f015c87b433580ae02f419a90f686930c543ae85730e790d168a2863322950cd6a10805721fa14843199102866707d49fb433180864a3203cc49300a5015e02b8079280d079e016833080af015c03c90a483af075c0f38ca50dae32b20f3c6d50da6329a0ebcc8b19121b44642409fa45a18cc91b4057813e01e402b8fd703ae3c3c2018d0083af01e402b862d236a18bc8db809f1fae502c8d781d7231246cc14d831e813f01e402b862f0c5a0ccc8da91b7013e075e823811d236215bc27681d70846199c757409f80ae18bc03c91b705360ccc31691b5236600b4048804303364e9418f87b10f664a340f388891e1e1f644058223013e3de2199c0790022437a04fc403013e0fac23b935a866313b414d8ea70662225c0fb87e91afe22a2198cbc71a363a9a142c54f0bcd05060a0922b0ae6486a0a0c56f0ae2489209fc043028101e614280790c6e04fa188c4031a610bfe23283d883cf023417f413fa2ae079c15b8311046607f40fb850b005a21343fa8049215e0a5402b8d61012a4d5409f88a9057a3cd20f3cb5106223a9c44b88a11052214c13281e71b5104fe0a8813e86230c4402b862f23e50c4631b8078860f2dfc9f54079850a01e2173c093058b00ec1a24285858a0044142821100ae345c149802d0c5e2c1446782e7023e14b418391dd23c2476c47091e2860f228402b862f060e225416d4307a3fe0c3c8f642e7823a0b9c82886330fc50b9e1738fdd008602441a242e7812a0d140218b6e858b004414282111a2e0b9c08e901f21560b147d642e7850a047c29682c78cd242ba162c09305890a16149802d00ae18bc15280bd160a233c14282e7058e42a2173c0bd00ae18bc8ea91d10032005c08e82c3239e23848eb42c780ae18bc1528293005a02f4142861720960b1c0fb823305560aec8eb879108420c0c72c42c7817a412c68981f31fb60aac1734285817a015c31791d50c5a474c149800b002247643ae90a9054e0c5429e8cc31efa0e043bf877d0b6e0d3c0634079a87201e45b1405780ae0c1c142405780ae429a142c28500ae0cd41988311229e133404892a500860d1487a42c580860d12142c2c706220b141428057017a004431b917321ce08448ba829321362254319885322fa0ccc143433d8922340a0a0c19b02810cce184831505be45fa162c28500ae0cca142c31106a20cf41428359091e0cd419883490126015c8e08043214e066c2b7814123920dac1628d33285d0dae184831505be472a1adc63320e50d6623b8284868b00b47d84285868a0d4402b833d050a0d2485388c3066a0cc419e82850692024c02188a10f76015c1aac02d21e90d4619e8057209214b41a6c63323910d2602b91be868f0a4c7df8264868b015c8e0433580ae02f48de830700ae0cd21a1ce911a260aac0fb8232867f3474870433d80ae02f48de433596ea453a199c63722ed0cc602b8fd8863f085c691882e8633085c14e882e862f18dc8b0431180ae46aa187c56f21c10b7e30b861505bd0c1e31b82c685ff08ac5de42e7808602446b042e1a53a1fb42ee42df8a4e1e4467983ce858f015c8e142c58ade1f0215ec01104210a161f58615002210dc0d38432850318dc8e142798af2014a13bc4e505fe0672135c001076a09a63618c1484c71bdc37e85532739052e1ba814a849f0e741cf90cf19c9090e7f985f0818b1314062423d84de09cc612422f806a100c10f8ae907d5087e1178e0e842f082401181dc841f352417f40b985c602e2032c03b00c905c625c8170841b0b9c1c8420b8cba19e2101c4ed058d07ee31587f883af13b41f241c9812a2e120e3c5e1057906961b48284832f177c1274193898211aa0bdc4fd130905ce3658a7c82cb154c2cd40fb806203ea09dc031078d04e632c8648825f00dc597412785ea1f92092c55111ed043613d8568800b001409d40fd847209dc9a540b58e2e30a45df85db0b0d029e008825101e5029631a8172814717445ac408786f20dcc0a7400183aa186c006862500e202d400085f90a9215342a7854b0df6021c05180fd218a252c34f825505f623540c6849b03520cbc42c4061809e0174030884503a2243a051c0b50c4a00042a6861b0a921bd43b886fb0bf2152c2a780a3053e284c49f8071001a0bec0d489c1034a018478c40a3816a1894000854d0c3615242a786fb0a96028c17d82e08147000405180a5095e096408680010a2a075428b82d9001a153c2fc80710352153405a854b0a761b3c053831f024a06344e789e313c20bc42588192824b075416c831700c2247410189a2821b000428a81d50a2e0b64051854d0a96))))) (q (q (q (ReplayFast.packedGroup 6 0x18a408686ab0d4e2b8467f815f03e5021600f8211014202b4111839d00e6026424783eb0a960fb41dd865b0d9a14b438981610d5e02140afc1f721f606743ce4073803e084405080ad0b9e162c2d685a90c06123c1f5854b08560264009865b076e01cc315868b0d261aec11a824f03f501ce05080ad04220264039813d806220e2039cd55003e028405682110132123c2e7858b0c06196c96191e926c608e42d7842b00e643ec153815f1bd2111430290ac80e7355400f80a1015a084404c848f0b9e162c301865b258633fc8f482a726c608e41dd83eb0a96105c2d685af07da0af40f9837700fa084c0a783530516065409e815f00e506562228f8082bf08ac7c0413da05a3f040ec908c822b34f481d40f981f218dc85e40f992f6465206ec01f091e196c35586a707ee1c52056c0dd015903c63cd82550d5d037624783eb0a1e065409c40ad815a123c32d8d551b3210bc044809908720fac1f680dd1ea63eb40158043255103766aa801f0cb6123c05680f9057a1ea42918de51b32026421784390a1e146c09283eb07da065402985b701ba16e429080f100560f140ec887910a6307c18a935d1fcd03c66cc8099054e1c0c7c4815f0cb610bc21c8d99013203c410a875d1e95037615380dd0e063e347a28f8f027a3e4a06ec02b03b23f5a056c0f9091e148c32d801f057a084404c83eb0a1e0fb40ca8139085e1ea421c901f015a0f1443c8853208e416418a8287052e4152056c02b1e9d028605080ad01f2045402080dc822b123c08a83eb032b17ec00f848f0cb6131435586a702eb148438a4115822a123c291865b2042007c83a82bd1aaa10bc3d4851b0a1e37941538763024a41c4029906f0eba16e42db815f985a2f5c0b58d10827315fc13c41158afe15e45b240ad803e123c32d80ad085e173c0ba85a902be123c32d80ad085e007c2e781750b52180c08a852d2382123c32d842f0b9e0fac00f8baf043a1c543cd86ab072e4bd208ac0a1209d02b6056848f022902b6050848f0cbe115c056851706b902860508139032a114c8e04195814204e400f848f0cb610bc2e781750b52057e02091c08273007c247865b07d6152c290851b024a10bc2bc815f00a5049622b844d00a503e6247865b07d6146c26b8125085d028605080f901bb25dc5d7848f07d6084406e80fb07bd03e600f848f0cb604e4219842f013215fc2bc83eb0a96148407c815f898a2af207bc0f7258504e624783eb0a36143c11f81331aaa379400f82bd097e069c09284750f5216dc3b191cb238a3f6415391c7027a429a050c48f014204561f591c101f7057c2ec838e81ef1c543cd86ab072e4e0a050d1e92382123c32d842f003e10cc2e781750b5a16a42d78603026621c46aa81bb01322ebc4de88ab043a0454317870d1e2e3f7c11c80a1033643747ab90db044a03dc3ae8b14814304e407d8b0918622de461b8c3501421b447d14139980230146038b030da203dc7d140fb8cca199c61d8b0f188e035495a8c0e815b2b5c83e401f891e08c41f582110112007c135813901f6082c1f6819509d643ec7c090ad088a08ac0c280ac832b0004572819507da0f1c43a92af0405082e07d8139091e0fac00083b7003e09ac32d86c30c521b3c1f691e916aa450207dc231057a123c0b980fb095504e624783eb0002007c135865b046208e4572854b042202246aa8139080a4b0c07c93630afa10bc21c85b9238a43d47bd90a71fb2009c1159289030a1f4c5b68b9d01ae1eca09cc48f07d600041db801f04d6196c361862907c608c4572854b042202246aa841725ee180c26284ab085e064435586a70aba0e0c3a28eb523822cf41058139214e08e49ab803b1e8e044c0c287c50c09082e7fd8b351e5d080e268841b1f0103e602984750b9e10ba00fc48f07d6152c32d80f9003e1f3c1e6862d258610bc3c9830a815b00ac05683c483af18cc8e141cf8c66491a09ccf2d0c663cc200fc0f90c2e123c1f5854b042202241f682310c62082c2ae85850b0615f4029840504ee007a07cc48f07d6152c108808907da08c40008baf0cb63554216822903ae10bc21c84bf039e115c229835d00a6105c09c88eb0bb21aec33e86810eaa0db418e839d01f2400c0fb827704b60654101425ba38243ec8d882931695080e268889711424a543dd83c32092010c7ec41cf891e0fac32d842d03ae10bc25f81cf25861e4c0af41d7891e0fac2a5865b0b061d2a0e7c231047210b4247865b07d612fc961874d1aaa4d8c11884750b6e16e40e78439054a00041148509076e4c8c9b782030d561ee4210825b08460f940eb8113033a0f842ad80d91615108e013819d1196471a12dd1eb03ae08945b8829b04b5080e1188001045210e410184219ef623447c04203857a123c32d83eb097e4b0c3ca8d5526c6000411483b72646152c11884750bee14cc2db85b9054a10b43a68353082610e4284936f004e067420d88cb238e43d48a782030456075a20dd1c123d243eca0690ac8407493492992550406482a209c249171a0142208c02b099d0c5e18b9208880307f419143fd8c6e3cb21e5c03b26a5044e7a181131f710d761f5852911e5007e6aa801e81f70fac1e583fc803f007c07d83c710f221d4957835d09a242b426887411e2d007e8e08f7b1fb23c4400f8b3487fb0fac2a484bf039e) (ReplayFast.packedGroup 6 0x188453680b7086610dc06980d5142103ee038854f00a50356009837d0a9e03ec22784c3047224644f980d50225034e3108013016e10dc2198001054e29b405681d515c22be44f980d30d4e13041be40d3802e004c00082a7001a2bbc4d085d306f60ce42a78919047e04940698112816f07d400b801300020a9c00682bd134229b405680710a9e02dc2ec805302c2284406c80710a9e014c006861b03aa18843558593098213144e587230e0e0f6c1f58a650cda3b4a0b0c5d9002e004c00689a114da0004941869d0e2a0dec53a870d06721cb453b82c1123102de056854f00020a9c5388a6d002e004c00682bd1342172453d881d06d24a0c05b8a4702ca240c412816b02c1059600082a714e20eb4312801703aa1e3496787350e020ae43828a79170229dc0b284e282d704cc0ea8ae106d200041538071035e05ac99989788583272c06987070c9a11b215ec0ad04f3051c6f240ad8c4202b40ba82790d5d0aa600080710baa163213cc01703aa1884043881a82eb000400b936319fe053a05bc1d50c422b8494183210d4d02b60568001054e005c0068013016e3ebc0ba81f514e105d600b801300020a9c6f2800d134229b40ba8a1101b23fa47d685731fb905d600b801300020a9c6f2800d13420a84523813701b70004826901f0ae6416205bc2791bca02b41d6800101b60a2c05b82a100de0adc528899d02ee42ac7d690b708f21cec0ff8a610a3605d2150c1d5066502de1458de5075a0004310806f056e0a8418a8fad08b602da150c28b075a01bc15b8de5000207548f28fe9216e02dc0bb82d91356148423c81fe85170eb4000901f062a416206dcde5015a036c7d481f5156226cc06989290516036450e428b8c420a2c66b833885174a0c0ea8ae1075a00041538275064209548628a5e83eb00040388b4e81b702b40008071169e379400081d50c4225644d9813714ae07d467f80da84f302b431080f126c62df40dc40f18002068c15380f114e207e6000810d0bfe42da086cb2700021832078c00103460eb4078831523ca47bc82c8fe90ade066c4d940f180de00040d183ad03aa42b485b901f21563eb42b682b7156226cc52b80d903ea07e206dd3f70d5d02b600080130c4222dc3108013086e10cc00082a700e200340ea857f01e2014c08680db09860fac04082a1065e227c3b180ad139503c63108013086e10cc00086250c3603c427b854d0df61bd41a5933f053e19f44d240f1854a188400984370afe00040ea84d70a2221ec9f18393073e03c2103c625002e004c310820684ef125c0ff426b800201c42e8858c84b701c4006861b263a0f7c2a588f2849f18f40ff407383aa01ca118c02d21f508a614a8348844b195c207421d8cb610bc2428078842b18bc27e80cd07ad084e18a8286841715e41f4843081ef13e407b8052840713d4205411b8cb610cc21a8485027102c60008b4480db09f426180b100da046a0ffd1ad26f642a20fdc0351169076625f840c838318bc36287690b6e16b40bd415f806a100c0e08e7902be0f641ee86171971075e01b84f905fd019e7ba8b9900cd06ee1ff81bb07ad07061ff8e07037712dc70741958a4e0caa0afc00b00ae4c7209ec10d09f212ac24083da821b11445a940fb8cae115c2268563061903de2e785d7085d037622e8409006a209a039c6c5182901ae28b80528083070405a401f8cb6123c00f806b07d614b429480dd098a01049bf898d25850106247806b0a2e14a41f5852d01ba1314029865b08ae1fcc02080730143075c8e44073805e123c03585170a520fac29680dd098a014c32d8457085e1fcc2d6855d0d7608c4108801307da01cc1db84cf014203dc2758c57220103de262862b0df21a4c12782348143123c03585170a520fac29680dd098a014c32d8457085e16b43f986bb04621d9415283d503f608d2035c23100d601cc266801f091e196c6aa88b701120fac1f680a101ee10bc21c80fb021a010c7f48fad05824f4a086c48f003e01cc035865b099a22dc1f583ed0142355404480f7085e10e407d92a881ef157407b935701f700c40158f5e81ef010c7d681791fad0286247801f0cb601cc266806b116e0fac1f68013076e407c7a790590ae24f4c0158411112e415494a83c50872111421790530b9e3544438406b80e6133400f848f0cb6355407b87cf035602842ae88b705520224214840309aa4abc035901f1e9e3b6c7d4803b14b501ae0358043007a3b32035d357004e3d4c7a1806b1d7503de03984cd003e123c32d904901ee4e843fd8c9b01324b0c59b8d9881ef429c6aa8fd90122010c039801f239615c47bd9357005243d2056c1ff0646100410491788143123c1f5865b085e114c07d4073891e01cc6cc83eb07da196c2178439013202840568d551fbe3e04856802b01ee076482740f7891e01cc1f5854b0cb610bc25f801f0a5a14a409280f6810b4d8c0a74073814202b41088099027a007c2ae8d55021a028405685cf003e162c03986030776123c1f5854b082e021415e8d550a5a057c165821303e206fc209415fa1f6479c0ce91eb23da2e7c8aa4085803e028405685cf0b16180c1dd848f07d6152c20b80730b5a16bc04282a7054a0d4a086d1ef209e3f7c8568c212361021603980a1015a084400f848f07d60fb400983bb0cb635541db8223010a)) (q (ReplayFast.packedGroup 6 0x240c03081030566039c02985cf1b32059203cc01700260004153800d13420da42e5805d01960eb40ea92cf120620940d2813305b21b94523406b853e1bea030c071002603cc2d1833680bf04cc1d68001054e01c40ea853b0a2e146428985490a9a152c2c5825b14ee2994538870500be01ac03090c924b215c4924406ba1aa49ac2b8926480c30b8c1fa83f30561017e05c917d07ea462a02ec07900020a9c0068013002e02747d7805f1bca26840558a47026e02b403880cd14ca175c02e862503aa1214029854d00d6284494186a50bc6018438b82bf1db101ae00082a7013a01c405685d700ba1214029854914de153430d80cd001a2ba4009821100f2005c7d7805f1bca26840558a47026e29941d681d500d614d482b82070572028c81b83bd14d101ae53b86250e021c5c34d8a7504be01aa055c07900020a9c0068013002e02747d780ad00e20334532854500be37944d085d700ba075467f82a105b21c4453d8a110e0229dc1b385cb05e21214967805311fe15249888a6f0e360bac36785ed213e28a204ec05d0002189c312861b002618841088b8703fd01ae258864b0c1d017e02e80ad00e2175c02f848300d5017e03c80ad0bae003403880d10352033402e81d500be12f425d80f1065e14942bb80b680bf02b42eb8079002e02ac0a781bf072e01c402f81750002188402985130a921534354858b0139034605685d700f2005c055814f037e0e5c1ca8ca0815702b403880cd00ba01e400680ab0c1212f425d848301e2020429280d105ea4c6c1cb884081a3003404081d5065e4e7405bc18d10b102ae05685d700e2033402f807902ea1894006861b0c42014c28985190a92153435480ab074a0bcc17a86fb27b601fc2a040ab815a175c03880010b16014c2a6854903aa0b541cb809d80ba1884009843500f201c435f86a30cfa06441c5405f80ba01e40568071002e07549418485010e124c0df80530156053a02ec079015a017c04e85fb1b8202dc02e806e816f4a0c00b81d5010e053c0c582d50e2205c202ec0ad00be027424384b9097a01e41d68001054e0a8402e82b7049e291a04ec05f015a1a7c941807900e2003430d80b700de3ad406685d715d2034c02980d1054215342f181d1108a0cbc0c6805d057e0ff45a68d2d1dcd017e056807100be01bc04e80d38bae01ac24f40b7815a01c42eb8b65093d027602f80ad04d60eb403880b7056e03342eb849f00a6143c15a809c81a301c40ca849e816f02b41358001054e0a2c06d8a70813b07e452b405f815a01e403885fb0c1202740ba877b025a017a02ec00d01020004153801700260a2c76d8faf14ca017448c405f80f202b425e800d0972020425d81d1065e017a04ec0ad097618843544079815a188403c85df26c6370407d84bb0d5101e6056809d090a01e204ec001054e02b4068809d016e3eb4089836e81a3027405680b7075a0004006861b00de034c07d84bd097212dc1ed876301a242ac8438293183600c4595828b0a46093a068c0ad04d63eb40fc89b3143a034449440d3815a00044028276813b02b4000809d01a620140ff40d3892e121c07d409d83aa02b434f80010d4a2b8413582a700e2005c006861b002618844d08a7114f629d42e2836901aa043421c8597095a034c0898919048617c439a88c514f2223c3c18449013a263a086c001054e043405641178c2201ba06ac001054e02b400b8013001a268406a810d94d212dc08640d580020a9c056811301aa2462089c4bd021b175c07d40d580020a9c0ea8ae1015a1a7c53a80d304d629c42cb85c5016e01c42a7877b019a299435083f107f24342069c00100e2197c330878314f102de1d680ad00020a9c038806f01aa044c13580b7021a29c418a91e51fd247bc022811701f6177c1a08989267a0a4c069411780020a9c538800d0c3612e425b8a8907b62a7c3b183bf077a1bba089c0ad01aa03c403cc0710a9e01e2078c00100e2004c31085fb0b1638aa06ac0ad000201c42a785d700a60354242858c81ab02b40388625002e153c2eb8053096e000415380130c4238ac2718279068202dc27d80d310fa4cf417e92c70e1e25e44b684f10d09034e514899902ee28e205bc3ad00020a9c116910521f215cc53840ad875a000403880b701a603c4056822d01aa0aa44d5816913024cf41498a32815b03c408980d3015a000408b81a303f22ac208bd087075a1bb41498a330a3e0eba078c0b7000203c40ff80d3075a045c7d684792155045e000831523ca11e47f440f18226034c28d85db0a5203c2089c0d3016e02b40a883ad000201c40898117045a0c5403791e51fd2306c23c937b07d6153c1f6805326d610143b180a90c0e00c41e54117822601c405681250a9e09e402980d3016e02b40008fad215611e40ff83eb0a46101408b928302c5049608980d3016e02b4000807100de42b40fc8fad2156421c0228c1b08f207fc2a7805326ae4dac0188762822701c400080d30b1a2ac40fc80710002034c2c680d5156202dc1d68625002e138c85b8001002e0034009873b0e722aec55b8cff10fa0e9c1418a3281ab2ac405b80ad02ee09e44d540d38c42004c21b8433015a0df43108013086e10cc056800100e217ec30484c1097e162c0b7928315de1a9c38a837b0e5a04a429292de816f02b400082a70026) (q (ReplayFast.packedGroup 6 0x15c1fd413189da04c2013c02700423ada0b2c01f21ed047e31e811e829b20fc0ef4149806200a47bd411f8c6e007c8e84071a15601c48438165058e506c80f8149216e047c2b68d1718363eb4021861c823f14848564071a10e05941638071283642940a690ab0292407c266816b011e306c7a98037023e034a0b5c6c7215e05ac772809d080618bc1f58477084a15745d9830682d70c7c14a80792165036e1d9807901b50596163852d029101c68538dcb00e1054632c8791201101c685490ab00e2506c163816b210d01c6a0d814d058e059484384cd034642ac0389005054e42e40ff8a7301ce0334869407180e205420b2d087058e506c8558165215205ae018852d203e055460d8fad00864dd421f90b082cb506c0a69087215230cc0a841638076024c9ab412388d2048a0b0c43f11d105563568cd51a25054685287af2165053685682c71b96148485441499b9642a20a3c057075104b614a812991da2c32092c2950576024c6b041238ef60d7208bc03b15cd044e15d80431ac104361dc807281f700b45e040f385be0ea2078c6030b19039e14a84e9256500060008b4881cb000427340e380020ba206dc001058503560008c1481a700042c840d180022182066c0011aa102e60008cee816f000447140b3800233b200dc001003502b60008628815710fc1cd406989fa01a41eb85cf1645028e00083b30c5a347a04ec03508060ec41f5407980023aaa03bc00119e101d6000826880e3000431586c1076a347a037c0350806087c293832680c320bc477405f8a42146c287862f09fa07040dd805280bb008c0fe82b707a5016e029877b114d01660008398802f0c4c0404013896e2eaa006c29311bd001e31a85648003000431b806e8003001c1d68001215e0c548fb400780ba000415380710026016c02c879700ea1cdc029800714ea1a6c0798519122d001e00082a700b6017c03880590f2e017403a873700a61524537853b148e28441af870101960eb400b800d00261884358825f0d5612541358a7100de0adc0f189cb00ee2464072827d134217140d980611042001c17d931114ee0bac514407780ba01d402d807100b21e5c39b80530f32004c07a851910ad01d600082a700b21a94536869d14ea129c3d2805b0f2e017c523870100ba032c0388017001a004c3868a7705ca01d44d080ed038a17241b0825714ca067c2a188d311ba224467b88b308fe06c420c855f0b1a29c203ac001054e016c02c86a50f2e01c40098621122e071c296858b116e045c538405980020a9c02f8a4700b61c0402e8625002e0034009862114f61c5c3cf805906c6001c508824b04a60144194807501c60e0407489191f5e29b4353878f0e42272c4a382e3120a099c638407580020a9c53d80591422017c312805b0e2e153452383630e02017406583ad00e2005c00680131342040c2e580e7259e29b4481882500de0adc4f2405f80b61c0402e80cb075a00041538017001a07540098075070a017c53b8cff029a29ec4d080590b962844967825311fe240c9888825034a04cc16982f705e63ebc51482970bc901d600082a700ea33fc53d407580b61c0402e80cb075a00041538017001a0754009879f00b22844129805f14ee05344d081c50b960da496788ff12064c149888825034a04cc16982dd05ee0bcc4318faf14520a442f2405f8e22016a02cc78700b61c0402e8001054e01c4310824106ce1cdc3578495093a09ac0298a710b864b3c47f93110a9a0004153805d092a09ac5388071093a014c24d805b0e02005c006861b002629dc066854f064e14445328faf182e406c1f9805880b70004153805b00be0534523405f80020a9c02d847d14f6188402f86af00ba12541358a710b862844072891904ba072c0388e390e6e014c29d83670d521e7c1d681d500de0ae415681e3259e272c47f89050e4209fc9888c7114ee1c6c148821905f628a202fc05b06f2017c09985db0379017e00082a700b601740748a6d01c6246425480cb002e0034009805f117224844588faf000e272c53b82670a71017e00082a700b6017407480e300e2004c523807505f201dc0298001054e016c23e8a7b06c6005c0068013028e017c7d7407780020a9c02d847d14f601740748a6d01c6246425481cb0b8e1884353879f0196004c26284c114ca10cc53482a914e20cec2a28147129101d62ed805b80020a9c02d8a7b00ea176438a407580020a9c02d8a7b002e004c00689a100ba0eb40388a1101e603ac2d18495093a1a6c03a826b25ca1e6c53a853b14e2291c1ca839704be1714372806180020a9c5238a1106ca017406583ad002e003400981b31042208c4008843048a0ab40f189cb00ee4c040f28fae80b7005c0098001054e00344d0805d0196075431087870b960da403c8061148e0b6409981a51046209442189030f1a016c50880f30b461aa424a826b14e21cd453c846313e60964122807100ba12740298001054e12541358a710936144c308405b802e004c00082a7001a268402e80cb03aa01e40308a4705b204cc0d28821100220941b4879f038a0dcc12582d5108205241ce800705e6272c7d78a771452151c0aa820d0246016c4f98979123202cc11a4061802e004c00082a7001a26841b485cb0f0e017406583ad00e2188415d8705034a29dc412854d000e) (ReplayFast.packedGroup 6 0xed402d8fcb07520b7c18485cd0a5a40d202dc245017a08f40d2856f0156145400183b502f20ea4293805b05be180c18480e70a5a0ed41d482112081091611e80bd015606947e6856f00060ed41d482df061209142969036848b0e8c2e6423d817a15bc055851500060ed4296812d00620ea4293805b05be180c184823d208e17347eb423fa0c60334832423d876a0ea429681790f5e4154108cc9508ee3492096c0ab0a5a02f42b78003076a0ea416f830920923f641aa85cc817b02ac28a8003076a04b488d852d0752149c16f805b06120f44102855d005e02f2096c0ab0a2a000c1da83a90a4e0b7c02d83d1040a15742968309000604b4018813f9fbe1734827412d8612000c8358ff7005a1732055c0ab022604fc096819da1424252096c0a10a2e07840ce8167000604b20cec095033a10fc27583c0825b1cbc881910121fa0a5c096419d876a1b0c06a90fe827f044c050856f012a0ed40d2813f1a620fb41518211033a1c2a108c6c301aa08448ce419da2ba455c12e915a827f044c05080310ade025469883ed0546067409f8b3b039f48bc319923a827f044c05080950ade34c41f682a3027e067632c83b50d9e1b0c06a80ad047a385a09fc031000606741498bce825b1c64284819d054a3362089c00323da000c16d40ab815604fc089812d112a2d1c0f08031274a09220a9c03121e504b60bc856f204a069482a84e90f5e0a5481e8c932085044e09f80ab0006044c5f7922682270254001883b04ce054c01881a5052a044c0969198822718cc089900c82a7160493a412d825a404209fc0ab0006073c2b7889510a6054c122823f04d204fa0a9c153224509a674b91c8827f3ff409f9256815702541da86c301aa028413480ab0ade2d1c44a8d3107da078401882a3274a418a055c095000602ac82f4269812a09a42b781791a620fb4135863320620a8c842426ba05e0a8c8414269812a000c0558267a0f618cc84040ab8006099c3199273227a02ac80842678006403493691390157010c055425f8006073e0e7924884bb13a414a8c9280e70254039420f807e181a001c521000505560478f6c805700ac12c405f8526017a001c0031f422d8a001c25d0006126c7488155041e094467f87e684bb2dd400142498492419a12dc183110a2224406884f1011096622092970305095e04890aa8007000c00f82570a42488c00f90c684af000c00f82570a42402c00f8003200d095e12b8003003e148c82642578006007c87c801f00e2000c016852119ce007c15d91e2833f0a4c109415f8d9202b209ac29301220c5446f41219ec63e540149118800714840014027805a009a02fc29721d9000e001820f00be00bc0908ead00bd048602f825700061b2c20c80710cb202c42918de500ae067c28d86030af604d419285b50eae1d441b88387063a0e7416b825904b604840af425b805e096a090c19b02410966017825882430aec5b98121167d096e016902884b300b4891425781422d5c02f40038a42000a0ebc02f00423c020afc02f005a3ef2001c523000500765ab80179e22008c87a400384ae000c201805f003a10641f5850f002e12f43e581d702bd000e00189670006017c0188fff0c663fe212bc00300be00840168ec8849318cc830424586b641b2121c63b175109068d486332345000e02f8003005a40c4319902e8007017c001802d03c1000e121834500be440c0018240848700b402f41d78806143c1f581d70ef5090620c82bb00e2066c039c31500e508fe9068633241107868898633221d054e319911c80e715cca17405f8a42017c437807280bf01cc31b83b503c21b1406a807300be024c022863b24f2054c92841e183c201cc2918c6083c3148403981e1047e21dc41888ed0c6e21448a1850b24f508fe31d8072846b060406b8b30844b01441248334841308243ff420f81624dac02b8961026901ce290807316be3f84039c20f008601cc319852320ad083e107886900e5083e11a820f00e61a0c112805f069908f631991fa846b083c039823501261b140a98633021a47ea11ac8690d06089631991ff11ae440a10fc63321dd084631980752349083e290915d0c6601ca106c477166104f627a813c81ef13d407b4063807a018a034c62f00d1082e14d87d6840f0e7c11e4065805601920e5c4530449065e228820a82c309c41ac4125897a065a07fc5f901fd001604a860b253e2214406884f000901ce03985232366017c290812480e7148c1dc9157040e01cc7f091c3039605848f842078a4246cc092c12503973f840219050824b3f8487e905123ea04948f94153883e0e32031c15300c5069631e81a48383072c8d541a58c6e07048e88521034907060e091e683fb015c61f41c18c6e00b4962811f23ba01c40e0889c83f30a4c2758bdc83eb025403841e99f1602e479141e58c6e3e0c05c8f1883c715bc03841df852a41520eac08f1e9d0746475836a811b02347bf41cb8f76222422093430305053614a814c838f00fca1441c58752475a0e0c1eb03d208ca0dec63d239906ee31e91ac83674984923809d1e6d06c602b80b0835f0a4c02e419f8a1e067a0d2c63b23e9067e28d805a832b18dc791418d8dde13941ef8439107905de94788ee82eb1b0c1074171808a50a20b7cdd90f6904be31e91ce817700dc05d812e82d7)))) (q (q (ReplayFast.packedGroup 6 0x1dc87b91cd23aa42a42b7833e80ef015c03980190752344c0fb8e91055608cc0b6400f801e01cc8e78b1d02a201b40468072801f01b4039800f00ee02341238644811b344c74882510caa1b1c12693bb103e1e4452187e70eea12743a88c290b1101de0078073235a0544123400f80da01cc03b808d04a23a4468982ab03ee003c87b91d5052a0f4c018802901f646f2007c6c302ea18ac3b680ef0256207c37b86b9001d023603b806d00e601c40a190f72776412c04681792379023674882ab016601e43488f7d18de475203bc06d00e633a40538655011a01c40c386c7049a01dc1288e911a264eec40f8791055607dc35d8a430fce35743ba8389040a1d4c0a4855716ee34341e980cf03bd023603980a70caa33a403682511d22344c6fa82ab03ee01c40ed86c7049a4eec40f879101461aec52187e704421dd41c482050ea60234090855d0aae049c05782d111ea0f4a077c6c302ea18ac3b6812b04c5029e03982510cb23f540c3407382a646c40778153029601c474882ab23de476c18a828900e621440cc8887041a029a0a9cd17029603bc74882ab02a647348d691d90ada42a404a937b00e60a240cc8851014e221c46441538296393c0388e91055608ec74880ef0ace0a320a5c13f01dd05060258d62827f094474884950cb606b471c814a827b46c403791da811b02540464115822a4432096c639245103be68b80ef239e03bc8ec806d239a15b487b91ad052601c40ff819f0f7e2144275880f237a05fc07dc0b31ef903be036818700e203bc87d91db23de46c404a819f10a203ec9dd904e81df01b40c38071025a3a4468993bb055607dc077804b027a15c411d91890c3904f667191e4825b44148798e91055608ea077c233208d026e084803302b901fe084803300fd01b639f809b092a09446d580ef00da07c2091c4ed1ab5046e01a82cc822b01bc8974113807e063207cc0211dd903de87a805521f503ce0478f5e81cf114c31686570b1e15ac07b80090bf604f206fc45309fa0b3c0cb80de81c3080c08d40df842a33e2000c0370001033620c81f5083201c468b80cd004602ac296806f0ade058c9ab803d1f51033668b80ab00de10640388895102215bc296802b00060ed47668edb1a060c240798606815703347ce80aa819b18ec055c0ab019a4572055c0ab1a2e2da2066cb6301be01bc066863301c103960f1816281c3345c7f040df8c6610640158f1881af15b40b140ab815601bc066c0930076008c3dd8419112a01c205ec08f1d7502ae20c802b08cd01be00190fb000601bc0d2915480df000c87d8003083200ac78b8071012a0b1468b8fde80b70a746ff40458c8219aa015c071005643e4022805b005602ac001806f0c5e079c8f040ab805630f202dc05b005646ba03ec4eb00f70c541f7405b805601148df8179209a14b461e40458056000c8ed402b808a0c440154045800620ac015840307d6340423b80031fbe479c8aa863323da14b48278231038500ae022807d1a0201ec1f6805b062e0154072856f009e0ed401580e103d1027e04b85ab0b5e501203ec04500b601ec03e800301be0394461889b110601ec2b7804f076a060c0f28f6c80b7011403d800300b620540d2805a80fb0a048a7405b80064552022c00300b608f403e8141013e02ac05e8095076a00c406b80e7225a34c444a83ed0f760a8c06680450ff903368b680cd22d5039e0188b47012a05c438540d7812a3fd48b8804502dd02ae0019167000605f204fc05b000601f40a0823d012a02ac04f852d01ae3eec813804302a64d5a06bc52d012a0ed401880d7225a34c49ab83ed0546039c7f880cd1fdd039e1da8043047d035e1da8ff520d24e944508b4116b648e4066923c813f016c11e807d0156000c0a0809501ae34c444a83ed080e07845a382a300624e9404f912d04b2194c0e7862b0492059c16582250ef2048c7c886331f15035e91f8633246502ae00191b080fb08f402d807d01f205e406b8113062a34c444a83ed10a60a2429680ab012a15bc2968179076a00c407382a30f7607ac81f80cd2081044e2b78095022643c47e380451b3e4cb4450411382f200c404a88950f76044c02286372031044e296904481af016c11e807d01f2044c0ce887700620c542b78095112a204428080d70301044e02d807d0486090207cc0f9000643ea07cc0f9048a14b418a8031012a000c0898fcf10323eaa089c0310006375c08a40f9800603e203ec05b047a044c096856f0006037c04a9105062a34c444a881110a606041448199055607cc03e814f042104b60bc812d0a5a416444a8853033d04b601881790ade000c06f809516660c54698889526ae204442981810512066415581f300fa035c0a78fa881af025406b88328247074c09186928227000c0898fc1202632bc0188315025a14b409f412d80063062089c0030346044c5fd913f062a09742968de5025a40b212ec0031075044e12e81130a5a00c41228315000604fa12ec573048b000c8f7423d8006016c62d81a3047a02847ec852d112a412440887631a0508f6001924b1fee481c18a825f0a5a3794835812d83360a9c61340bda812443a055c351205d016e02d80bd0ade02ac00183b50a5a04b41d482df06120844813833d1f7508460bc902480b70914018823d034a02f42b780ab0006) (q (ReplayFast.packedGroup 6 0xa9c1db83b903460ed42b7824f14e502be17b82f500fd029e00a837306ea03aa036c06d0001028e18a91e4814301548a7409f98b2454a003c0070069019e3c5805f013d00fe0d2811f007e43e2030c00f21c500fe31e81a508321f54001802b1dda00fc32c8061016e019a030c41900c200ac06480a2813f4584872916715d645a204cc19f22bd011e8c186352329010e02380432071025e07e80c280df000c037918e81270dcc5d8408ba64a13f422f808b2639019e31b806723ce47cc5c790508123025c622404d809a3b7a046c0030215022e2a5841481130754826407d856e35b203dc65b0772057a024c04d0092416a03bc0030379016602c802a80e7000c03240678c7618dc29691f480cb18f43ea40638c6e007c8ee4061800604f202dc15522a50116019809e80770184000403980e60002007c00f000100d6a1e800121c50096317809c802f000c87b4001800233a4016800115fa005c0008293161a310c6e540179c9e0002004c6c5076e18bc32d80ac8003002487b8001001243ca000c0091f72002400f807100020a9c00b83150006068c5fd80250a5a4052012c0711bca309c0cd9024802f002400091048013005c8d680171fb6000400b8009239a01140ff8071005a15cc0498b07026a214440788870469006e10b87d104110026012801b002e000400480350072016408e81ff215202441498063050d00e600b8001052607fc85482870122019201ac62f09fa4ae2004c01b002e002402c803500b50026012801b002e000401c8009239e46f473884eb0132196c38e40398c5e00dc22a83df23b2473c27282930f7e42a2012c0172152000400b801b23b24dec04880390076009402c811d05da084c031c851237a00c403187b680cb214414e8f128077026422a80e1004900e600b8001003600e401d805900b746f402a91ce8077000400b937b004900e69bd8025006b016432d805a804b0244789811723a9006e00b8039239e4744022801b1e2600948de8f7d00520a4c58288bb0076474c08691d50416212c0cf90a8804b005c7be8029000200d401282cf03fe475429e814d23a6088c22980dd08e2072c40381390b660872012c0351efa022c01483b7020a07ec348811d05260cc4825401b9efa022c8e8801b004a0c648e9829501be4752022c0170002476201cc0170002476401c8f7d237a01f4854401b9efa474400d91bc8073005c01c8f131efa022c14e882f196e474201cc001002e476401a8f7d0072114c40390a909ca01ea01ccf7d00521a440ff82931649006e045802900c9005e00d8fd70006007c09e801b002e007c0158f0f235e008c06b40178002006c00f922500563ca4001922b002e430200dc039003e006a01dc445045601145474039803e00ac06680af04ae0b12012c023011608ac5a14001800246b40008fd7003e46bc00180a71e1e46c48798071002f008c77440018002005c87b800301ee000c02b822f004a04547dc8eed21f20084049803b0f7622840fe9101061e421a00bc001002e00b402b80390162473a01cc057003200e40e2405b80ae00440d58455017610d201cc1fd23aa0a5458288cf052a13b403b401780160044001837f007247047ec805b005646fc00b80e51e21016e008800300160dfc02b80d1014100e6012865900ae00649d880ab1879009602b800b002219743e78299091a05ac139831a801300c40118f2a8003000487b8fb9000643ec00490f502ca43e401580931dda2d5c01d87bb114236c48808c33181243fa004c00121ee000c87d8fb9014e059487c80931dda00ec07c87bb00f222847539100800300040048fdb239a0a4c01691d1004a4fd42928066804b00e4149802d0202475c06d80668013000c09e802b001250b40678fd905ce46fa004c02b076a02bc004801b819a3f72004c02d00b60224049808b003600dc7bf4001803e00048de8293005a47440128f1300b23df401c826d02e6023400484e50a924a9c3f6882d10ea07741e4813b03ee10e41f68ad10956020c41b932f03dd00e68de8293005a473c2758bce804b0a4c0128bdd03f210e4272856b239d000600f8fdb23a200047be808b05260c6478990a9030a00e48e7811b02e6039c15284f90d2208e40c88b9680733df40c28293005a197431991d700722c348ea87ef0261033e0018f11285a3c5a057c0cd1e29029e00f802a80cb00ec594806481472274038408d800642a203bcd7d23a1019e094904a80c7010c825406180ee01cc126800f00ce004408e808d00c2028c20c8071012a09446898857208e3de40fb80f5009600b41c487b100c63c3a051c07700da46ba030c08d001e019c08e805700ee01cc68980e3208e42940fb91b500962d74030406780ee003c03983b90a4a3a446899047055607dc0518f79017202cc78791ab07ea019a051c00f00e6149403b9047009601b48d7808d0d9200a404781c100da46bc04780291a2607dc36480a302ee46d2046d0f300ef0d0c67440638f9a018a039c00f0006061c0a1406d827e01b2007cd1700e6003c00c805700ee023490883a90259023603b800f00ae00640398e911a2607f41d482ab03ee02348938a8124ca0f4c01880230c6606ca046c00f00ee015c039801907522c7203bc00f00ae006403983a900ee191400c80570752091a03bc00f00e607f468981f7027e) (ReplayFast.packedGroup 6 0x13f4001802700e2013403b801300764732013c62f0006009c01b808a809b15cc0354027809e019c21c80090006009c0288081009a016c04481bd01e606bc05e404d8006013404192a100f90136026805322a101f68a9904d00fa3c52041c0710ae60c548a98819209902060338009009e1ccc362811d0a3e1fac65c858c80a7013402940518012000c01d80390a4a43dc82591d1239a3c4c0288f7c80ff084c18a8eb080cf13f431783d70a9605ec2e7800900cd01ae0e4818911090126001804900e243cc04a802d1bc1019e02787330c5e13f4001817b01e224ca029c04b1be5014604782ae809f013c03c800300764762027c07300f2000c147918c808b007c03740438032051a020c09522a500d65b19153088201041da86c101aa13341dd80348083456c00f91532596426201ad159229e4554019c8d92131009600f8bf4802b14b48194013a32200948c0400781720ee400780190766188c00a861f076e00cc0518013008a013c06580070d5e1a9c570827504aa4fdc1ca837901260db407f80350a560a7c02087590ce616b40c980c500a6044435c809680830ee41db81a3076e0ee41da8b8114e610ec6e981fe806b004c3118007008a0ee4007804f0196187c35786a704ea4fdc00c825506f203fc1b680a3076a0edc1d593df00e20f3c0cd8b811369001e02780cb008a028c1dc800f0f321e4403f80450f3201ac08780330f2e001c04080510222019c3c8804f0196004c05183b9001e0edc0ac8053006a4d8c5c08ab3143e03644da4035819600d41dc83b30c460ed430c8015076e16ac17785ad0082010a040c3b9076a055c0ad853080ff0ee41db80710346033a003c033000e0342021c6fd115e28dc557878b08f20372020d2c71cc9001e035810f0c3e004c03386ab008a1e5c3cc804f01960edc1dc800f0146027c00c80330ce20bd4003808506d5001e18182f50772003c1d981f7019600d41da85490a3207341d5804300820e8c003929080d7187c00980670d560ecc1da806b098a152c206406b8c3e004c03386ab0772003c0198e8301023372033c0450f2e1e6402780cb0772003c00a803304aa09c41378087021e020c05f80c30ab212fc5d3404f808a004c05183b9001e005430f83b7009e3f24084929301da019c3c8806b15f62e04495406780ce004c949824b002a042407683b9001e02440578145043201fa048c61f00261a9c084929304a6005407680450772003c3118717070202dc338807e80d70edc1dc83b50c3e1e4434e82a715f62e045398acf03fe18d4236406780264a4c1298015021203b402283b9001e188c1da80bb05a602d2022c3b9076a14d4009806b2526094c1258015021203b405183b9001e0ecc311861f076e00cc06b81b702b2055c02883e700ce1a9c39781930982031c0668053115e011455f87511701019e03580132526094c12580d702ae01441f38159002a042407681b701460ee4007861f006611f4033872b014e014c0c793e516ee0242053c253049601443b883e707720ecc3118619076e180c25f85890a0a1d0c2fa81610df901ae060806b01b6029c1dc800f04320bd405840c180d6036c01980c102b248d2060c3b9076a2302053c0130766005430f83b70066043c05386ab0d762ff413d86bd18e5029e043827102b20322043c3b9001e00cc1bd8255021e3f92035c0a30772003c009861f0d5e1a9c570827504aa0ee41da853506f20db41dc800f0032188c1da861f076e021c0ac852f0b9e17dc3ac807126662e0407040138026029c9e6406787720ecc1da80c700d622bc1528066814f029c00980c102b212741da83b90a5d004e0538013002a037c084849d091603ac0da85190702014c9e485e681bf037c05340e194e626d40b4898a81bf0ed400a83b7006614ac24f8603097a12dc5d140a7876e004c1da861f01b6029c58b81d081b70ee41da85348183035c9e6408181060c040404097812e020a009c3b9001e00cc00983b5002a0edc1bc812501d2177c0c58643093d004e1da83b70026044408480df093d004e1dc800f0d3e1a941da8619002a187c1db8033040e037c07080e5002603040618b7b084e1a2c11b4013808a180405183b9001e188c30c861f076e00cc2dc8469002616dc0488bed0dfa1d4406d40e580660edc00a83b50772003c05183b301be0384129869f0c32187c08185891aae4d142aa80e5017e109c34640e58772188c30c83b70d12074c5bb88bd1ba2036e5c080da81c32b8424f8603020d037e34f861f0231033e5c080ce81bb0a4c8b240db87720ecc4578509157d033e7e483ab0372216a058c157072a00640a785a1037d019e0338a368147033c01f83b9076a0edc0d18071054e036c05880a30c2229ca06dc3b9076a04ba06bc1090bce4f1c00a81b70bae03b2035c6230c32033403540d187660ed491a8ad0818f0ee41d986230c3200542848b670a0a16c42d980c7258e1bda067c3b50375033631186190df60d2c37a40c987660ed400a8033021e09bc04181d90185010606683b90c460ed402080c8819b0ecc1da8303060a1c9456840c9874a0e541dc8623076a32fc61485310a9e15240d481cd05f61e2c513899b026e250a05dc3b90c460ed405b80af197e14c41a78284816f0c0c182807e814f0ee431183b5002a04241c480eb014e02d648b80b48163))) (q (ReplayFast.packedGroup 5 0x456a001c03d0029000600c80030072149401d91ad002e00640008003000e3df4014800d237a00248ea8295001607dc6ac83d28017002c00c400d8006008c8e680071efa006401c86c9000231ac149844104ca4ebc41784e5110e0e84006400b9a260002003c0030032000400e800b000e46f4789829300364742011c06d0033029400c401d9aa6000c825401980e6000c8a84005800a0162008c00501a5001e0028006801b0014271400b8166001600284cd00450016002863d000a008c00187d4800b008c00280170076008c00288e7002d00160118003007e00ec00281b123b1001601f80230076000c002806d00e202548e64005807e00ec01180030e6607fc01380010016004400c841900e215cc00e803104b6001423b8293001a01fc01e8f1311f63df200cc01d007e009c02b8019004600e436480ad0076000c42e80310076000c39981ff007200040058133052600341a38391007a07dc34881f31e260b2404d4027804e008a01fd14d0046000c02b803f00e2427403d8834807f008c01f80410006454402b863900f6457201fc02d00064544005803f178245744288043013100fe8a882930281008ea10800a803b00740018023007e019402b8045008e00ec31c80e322b9011e001804b22a10116022800322a20d0c000404580ae00ec31c804500e201ec8514045801200ec8ad863900ae00648ac915d00f60ea48a9822922bd00fe00191bd011a00ec8a74023803a393c00191ac803b0074007817d22cd0076007801d232a18d40229182803b18f400586370526015c02e81b28017013c0058049023a008c31e8049023a007400591ce8047011c00ec0490a5a012408e804d00170074005804f009201448b486330a5a45ba00ec00b009e014400e804921d614b410f401d80a2007c028800b009e454c055852d0091002e028801f003a0144015803f004601c4879800b0329008e01f94108017015c0058023022500fe027804900a20074015821b023a00fc03882a70346018c2b780531dda08b487e820118b9014e2b7803f00ae002c01680a9031a083c62e401d80a20154029806700e2007404a91be803b00ac00e805500e2069488c81c71de1019e00f805080a7013c050405180a6013c8ab863500a1014e31e80518342013e024811d001d01361138b508093013400184cd0092412a026cc61001e40ca025c0570072038c00740498c6a2d42019c01f22a5004e019914e8013004c004804d282a013400980670872002402787330d8a13f4001806900e2069c8c484e3023a0124872903522c600b40258de0809b004c013c003007646b2009c0670872002402786c50c5e) (q (ReplayFast.packedGroup 3 0x3bf4012915309be4d4420e8897105e1fa494a83c700c20a4c5d28b1a801300048aa8f6d003e00d2003c00b0012000c5fa80250056075c8a9800700264562005c003229d00260009154800700248a8800d22b6017c00f9153005601bc00580031dd6067429684ed05c240ca001c01f22a601bc005800d00be456c055802d0e02000c94692910f6e1ed46b088df065a098446687ed06ae13b436c81230c8e07b2001c01f22a602ac01580031df90036317800922a2027477e802100f2457c019800100124544005809d1dfa45546ed800316c5002e20c805b18b200dc00840098002003c0524007a2a60ed403a807119b6) (ReplayFast.packedGroup 1 0x2003c0018637000a46ca001c0032299001600181a52879000e001914f0002001c8af8bf5005e455400484eb000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38329 : (runProg 6 (evenMask 217) (s38329,get4 s38329 0) p38329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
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
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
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
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h77 h82 h85 h89 h107 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u32 := Z1625
  have u96 := Z1626
  have u43 := (R u107 Z2189 107)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s38329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R Z7139 u116 116),(R u1 Z3 1)⟩,⟨Z999,Z4344,(R (R Z7686 u21 21) u85 85),Z999⟩,⟨Z1846,Z5215,Z1846,Z1846⟩,⟨(R u112 Z2477 112),(R (R Z6357 u82 82) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z189 u67 67),Z3661,Z7381,(R Z189 u67 67)⟩,⟨(R u96 Z1247 96),Z4558,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2002 u55 55),Z5434,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2776,Z6562,Z2776,Z2776⟩⟩,⟨⟨Z375,Z3884,(R (R (R Z7509 u21 21) u82 82) u85 85),Z375⟩,⟨(R u96 Z1456 96),Z4768,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2179,Z5723,Z2179,Z2179⟩,⟨Z2999,Z6808,Z2999,Z2999⟩⟩,⟨⟨(R Z644 u9 9),Z4158,Z7597,(R Z644 u9 9)⟩,⟨(R u32 Z1627 32),Z5069,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2333,Z5998,Z2333,Z2333⟩,⟨Z3207,(R (R Z6975 u21 21) u85 85),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3463,(R Z7297 u77 77),(R u10 (R u1 Z37 1) 10)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4406,(R Z7709 u89 89),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5259,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2517 113),Z6410,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z261,Z3706,(R (R Z7417 u77 77) u116 116),Z261⟩,⟨(R (R Z1355 u82 82) u89 89),Z4604,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2030,Z5480,Z2030,Z2030⟩,⟨(R u119 Z2827 119),Z6641,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R u10 Z470 10),Z4016,(R Z7528 u82 82),(R u10 Z470 10)⟩,⟨(R (R Z1515 u77 77) u89 89),Z4848,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u107 Z2229 107),Z5782,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3081,(R Z6830 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z738,Z4212,(R Z7621 u116 116),Z738⟩,⟨(R u96 Z1650 96),Z5097,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z6063,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7016 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,Z7329,(R u1 Z92 1)⟩,⟨Z1148,Z4462,Z7741,Z1148⟩,⟨Z1931,Z5304,Z1931,Z1931⟩,⟨(R u51 Z2634 51),(R (R Z6462 u21 21) u85 85),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z295,Z3829,(R (R Z7443 u77 77) u89 89),Z295⟩,⟨Z1381,Z4658,Z1381,Z1381⟩,⟨(R u112 Z2070 112),Z5603,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2921 113),(R Z6725 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z538 u9 9) u43 43),Z4070,(R (R Z7554 u82 82) u116 116),(R (R Z538 u9 9) u43 43)⟩,⟨(R u96 Z1547 96),Z4926,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2255 48),Z5837,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3132,Z6888,Z3132,Z3132⟩⟩,⟨⟨Z775,Z4258,(R (R Z7645 u21 21) u85 85),Z775⟩,⟨(R (R Z1733 u33 33) u50 50),Z5127,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6132,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R Z7088 u82 82),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z161,Z3613,(R (R Z7347 u89 89) u116 116),Z161⟩,⟨(R u32 Z1212 32),Z4510,(R Z7776 u116 116),(R u32 Z1212 32)⟩,⟨Z1966,Z5372,Z1966,Z1966⟩,⟨Z2748,(R (R Z6489 u21 21) u85 85),Z2748,Z2748⟩⟩,⟨⟨Z329,Z3866,(R (R Z7476 u77 77) u116 116),Z329⟩,⟨(R u32 Z1418 32),Z4720,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2128,Z5646,Z2128,Z2128⟩,⟨Z2979,(R Z6773 u116 116),Z2979,Z2979⟩⟩,⟨⟨(R Z614 u74 74),Z4118,(R Z7578 u89 89),(R Z614 u74 74)⟩,⟨(R u32 Z1578 32),Z5014,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2305,(R Z5930 u116 116),Z2305,Z2305⟩,⟨Z3165,(R (R Z6948 u82 82) u89 89),Z3165,Z3165⟩⟩,⟨⟨Z936,Z4298,(R (R Z7664 u21 21) u85 85),Z936⟩,⟨Z1765,Z5158,Z1765,Z1765⟩,⟨(R u112 Z2437 112),(R Z6298 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3394,(R (R (R Z7112 u21 21) u85 85) u116 116),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3443,Z7149,(R u65 Z20 65)⟩,⟨Z1005,Z4358,(R (R Z7691 u89 89) u116 116),Z1005⟩,⟨Z1857,Z5224,Z1857,Z1857⟩,⟨(R u112 Z2481 112),(R Z6366 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z194,Z3670,(R (R (R Z7400 u77 77) u82 82) u89 89),Z194⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4570,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2010,Z5440,Z2010,Z2010⟩,⟨Z2780,(R Z6578 u116 116),Z2780,Z2780⟩⟩,⟨⟨Z380,Z3976,(R (R Z7513 u82 82) u89 89),Z380⟩,⟨Z1466,Z4775,Z1466,Z1466⟩,⟨(R Z2186 u74 74),Z5733,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u107 Z3028 107),Z6813,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u10 Z678 10),Z4170,Z7602,(R u10 Z678 10)⟩,⟨(R u32 Z1632 32),Z5073,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2343 u77 77),Z6018,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R Z3233 u55 55),(R (R Z6981 u21 21) u85 85),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R Z7310 u82 82),(R u1 Z41 1)⟩,⟨Z1113,Z4426,(R Z7716 u89 89),Z1113⟩,⟨Z1901,Z5264,Z1901,Z1901⟩,⟨(R (R u113 Z2521 113) u115 115),Z6422,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩⟩,⟨⟨Z265,Z3756,(R (R (R Z7425 u21 21) u77 77) u85 85),Z265⟩,⟨(R (R Z1359 u74 74) u82 82),Z4616,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2039 48),Z5501,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z6662 u116 116),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R u10 Z478 10),Z4030,(R (R Z7533 u82 82) u116 116),(R u10 Z478 10)⟩,⟨Z1519,Z4865,Z1519,Z1519⟩,⟨(R u107 Z2233 107),Z5801,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3099 u116 116),(R Z6838 u89 89),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z742,Z4220,Z7632,Z742⟩,⟨(R u96 Z1654 96),Z5104,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z6084,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7056 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3546,(R (R Z7333 u21 21) u85 85),(R u1 Z102 1)⟩,⟨(R u119 Z1181 119),Z4474,Z7752,(R u119 Z1181 119)⟩,⟨Z1950,Z5309,Z1950,Z1950⟩,⟨(R u51 Z2638 51),(R (R Z6468 u21 21) u85 85),(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z299,Z3842,(R Z7451 u77 77),Z299⟩,⟨Z1395,Z4670,Z1395,Z1395⟩,⟨(R u112 Z2076 112),Z5624,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2933 113),(R Z6734 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4078,(R Z7565 u82 82),(R u107 Z548 107)⟩,⟨(R u96 Z1557 96),Z4939,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5863,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3141,Z6896,Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4268,(R (R Z7650 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5138,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R Z6146 u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3341,(R (R Z7095 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z166,Z3617,(R Z7352 u89 89),Z166⟩,⟨(R u32 Z1219 32),Z4518,(R Z7782 u116 116),(R u32 Z1219 32)⟩,⟨Z1970,Z5385,Z1970,Z1970⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6506 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z346,Z3872,(R Z7494 u82 82),Z346⟩,⟨(R u32 Z1425 32),Z4733,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2144,Z5671,Z2144,Z2144⟩,⟨Z2985,(R Z6788 u77 77),Z2985,Z2985⟩⟩,⟨⟨Z621,Z4126,(R (R Z7582 u89 89) u116 116),Z621⟩,⟨(R u32 Z1582 32),Z5056,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2310,Z5954,Z2310,Z2310⟩,⟨Z3182,(R Z6954 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u51 Z946 51),Z4312,(R (R Z7668 u21 21) u85 85),(R u51 Z946 51)⟩,⟨(R u107 Z1796 107),Z5171,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u48 Z2459 48),(R Z6310 u77 77),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3412,(R (R Z7117 u21 21) u85 85),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3449,Z7156,(R u65 Z28 65)⟩,⟨Z1015,Z4378,(R Z7698 u89 89),Z1015⟩,⟨(R Z1867 u116 116),Z5236,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u112 Z2485 112),(R Z6390 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3680,(R (R Z7406 u77 77) u82 82),(R u1 Z205 1)⟩,⟨Z1314,Z4578,Z1314,Z1314⟩,⟨Z2016,Z5453,Z2016,Z2016⟩,⟨Z2784,Z6600,Z2784,Z2784⟩⟩,⟨⟨Z392,Z3990,(R (R Z7517 u82 82) u89 89),Z392⟩,⟨Z1479,Z4794,Z1479,Z1479⟩,⟨(R u107 Z2218 107),Z5745,(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨(R u107 Z3035 107),(R (R Z6819 u21 21) u85 85),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4186,(R Z7606 u116 116),(R (R Z719 u74 74) u77 77)⟩,⟨(R u32 Z1642 32),Z5079,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2347 u77 77),Z6040,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u119 Z3248 119),(R Z6990 u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R Z7318 u82 82),(R u1 Z45 1)⟩,⟨Z1137,Z4436,(R (R Z7721 u89 89) u116 116),Z1137⟩,⟨Z1919,Z5278,Z1919,Z1919⟩,⟨(R (R Z2574 u82 82) u116 116),(R (R (R Z6450 u21 21) u85 85) u89 89),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩⟩,⟨⟨Z286,Z3761,(R (R (R Z7429 u21 21) u77 77) u85 85),Z286⟩,⟨Z1371,Z4630,Z1371,Z1371⟩,⟨(R u48 Z2047 48),Z5511,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,Z6686,Z2840,Z2840⟩⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z4042,(R (R Z7540 u82 82) u116 116),(R u10 (R Z484 u9 9) 10)⟩,⟨(R u32 Z1523 32),Z4903,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u107 Z2237 107),Z5815,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3104 u116 116),Z6846,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z748,Z4228,(R (R (R Z7636 u21 21) u85 85) u89 89),Z748⟩,⟨(R u96 Z1658 96),Z5116,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),(R Z6112 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3319,(R (R Z7076 u77 77) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z146,Z3560,(R (R (R Z7337 u21 21) u85 85) u116 116),Z146⟩,⟨(R u119 Z1193 119),Z4482,(R Z7757 u116 116),(R u119 Z1193 119)⟩,⟨Z1955,Z5319,Z1955,Z1955⟩,⟨Z2648,(R (R Z6474 u21 21) u85 85),Z2648,Z2648⟩⟩,⟨⟨Z308,Z3854,(R (R Z7455 u77 77) u116 116),Z308⟩,⟨Z1406,Z4698,Z1406,Z1406⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),Z5630,(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57)⟩,⟨Z2958,Z6741,Z2958,Z2958⟩⟩,⟨⟨Z565,Z4086,(R (R Z7569 u21 21) u85 85),Z565⟩,⟨(R u96 Z1561 96),Z4981,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2279 112),Z5867,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3152,(R (R Z6932 u77 77) u82 82),Z3152,Z3152⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4276,(R (R (R Z7654 u21 21) u85 85) u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1753,Z5143,Z1753,Z1753⟩,⟨(R u112 Z2429 112),(R Z6234 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3357,(R Z7101 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z181,Z3632,Z7359,Z181⟩,⟨(R u96 Z1232 96),Z4534,(R Z7821 u116 116),(R u96 Z1232 96)⟩,⟨Z1974,Z5411,Z1974,Z1974⟩,⟨Z2768,Z6536,Z2768,Z2768⟩⟩,⟨⟨(R Z351 u67 67),Z3876,(R Z7500 u82 82),(R Z351 u67 67)⟩,⟨(R u32 Z1432 32),Z4752,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u10 Z2154 10),Z5701,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z2991,(R Z6796 u82 82),Z2991,Z2991⟩⟩,⟨⟨Z628,Z4134,(R Z7587 u89 89),Z628⟩,⟨(R u96 Z1602 96),Z5060,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2314,(R Z5970 u77 77),Z2314,Z2314⟩,⟨Z3191,Z6961,Z3191,Z3191⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4322,(R (R (R Z7673 u21 21) u85 85) u116 116),(R (R Z985 u67 67) u115 115)⟩,⟨Z1820,Z5185,Z1820,Z1820⟩,⟨(R u48 Z2466 48),(R (R Z6326 u77 77) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3420,(R Z7125 u89 89),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3455,(R Z7162 u116 116),(R u65 Z32 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4390,(R Z7703 u89 89),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1871,Z5247,Z1871,Z1871⟩,⟨(R u113 Z2509 113),(R (R Z6401 u21 21) u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3699,(R (R (R Z7411 u21 21) u77 77) u85 85),(R u65 Z227 65)⟩,⟨(R u10 Z1321 10),Z4590,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2021,Z5459,Z2021,Z2021⟩,⟨(R u119 Z2816 119),Z6618,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z404,Z4006,(R Z7523 u82 82),Z404⟩,⟨Z1489,Z4819,Z1489,Z1489⟩,⟨(R u107 Z2225 107),Z5750,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3054,(R (R (R Z6823 u21 21) u85 85) u116 116),Z3054,Z3054⟩⟩,⟨⟨Z724,Z4202,Z7616,Z724⟩,⟨(R u96 Z1646 96),Z5091,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),Z6050,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u119 Z3255 119),Z6996,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3528,Z7323,(R (R Z87 u74 74) u82 82)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4450,(R Z7726 u89 89),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1924,Z5287,Z1924,Z1924⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z6456 u21 21) u85 85),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z291,Z3813,(R (R Z7435 u77 77) u89 89),Z291⟩,⟨Z1375,Z4644,Z1375,Z1375⟩,⟨(R u112 Z2061 112),Z5598,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2869 119),Z6718,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z520,Z4058,(R (R Z7546 u82 82) u116 116),Z520⟩,⟨(R u32 Z1533 32),Z4911,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u107 Z2241 107),Z5821,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3115,(R Z6869 u116 116),Z3115,Z3115⟩⟩,⟨⟨(R Z771 u77 77),Z4242,(R (R (R Z7641 u21 21) u85 85) u89 89),(R Z771 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5120,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2389 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,(R (R (R Z7083 u21 21) u82 82) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z152,Z3575,(R (R Z7342 u21 21) u85 85),Z152⟩,⟨(R u32 Z1203 32),Z4496,Z7768,(R u32 Z1203 32)⟩,⟨Z1959,Z5345,Z1959,Z1959⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z6484 u21 21) u85 85),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z320,Z3861,(R (R Z7462 u77 77) u116 116),Z320⟩,⟨(R Z1410 u89 89),Z4708,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u107 Z2113 107),Z5635,(R u107 Z2113 107),(R u107 Z2113 107)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6766,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z600,Z4102,(R (R Z7573 u21 21) u85 85),Z600⟩,⟨(R u32 Z1574 32),Z4989,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2286 112),Z5872,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3157,(R Z6941 u77 77),Z3157,Z3157⟩⟩,⟨⟨(R Z904 u17 17),Z4286,(R (R Z7659 u21 21) u85 85),(R Z904 u17 17)⟩,⟨Z1760,Z5147,Z1760,Z1760⟩,⟨(R u112 (R u107 Z2433 107) 112),(R (R Z6248 u21 21) u85 85),(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,⟨Z3384,(R (R Z7108 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z185,Z3641,Z7374,Z185⟩,⟨(R u96 Z1241 96),Z4546,(R Z7835 u116 116),(R u96 Z1241 96)⟩,⟨Z1990,Z5422,Z1990,Z1990⟩,⟨Z2772,(R Z6548 u116 116),Z2772,Z2772⟩⟩,⟨⟨Z356,Z3880,(R (R (R Z7504 u21 21) u82 82) u85 85),Z356⟩,⟨(R u96 Z1446 96),Z4758,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2167,Z5712,Z2167,Z2167⟩,⟨Z2995,(R Z6803 u82 82),Z2995,Z2995⟩⟩,⟨⟨Z638,Z4146,(R Z7591 u116 116),Z638⟩,⟨(R u96 Z1606 96),Z5064,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2326,(R Z5986 u89 89),Z2326,Z2326⟩,⟨Z3202,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3202,Z3202⟩⟩,⟨⟨Z990,Z4334,(R (R Z7679 u21 21) u85 85),Z990⟩,⟨Z1832,Z5198,Z1832,Z1832⟩,⟨(R u112 Z2473 112),(R Z6351 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3427,(R Z7131 u116 116),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3436,Z7142,(R u1 Z4 1)⟩,⟨Z1001,Z4350,(R (R Z7687 u21 21) u85 85),Z1001⟩,⟨Z1848,Z5217,Z1848,Z1848⟩,⟨(R u112 Z2478 112),(R (R Z6358 u82 82) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z190 u67 67),Z3665,(R Z7383 u116 116),(R Z190 u67 67)⟩,⟨Z1255,Z4560,Z1255,Z1255⟩,⟨Z2004,Z5435,Z2004,Z2004⟩,⟨Z2777,Z6566,Z2777,Z2777⟩⟩,⟨⟨Z377,Z3885,(R (R (R Z7510 u21 21) u82 82) u85 85),Z377⟩,⟨(R u96 Z1457 96),Z4769,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2183,Z5724,Z2183,Z2183⟩,⟨(R u51 Z3004 51),Z6809,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z671,Z4160,Z7598,Z671⟩,⟨(R u32 Z1628 32),Z5070,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2335,(R Z6006 u116 116),Z2335,Z2335⟩,⟨Z3208,(R (R (R Z6976 u21 21) u85 85) u116 116),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,(R Z7307 u82 82),(R u1 Z38 1)⟩,⟨Z1095,Z4410,(R Z7710 u89 89),Z1095⟩,⟨(R (R Z1896 u33 33) u53 53),Z5260,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2518 113),Z6414,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z262,Z3735,(R Z7421 u77 77),Z262⟩,⟨(R (R Z1356 u74 74) u89 89),Z4606,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2032 48),Z5483,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2828 119),Z6646,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R u10 Z471 10),Z4018,(R Z7529 u82 82),(R u10 Z471 10)⟩,⟨(R (R Z1516 u77 77) u85 85),Z4854,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u107 Z2230 107),Z5785,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3082,(R (R Z6833 u89 89) u116 116),Z3082,Z3082⟩⟩,⟨⟨Z739,Z4214,(R Z7622 u116 116),Z739⟩,⟨(R u96 Z1651 96),Z5098,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),Z6066,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7019,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,Z7330,(R u1 Z99 1)⟩,⟨(R (R Z1172 u21 21) u55 55),Z4466,Z7743,(R (R Z1172 u21 21) u55 55)⟩,⟨Z1934,Z5305,Z1934,Z1934⟩,⟨(R u51 Z2635 51),(R (R Z6464 u21 21) u85 85),(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨Z296,Z3830,(R Z7445 u77 77),Z296⟩,⟨Z1382,Z4662,Z1382,Z1382⟩,⟨(R u112 Z2071 112),Z5606,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2924 113),Z6726,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4072,(R (R Z7555 u82 82) u116 116),(R u107 Z542 107)⟩,⟨(R u96 Z1548 96),Z4927,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2259 48),Z5846,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3133,(R (R Z6889 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨Z777,Z4262,(R (R (R Z7646 u21 21) u85 85) u116 116),Z777⟩,⟨(R Z1734 u33 33),Z5128,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2404 48),Z6134,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,(R (R Z7089 u82 82) u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z162,Z3614,(R Z7348 u89 89),Z162⟩,⟨(R u32 Z1215 32),Z4512,Z7779,(R u32 Z1215 32)⟩,⟨Z1967,Z5381,Z1967,Z1967⟩,⟨Z2749,(R (R Z6490 u21 21) u85 85),Z2749,Z2749⟩⟩,⟨⟨Z334,Z3868,(R (R (R Z7489 u21 21) u82 82) u85 85),Z334⟩,⟨(R u32 Z1419 32),Z4722,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2134,Z5649,Z2134,Z2134⟩,⟨Z2982,Z6777,Z2982,Z2982⟩⟩,⟨⟨Z616,Z4120,(R Z7579 u89 89),Z616⟩,⟨(R u32 Z1579 32),Z5016,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2306,Z5934,Z2306,Z2306⟩,⟨Z3179,(R Z6951 u82 82),Z3179,Z3179⟩⟩,⟨⟨Z941,Z4302,(R (R Z7665 u21 21) u85 85),Z941⟩,⟨(R u51 Z1771 51),Z5160,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2456 48),(R (R (R Z6302 u21 21) u77 77) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3395,(R (R Z7113 u21 21) u85 85),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,Z7150,(R u65 Z21 65)⟩,⟨Z1010,Z4362,(R Z7692 u89 89),Z1010⟩,⟨Z1859,Z5228,Z1859,Z1859⟩,⟨(R u112 Z2482 112),(R Z6370 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3672,(R (R Z7403 u77 77) u82 82),(R u1 Z195 1)⟩,⟨Z1307,Z4572,Z1307,Z1307⟩,⟨(R u119 Z2013 119),Z5441,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2781,(R Z6580 u116 116),Z2781,Z2781⟩⟩,⟨⟨Z383,Z3978,(R (R Z7514 u82 82) u89 89),Z383⟩,⟨Z1473,Z4777,Z1473,Z1473⟩,⟨(R Z2187 u74 74),Z5736,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3029,Z6815,Z3029,Z3029⟩⟩,⟨⟨Z680,Z4172,Z7603,Z680⟩,⟨(R u32 Z1633 32),Z5075,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2344 u77 77),Z6026,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3234,(R (R Z6986 u89 89) u116 116),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R Z7312 u82 82),(R u1 Z42 1)⟩,⟨Z1114,Z4430,(R Z7717 u89 89),Z1114⟩,⟨Z1906,Z5265,Z1906,Z1906⟩,⟨(R u113 Z2553 113),(R Z6426 u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3758,(R (R (R Z7426 u21 21) u77 77) u85 85),Z267⟩,⟨Z1360,Z4618,Z1360,Z1360⟩,⟨(R u48 Z2041 48),Z5505,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6664 u116 116),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z4032,(R Z7534 u82 82),(R u10 (R Z480 u9 9) 10)⟩,⟨(R u32 Z1520 32),Z4866,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u107 Z2234 107),Z5809,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3100 u116 116),Z6839,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z743,Z4222,(R (R (R Z7633 u21 21) u85 85) u89 89),Z743⟩,⟨(R u96 Z1655 96),Z5105,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z6090,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7061,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3553,(R (R Z7334 u21 21) u85 85),(R u1 Z103 1)⟩,⟨(R u119 Z1184 119),Z4476,Z7753,(R u119 Z1184 119)⟩,⟨Z1951,Z5312,Z1951,Z1951⟩,⟨Z2645,(R (R (R Z6469 u21 21) u85 85) u116 116),Z2645,Z2645⟩⟩,⟨⟨Z300,Z3847,(R Z7452 u77 77),Z300⟩,⟨Z1403,Z4672,Z1403,Z1403⟩,⟨Z2079,Z5625,Z2079,Z2079⟩,⟨(R u113 Z2936 113),Z6735,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z550,Z4080,(R Z7566 u82 82),Z550⟩,⟨(R u96 Z1558 96),Z4942,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z5864,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3143,Z6898,Z3143,Z3143⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4270,(R (R Z7651 u21 21) u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1749,Z5139,Z1749,Z1749⟩,⟨(R u48 Z2411 48),(R Z6148 u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3351,(R Z7096 u89 89),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z167,Z3618,Z7355,Z167⟩,⟨(R u32 Z1221 32),Z4520,Z7796,(R u32 Z1221 32)⟩,⟨Z1971,Z5389,Z1971,Z1971⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6510 u89 89) u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z347 u67 67),Z3873,(R (R Z7495 u82 82) u116 116),(R Z347 u67 67)⟩,⟨(R u32 Z1426 32),Z4734,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u10 Z2145 10),Z5679,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z2988,(R Z6793 u82 82),Z2988,Z2988⟩⟩,⟨⟨Z622,Z4128,(R Z7583 u89 89),Z622⟩,⟨(R u96 Z1599 96),Z5057,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2311,Z5955,Z2311,Z2311⟩,⟨Z3184,(R Z6956 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u51 Z956 51),Z4314,(R (R Z7670 u21 21) u85 85),(R u51 Z956 51)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5173,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2460 48),(R Z6314 u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3413,(R Z7119 u89 89),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,Z7157,(R u65 Z29 65)⟩,⟨Z1021,Z4382,(R (R Z7699 u89 89) u116 116),Z1021⟩,⟨(R Z1868 u116 116),Z5237,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u112 Z2487 112),(R Z6394 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3682,(R (R Z7408 u77 77) u82 82),(R u1 Z207 1)⟩,⟨(R u10 Z1315 10),Z4582,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u119 Z2017 119),Z5454,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2785,Z6602,Z2785,Z2785⟩⟩,⟨⟨Z398,Z3994,(R (R Z7520 u82 82) u89 89),Z398⟩,⟨Z1482,Z4802,Z1482,Z1482⟩,⟨(R u107 Z2219 107),Z5746,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u107 Z3037 107),(R (R Z6820 u21 21) u85 85),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4190,Z7607,(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1643 96),Z5080,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2348,(R Z6042 u77 77),Z2348,Z2348⟩,⟨(R u119 Z3251 119),(R Z6991 u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3510,(R (R Z7320 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z1141,Z4438,(R (R Z7722 u89 89) u116 116),Z1141⟩,⟨Z1920,Z5280,Z1920,Z1920⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z287,Z3762,(R (R (R Z7431 u21 21) u77 77) u85 85),Z287⟩,⟨Z1372,Z4632,Z1372,Z1372⟩,⟨(R u48 Z2048 48),Z5516,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2864 u55 55),Z6706,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z512,Z4046,(R Z7541 u82 82),Z512⟩,⟨(R u32 Z1530 32),Z4904,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u107 Z2238 107),Z5816,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3105,(R Z6850 u116 116),Z3105,Z3105⟩⟩,⟨⟨Z749,Z4234,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),Z749⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5117,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2386 112),(R Z6114 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3321,(R Z7077 u77 77),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z147,Z3561,(R (R Z7338 u21 21) u85 85),Z147⟩,⟨(R u119 Z1194 119),Z4484,Z7760,(R u119 Z1194 119)⟩,⟨Z1956,Z5322,Z1956,Z1956⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z6476 u21 21) u85 85),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z309,Z3858,(R Z7458 u77 77),Z309⟩,⟨(R Z1407 u89 89),Z4702,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5631,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2959,(R Z6742 u116 116),Z2959,Z2959⟩⟩,⟨⟨(R u10 Z567 10),Z4090,(R (R Z7570 u21 21) u85 85),(R u10 Z567 10)⟩,⟨Z1570,Z4984,Z1570,Z1570⟩,⟨(R u112 Z2280 112),Z5869,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3153,(R (R (R Z6934 u21 21) u77 77) u85 85),Z3153,Z3153⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4278,(R (R Z7655 u21 21) u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1754,Z5144,Z1754,Z1754⟩,⟨(R u112 Z2430 112),(R Z6238 u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3375,Z7104,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z182,Z3635,Z7360,Z182⟩,⟨(R u96 Z1235 96),Z4536,Z7825,(R u96 Z1235 96)⟩,⟨Z1975,Z5414,Z1975,Z1975⟩,⟨Z2769,Z6538,Z2769,Z2769⟩⟩,⟨⟨(R Z352 u67 67),Z3877,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R Z352 u67 67)⟩,⟨(R u96 Z1440 96),Z4753,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u10 Z2156 10),Z5704,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z2992,(R Z6797 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z632,Z4138,Z7588,Z632⟩,⟨(R u96 Z1603 96),Z5061,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2315,(R Z5974 u82 82),Z2315,Z2315⟩,⟨Z3192,Z6964,Z3192,Z3192⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4326,(R (R (R Z7675 u21 21) u85 85) u116 116),(R (R Z986 u67 67) u115 115)⟩,⟨Z1821,Z5186,Z1821,Z1821⟩,⟨(R u48 Z2468 48),(R (R Z6328 u77 77) u116 116),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3422,(R Z7126 u89 89),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3456,Z7170,(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4394,(R Z7705 u89 89),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1873,Z5253,Z1873,Z1873⟩,⟨(R u113 Z2510 113),(R (R Z6402 u21 21) u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3701,(R Z7413 u77 77),(R u65 Z233 65)⟩,⟨(R u10 Z1327 10),Z4594,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u119 Z2022 119),Z5460,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2821 119),Z6628,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z405,Z4010,(R Z7524 u82 82),Z405⟩,⟨(R Z1490 u21 21),Z4828,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u107 Z2226 107),Z5751,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3075,(R (R Z6827 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z735,Z4204,Z7617,Z735⟩,⟨(R u96 Z1647 96),Z5093,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3260,Z7000,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,Z7325,(R u1 Z89 1)⟩,⟨(R Z1145 u85 85),Z4452,(R Z7730 u89 89),(R Z1145 u85 85)⟩,⟨Z1925,Z5290,Z1925,Z1925⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z6457 u21 21) u85 85),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z292,Z3817,(R (R (R Z7438 u77 77) u89 89) u116 116),Z292⟩,⟨Z1376,Z4646,Z1376,Z1376⟩,⟨(R u112 Z2064 112),Z5599,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2870 119),(R (R Z6719 u21 21) u85 85),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z529,Z4060,(R Z7549 u82 82),Z529⟩,⟨(R u32 Z1534 32),Z4916,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2242,Z5822,Z2242,Z2242⟩,⟨Z3121,(R Z6871 u116 116),Z3121,Z3121⟩⟩,⟨⟨(R Z772 u77 77),Z4246,(R (R (R Z7642 u21 21) u85 85) u89 89),(R Z772 u77 77)⟩,⟨Z1712,Z5122,Z1712,Z1712⟩,⟨(R u112 Z2390 112),(R (R Z6124 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,(R (R Z7084 u82 82) u89 89),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z158,Z3577,(R Z7344 u89 89),Z158⟩,⟨(R u32 Z1206 32),Z4498,Z7769,(R u32 Z1206 32)⟩,⟨Z1960,Z5362,Z1960,Z1960⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z6485 u21 21) u85 85),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z322,Z3862,(R Z7471 u77 77),Z322⟩,⟨(R Z1412 u89 89),Z4710,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2116,Z5636,Z2116,Z2116⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6767 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z611,Z4106,(R (R Z7575 u21 21) u85 85),Z611⟩,⟨(R u32 Z1575 32),Z5001,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2287 112),Z5879,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3158,(R Z6945 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4288,(R (R Z7660 u21 21) u85 85),(R (R Z906 u17 17) u50 50)⟩,⟨Z1761,Z5150,Z1761,Z1761⟩,⟨(R u112 (R u107 Z2434 107) 112),Z6254,(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,⟨Z3385,(R (R Z7109 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z186,Z3656,(R Z7377 u116 116),Z186⟩,⟨(R u96 Z1242 96),Z4550,(R Z7840 u116 116),(R u96 Z1242 96)⟩,⟨Z1992,Z5423,Z1992,Z1992⟩,⟨Z2773,Z6552,Z2773,Z2773⟩⟩,⟨⟨Z359,Z3881,(R (R (R Z7505 u21 21) u82 82) u85 85),Z359⟩,⟨(R u96 Z1450 96),Z4761,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2168,Z5717,Z2168,Z2168⟩,⟨Z2996,(R Z6804 u82 82),Z2996,Z2996⟩⟩,⟨⟨(R Z639 u9 9),Z4148,Z7594,(R Z639 u9 9)⟩,⟨(R u96 Z1607 96),Z5065,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2327,Z5990,Z2327,Z2327⟩,⟨Z3203,(R (R Z6972 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨Z991,Z4336,(R (R Z7680 u21 21) u85 85),Z991⟩,⟨Z1834,Z5203,Z1834,Z1834⟩,⟨(R u112 Z2474 112),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3428,Z7132,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3437,Z7145,(R u1 Z8 1)⟩,⟨Z1002,Z4352,(R Z7688 u89 89),Z1002⟩,⟨Z1851,Z5219,Z1851,Z1851⟩,⟨(R u112 Z2479 112),(R (R Z6359 u82 82) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z191 u67 67),Z3666,Z7390,(R Z191 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4562,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2006 119),Z5436,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2778,Z6570,Z2778,Z2778⟩⟩,⟨⟨Z378,Z3886,(R (R (R Z7511 u21 21) u82 82) u85 85),Z378⟩,⟨(R u96 Z1458 96),Z4773,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2184 u74 74),Z5725,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3006,Z6810,Z3006,Z3006⟩⟩,⟨⟨(R u10 Z676 10),Z4162,(R Z7599 u116 116),(R u10 Z676 10)⟩,⟨(R u32 Z1629 32),Z5071,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2338,(R Z6008 u116 116),Z2338,Z2338⟩,⟨Z3210,(R (R Z6977 u21 21) u85 85),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R (R (R Z7308 u21 21) u82 82) u85 85),(R u1 Z39 1)⟩,⟨Z1107,Z4422,(R Z7711 u89 89),Z1107⟩,⟨(R (R Z1897 u33 33) u53 53),Z5261,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2519 113),Z6416,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z263,Z3741,(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),Z263⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4610,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2035 48),Z5491,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2833 119),Z6652,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u10 Z472 10),Z4020,(R Z7530 u82 82),(R u10 Z472 10)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z4861,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u107 Z2231 107),Z5788,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨Z3088,(R Z6836 u89 89),Z3088,Z3088⟩⟩,⟨⟨Z740,Z4216,Z7625,Z740⟩,⟨(R u96 Z1652 96),Z5100,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),(R Z6078 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7028,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,Z7331,(R u1 Z100 1)⟩,⟨(R Z1173 u55 55),Z4468,Z7747,(R Z1173 u55 55)⟩,⟨Z1943,Z5306,Z1943,Z1943⟩,⟨(R u51 Z2636 51),(R (R Z6465 u21 21) u85 85),(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z297,Z3831,(R Z7446 u77 77),Z297⟩,⟨Z1385,Z4666,Z1385,Z1385⟩,⟨(R u112 Z2073 112),Z5617,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2927 113),Z6732,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z544,Z4074,(R (R Z7556 u82 82) u116 116),Z544⟩,⟨(R u96 Z1549 96),Z4930,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2260 48),Z5849,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3134,(R Z6890 u89 89),Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4264,(R (R Z7647 u21 21) u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5133,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6138,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,(R Z7093 u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z164,Z3615,(R Z7350 u89 89),Z164⟩,⟨(R u32 Z1216 32),Z4514,Z7780,(R u32 Z1216 32)⟩,⟨Z1968,Z5382,Z1968,Z1968⟩,⟨Z2750,(R (R Z6492 u21 21) u85 85),Z2750,Z2750⟩⟩,⟨⟨Z335,Z3869,(R (R Z7490 u82 82) u89 89),Z335⟩,⟨(R u32 Z1420 32),Z4730,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2136,Z5652,Z2136,Z2136⟩,⟨Z2983,(R (R (R Z6781 u21 21) u77 77) u85 85),Z2983,Z2983⟩⟩,⟨⟨(R Z617 u74 74),Z4122,(R Z7580 u89 89),(R Z617 u74 74)⟩,⟨(R u32 Z1580 32),Z5037,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2307,Z5942,Z2307,Z2307⟩,⟨Z3180,(R Z6952 u82 82),Z3180,Z3180⟩⟩,⟨⟨Z944,Z4306,(R (R Z7666 u21 21) u85 85),Z944⟩,⟨Z1772,Z5164,Z1772,Z1772⟩,⟨(R u48 Z2457 48),(R (R (R Z6304 u21 21) u77 77) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3397,(R (R Z7115 u21 21) u85 85),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R Z7152 u116 116),(R u65 Z22 65)⟩,⟨Z1013,Z4370,(R Z7695 u89 89),Z1013⟩,⟨(R Z1865 u116 116),Z5230,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2483 112),(R (R Z6378 u82 82) u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u1 Z199 1),Z3675,(R (R Z7404 u77 77) u82 82),(R u1 Z199 1)⟩,⟨(R u10 Z1310 10),Z4574,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨Z2014,Z5443,Z2014,Z2014⟩,⟨Z2782,Z6590,Z2782,Z2782⟩⟩,⟨⟨Z386,Z3982,(R (R Z7515 u82 82) u89 89),Z386⟩,⟨Z1476,Z4779,Z1476,Z1476⟩,⟨(R Z2188 u74 74),Z5743,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u107 Z3031 107),Z6816,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z695,Z4178,Z7604,Z695⟩,⟨(R u32 Z1636 32),Z5077,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2345 u77 77),Z6030,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R Z3235 u55 55),(R Z6987 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3493,(R Z7313 u82 82),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1119 u21 21),Z4432,(R (R Z7718 u89 89) u116 116),(R Z1119 u21 21)⟩,⟨Z1912,Z5266,Z1912,Z1912⟩,⟨(R u113 Z2554 113),Z6438,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z272,Z3759,(R (R (R Z7427 u21 21) u77 77) u85 85),Z272⟩,⟨Z1362,Z4622,Z1362,Z1362⟩,⟨(R u48 Z2044 48),Z5506,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6672 u116 116),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z4034,(R Z7536 u82 82),(R u10 (R Z481 u9 9) 10)⟩,⟨(R u32 Z1521 32),Z4875,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u107 Z2235 107),Z5810,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3101,(R Z6842 u116 116),Z3101,Z3101⟩⟩,⟨⟨Z745,Z4224,(R (R (R Z7634 u21 21) u85 85) u89 89),Z745⟩,⟨(R u96 Z1656 96),Z5108,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),Z6092,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3555,(R (R Z7335 u21 21) u85 85),(R u1 Z104 1)⟩,⟨Z1191,Z4478,(R Z7754 u116 116),Z1191⟩,⟨Z1953,Z5316,Z1953,Z1953⟩,⟨Z2646,(R (R (R Z6470 u21 21) u85 85) u116 116),Z2646,Z2646⟩⟩,⟨⟨Z302,Z3848,(R Z7453 u77 77),Z302⟩,⟨Z1404,Z4694,Z1404,Z1404⟩,⟨Z2083,Z5627,Z2083,Z2083⟩,⟨(R Z2942 u89 89),(R (R Z6736 u21 21) u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u107 Z557 107),Z4082,(R (R (R Z7567 u21 21) u85 85) u89 89),(R u107 Z557 107)⟩,⟨(R u96 Z1559 96),Z4953,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 (R u107 Z2274 107) 112),Z5865,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3144,Z6899,Z3144,Z3144⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4272,(R (R Z7652 u21 21) u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1750,Z5140,Z1750,Z1750⟩,⟨(R Z2427 u43 43),Z6150,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3352,Z7097,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z179,Z3619,(R Z7356 u116 116),Z179⟩,⟨Z1224,Z4522,(R Z7818 u116 116),Z1224⟩,⟨Z1972,Z5398,Z1972,Z1972⟩,⟨Z2762,(R Z6522 u89 89),Z2762,Z2762⟩⟩,⟨⟨(R Z348 u67 67),Z3874,(R Z7498 u82 82),(R Z348 u67 67)⟩,⟨(R u32 Z1430 32),Z4741,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u10 Z2146 10),Z5686,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z2989,(R (R (R Z6794 u21 21) u82 82) u85 85),Z2989,Z2989⟩⟩,⟨⟨Z626,Z4130,(R Z7585 u89 89),Z626⟩,⟨(R u96 Z1600 96),Z5058,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2312,Z5956,Z2312,Z2312⟩,⟨Z3189,(R (R Z6959 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z967,Z4318,(R (R Z7671 u21 21) u85 85),Z967⟩,⟨Z1818,Z5183,Z1818,Z1818⟩,⟨(R u48 Z2461 48),(R Z6322 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3417,(R (R Z7122 u89 89) u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3452,(R Z7160 u116 116),(R u65 Z30 65)⟩,⟨Z1023,Z4384,(R Z7700 u89 89),Z1023⟩,⟨(R Z1869 u116 116),Z5240,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2507 113),(R Z6398 u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3684,(R (R Z7409 u77 77) u82 82),(R u1 Z212 1)⟩,⟨Z1316,Z4584,Z1316,Z1316⟩,⟨(R u119 Z2019 119),Z5455,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2786,(R Z6606 u116 116),Z2786,Z2786⟩⟩,⟨⟨Z401,Z3998,(R (R Z7521 u82 82) u89 89),Z401⟩,⟨Z1485,Z4811,Z1485,Z1485⟩,⟨(R u107 Z2223 107),Z5748,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u107 Z3044 107),(R (R Z6821 u21 21) u85 85),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z721 u77 77),Z4194,(R Z7612 u116 116),(R Z721 u77 77)⟩,⟨(R u96 Z1644 96),Z5083,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),(R Z6046 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u119 Z3252 119),Z6993,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,(R Z7321 u89 89),(R u65 Z65 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4442,(R Z7724 u89 89),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1922,Z5282,Z1922,Z1922⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R Z6453 u21 21) u85 85),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z288,Z3763,(R (R (R Z7432 u21 21) u77 77) u85 85),Z288⟩,⟨Z1373,Z4634,Z1373,Z1373⟩,⟨(R u48 Z2050 48),Z5537,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2865 u55 55),Z6712,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z517,Z4050,(R Z7543 u82 82),Z517⟩,⟨(R u32 Z1531 32),Z4908,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u107 Z2239 107),Z5818,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3108,(R Z6857 u116 116),Z3108,Z3108⟩⟩,⟨⟨Z767,Z4236,(R (R (R Z7638 u21 21) u85 85) u89 89),Z767⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5118,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2387 112),Z6118,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3323,(R Z7079 u77 77),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z149,Z3566,(R (R Z7340 u21 21) u85 85),Z149⟩,⟨(R Z1195 u85 85),Z4486,Z7761,(R Z1195 u85 85)⟩,⟨Z1957,Z5335,Z1957,Z1957⟩,⟨(R u113 Z2712 113),(R (R Z6481 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z310,Z3859,(R Z7459 u77 77),Z310⟩,⟨(R Z1408 u89 89),Z4704,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),Z5633,(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57)⟩,⟨Z2962,Z6746,Z2962,Z2962⟩⟩,⟨⟨Z590,Z4094,(R (R Z7571 u21 21) u85 85),Z590⟩,⟨Z1572,Z4986,Z1572,Z1572⟩,⟨(R u112 Z2281 112),Z5870,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3155,(R Z6938 u77 77),Z3155,Z3155⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4280,(R (R Z7657 u21 21) u85 85),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z5145,Z1756,Z1756⟩,⟨(R u112 Z2431 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3378,Z7105,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z183,Z3637,Z7361,Z183⟩,⟨(R u96 Z1236 96),Z4538,Z7830,(R u96 Z1236 96)⟩,⟨Z1976,Z5417,Z1976,Z1976⟩,⟨Z2770,Z6541,Z2770,Z2770⟩⟩,⟨⟨Z353,Z3878,(R (R (R Z7502 u21 21) u82 82) u85 85),Z353⟩,⟨(R u96 Z1444 96),Z4755,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2164,Z5706,Z2164,Z2164⟩,⟨Z2993,(R Z6798 u82 82),Z2993,Z2993⟩⟩,⟨⟨Z633,Z4140,Z7589,Z633⟩,⟨(R u96 Z1604 96),Z5062,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2318,(R (R Z5981 u21 21) u85 85),Z2318,Z2318⟩,⟨Z3193,(R Z6965 u116 116),Z3193,Z3193⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4330,(R (R (R Z7676 u21 21) u85 85) u116 116),(R (R Z988 u67 67) u115 115)⟩,⟨Z1822,Z5189,Z1822,Z1822⟩,⟨(R u48 Z2471 48),(R Z6340 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3424,(R Z7127 u89 89),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3460,Z7172,Z35⟩,⟨(R (R Z1039 u82 82) u116 116),Z4402,(R (R Z7706 u89 89) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1880,Z5257,Z1880,Z1880⟩,⟨(R u113 Z2515 113),(R (R Z6403 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3703,(R Z7414 u77 77),Z247⟩,⟨Z1329,Z4596,Z1329,Z1329⟩,⟨(R u119 Z2023 119),Z5462,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2822 119),(R Z6630 u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u65 Z447 65),Z4012,(R (R Z7525 u82 82) u116 116),(R u65 Z447 65)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4831,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u107 Z2227 107),Z5760,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3077,(R (R Z6828 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z736,Z4206,(R Z7618 u116 116),Z736⟩,⟨(R u96 Z1648 96),Z5094,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),(R (R Z6056 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3264,(R Z7003 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3533,(R Z7326 u116 116),(R u1 Z90 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4454,(R Z7731 u89 89),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1929,Z5293,Z1929,Z1929⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z6458 u21 21) u85 85),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z293,Z3823,(R (R Z7439 u77 77) u89 89),Z293⟩,⟨Z1378,Z4654,Z1378,Z1378⟩,⟨(R u112 Z2065 112),Z5600,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2876 119),(R Z6720 u89 89),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R (R Z534 u9 9) u43 43),Z4062,(R Z7550 u82 82),(R (R Z534 u9 9) u43 43)⟩,⟨(R u32 Z1535 32),Z4924,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2253 48),Z5834,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6872 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z773 u77 77),Z4250,(R (R Z7643 u21 21) u85 85),(R Z773 u77 77)⟩,⟨Z1723,Z5124,Z1723,Z1723⟩,⟨Z2399,(R Z6126 u89 89),Z2399,Z2399⟩,⟨Z3328,(R Z7085 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z159,Z3578,(R Z7345 u89 89),Z159⟩,⟨(R u32 Z1209 32),Z4502,(R Z7770 u116 116),(R u32 Z1209 32)⟩,⟨Z1962,Z5368,Z1962,Z1962⟩,⟨(R u113 Z2724 113),(R (R Z6486 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z325,Z3863,(R Z7473 u77 77),Z325⟩,⟨Z1413,Z4714,Z1413,Z1413⟩,⟨(R u107 Z2122 107),Z5644,(R u107 Z2122 107),(R u107 Z2122 107)⟩,⟨Z2973,(R Z6768 u89 89),Z2973,Z2973⟩⟩,⟨⟨(R Z612 u74 74),Z4110,(R (R Z7576 u21 21) u85 85),(R Z612 u74 74)⟩,⟨(R u32 Z1576 32),Z5002,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,Z5883,Z2295,Z2295⟩,⟨Z3163,(R Z6946 u82 82),Z3163,Z3163⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4294,(R (R (R Z7661 u21 21) u85 85) u116 116),(R (R Z907 u17 17) u50 50)⟩,⟨Z1762,Z5152,Z1762,Z1762⟩,⟨(R u112 Z2435 112),(R Z6272 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3392,(R (R Z7110 u21 21) u85 85),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z187,Z3658,Z7378,Z187⟩,⟨(R u96 Z1244 96),Z4554,(R Z7842 u116 116),(R u96 Z1244 96)⟩,⟨Z1999,Z5424,Z1999,Z1999⟩,⟨Z2774,Z6557,Z2774,Z2774⟩⟩,⟨⟨Z372,Z3882,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z372⟩,⟨(R u96 Z1451 96),Z4763,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2170,Z5718,Z2170,Z2170⟩,⟨Z2997,(R (R Z6806 u21 21) u85 85),Z2997,Z2997⟩⟩,⟨⟨(R Z640 u9 9),Z4150,Z7595,(R Z640 u9 9)⟩,⟨(R u96 Z1608 96),Z5066,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2329,Z5992,Z2329,Z2329⟩,⟨Z3205,(R (R Z6973 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨Z992,Z4338,(R (R Z7681 u21 21) u85 85),Z992⟩,⟨Z1844,Z5211,Z1844,Z1844⟩,⟨(R u112 Z2475 112),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3432,Z7134,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3439,(R Z7146 u116 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1004,Z4354,(R Z7690 u89 89),Z1004⟩,⟨Z1853,Z5220,Z1853,Z1853⟩,⟨(R u112 Z2480 112),(R Z6362 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z192 u67 67),Z3668,(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),(R Z192 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4564,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2009 119),Z5438,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2779,Z6574,Z2779,Z2779⟩⟩,⟨⟨Z379,Z3974,(R (R Z7512 u82 82) u89 89),Z379⟩,⟨Z1463,Z4774,Z1463,Z1463⟩,⟨(R Z2185 u74 74),Z5727,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3026,(R Z6812 u116 116),Z3026,Z3026⟩⟩,⟨⟨(R u10 Z677 10),Z4164,Z7600,(R u10 Z677 10)⟩,⟨(R u32 Z1631 32),Z5072,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2342,Z6010,Z2342,Z2342⟩,⟨Z3211,(R (R Z6979 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3467,(R (R Z7309 u82 82) u89 89),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1108,Z4424,(R (R Z7712 u89 89) u116 116),Z1108⟩,⟨Z1899,Z5263,Z1899,Z1899⟩,⟨(R u113 Z2520 113),Z6418,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z264,Z3755,(R (R (R Z7424 u21 21) u77 77) u85 85),Z264⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4614,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2038 48),Z5492,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z6656 u116 116),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R u10 Z475 10),Z4022,(R Z7532 u82 82),(R u10 Z475 10)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z4863,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u107 Z2232 107),Z5797,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3094,(R Z6837 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z741,Z4218,Z7631,Z741⟩,⟨(R u96 Z1653 96),Z5101,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),(R Z6080 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7029,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3543,(R (R (R Z7332 u21 21) u85 85) u89 89),(R u1 Z101 1)⟩,⟨(R (R Z1174 u21 21) u55 55),Z4470,(R Z7748 u116 116),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1948,Z5308,Z1948,Z1948⟩,⟨(R u51 Z2637 51),(R (R Z6466 u21 21) u85 85),(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z298,Z3832,(R (R Z7447 u77 77) u116 116),Z298⟩,⟨Z1394,Z4668,Z1394,Z1394⟩,⟨(R u112 Z2074 112),Z5620,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2930 113),(R Z6733 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4076,(R Z7558 u82 82),(R u107 Z545 107)⟩,⟨(R u96 Z1556 96),Z4932,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2261 48),Z5852,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3135,Z6891,Z3135,Z3135⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4266,(R (R Z7649 u21 21) u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5137,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z6142,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,(R Z7094 u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z165,Z3616,(R Z7351 u89 89),Z165⟩,⟨(R u32 Z1218 32),Z4516,Z7781,(R u32 Z1218 32)⟩,⟨Z1969,Z5383,Z1969,Z1969⟩,⟨Z2754,(R Z6494 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z336,Z3870,(R Z7491 u82 82),Z336⟩,⟨(R u32 Z1424 32),Z4732,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2138,Z5658,Z2138,Z2138⟩,⟨Z2984,(R (R Z6787 u77 77) u116 116),Z2984,Z2984⟩⟩,⟨⟨Z620,Z4124,(R Z7581 u89 89),Z620⟩,⟨(R u32 Z1581 32),Z5053,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2309,Z5951,Z2309,Z2309⟩,⟨Z3181,(R (R Z6953 u82 82) u116 116),Z3181,Z3181⟩⟩,⟨⟨(R u51 Z945 51),Z4310,(R (R (R Z7667 u21 21) u85 85) u116 116),(R u51 Z945 51)⟩,⟨(R u51 Z1775 51),Z5167,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2458 48),(R (R Z6306 u77 77) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3399,(R (R Z7116 u21 21) u85 85),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3447,Z7155,(R u65 Z23 65)⟩,⟨Z1014,Z4374,(R Z7697 u89 89),Z1014⟩,⟨Z1866,Z5233,Z1866,Z1866⟩,⟨(R u112 Z2484 112),(R (R Z6380 u82 82) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u1 Z201 1),Z3677,(R (R (R Z7405 u77 77) u82 82) u116 116),(R u1 Z201 1)⟩,⟨(R u10 Z1313 10),Z4576,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u119 Z2015 119),Z5446,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2783,Z6594,Z2783,Z2783⟩⟩,⟨⟨Z391,Z3986,(R (R (R Z7516 u82 82) u89 89) u116 116),Z391⟩,⟨Z1478,Z4782,Z1478,Z1478⟩,⟨(R u107 Z2217 107),Z5744,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3032,(R (R (R Z6818 u21 21) u85 85) u89 89),Z3032,Z3032⟩⟩,⟨⟨Z717,Z4182,Z7605,Z717⟩,⟨(R u32 Z1640 32),Z5078,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R Z2346 u77 77),Z6038,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R Z3236 u55 55),(R Z6989 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3495,(R (R Z7314 u82 82) u116 116),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1121,Z4434,(R (R Z7720 u89 89) u116 116),Z1121⟩,⟨Z1918,Z5267,Z1918,Z1918⟩,⟨(R u113 Z2556 113),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z283,Z3760,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),Z283⟩,⟨Z1363,Z4624,Z1363,Z1363⟩,⟨(R u48 Z2045 48),Z5508,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z6680,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z4038,(R Z7539 u82 82),(R u10 (R Z483 u9 9) 10)⟩,⟨(R u32 Z1522 32),Z4900,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u107 Z2236 107),Z5813,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3103 u116 116),Z6843,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z747,Z4226,(R (R (R Z7635 u21 21) u85 85) u89 89),Z747⟩,⟨(R u96 Z1657 96),Z5110,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),(R Z6110 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3317,(R Z7075 u77 77),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3559,(R (R Z7336 u21 21) u85 85),Z141⟩,⟨(R u119 Z1192 119),Z4480,(R Z7756 u116 116),(R u119 Z1192 119)⟩,⟨Z1954,Z5318,Z1954,Z1954⟩,⟨Z2647,(R (R (R Z6472 u21 21) u85 85) u116 116),Z2647,Z2647⟩⟩,⟨⟨Z305,Z3849,(R Z7454 u77 77),Z305⟩,⟨Z1405,Z4696,Z1405,Z1405⟩,⟨(R (R (R Z2105 u9 9) u33 33) u43 43),Z5629,(R (R (R Z2105 u9 9) u33 33) u43 43),(R (R (R Z2105 u9 9) u33 33) u43 43)⟩,⟨Z2946,(R Z6737 u89 89),Z2946,Z2946⟩⟩,⟨⟨(R Z559 u67 67),Z4084,(R (R Z7568 u21 21) u85 85),(R Z559 u67 67)⟩,⟨(R u96 Z1560 96),Z4957,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z5866,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3147,(R (R Z6920 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4274,(R (R Z7653 u21 21) u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1752,Z5141,Z1752,Z1752⟩,⟨(R u112 (R u107 Z2428 107) 112),Z6158,(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,⟨Z3355,Z7100,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z180,Z3620,Z7357,Z180⟩,⟨(R u96 Z1229 96),Z4526,(R Z7820 u116 116),(R u96 Z1229 96)⟩,⟨Z1973,Z5410,Z1973,Z1973⟩,⟨Z2763,Z6534,Z2763,Z2763⟩⟩,⟨⟨(R Z349 u67 67),Z3875,(R Z7499 u82 82),(R Z349 u67 67)⟩,⟨(R u32 Z1431 32),Z4751,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2153,Z5692,Z2153,Z2153⟩,⟨Z2990,(R (R Z6795 u82 82) u89 89),Z2990,Z2990⟩⟩,⟨⟨Z627,Z4132,(R Z7586 u89 89),Z627⟩,⟨(R u96 Z1601 96),Z5059,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2313,Z5958,Z2313,Z2313⟩,⟨Z3190,(R Z6960 u89 89),Z3190,Z3190⟩⟩,⟨⟨(R Z984 u115 115),Z4320,(R (R Z7672 u21 21) u85 85),(R Z984 u115 115)⟩,⟨Z1819,Z5184,Z1819,Z1819⟩,⟨(R u48 Z2462 48),(R Z6324 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3418,(R Z7123 u89 89),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3454,(R Z7161 u116 116),(R u65 Z31 65)⟩,⟨(R Z1036 u82 82),Z4386,(R Z7702 u89 89),(R Z1036 u82 82)⟩,⟨(R Z1870 u116 116),Z5242,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2508 113),(R Z6400 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3697,(R (R Z7410 u77 77) u82 82),(R u65 Z221 65)⟩,⟨(R u10 Z1317 10),Z4586,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u119 Z2020 119),Z5456,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2815 119),(R Z6608 u116 116),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z403,Z4002,(R Z7522 u82 82),Z403⟩,⟨(R Z1488 u21 21),Z4812,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u107 Z2224 107),Z5749,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3047 u115 115),(R (R Z6822 u21 21) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z723 u74 74),Z4198,Z7615,(R Z723 u74 74)⟩,⟨(R u96 Z1645 96),Z5089,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2350 48),(R Z6048 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u119 Z3254 119),Z6994,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3515,Z7322,(R u65 Z68 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4444,(R Z7725 u89 89),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1923,Z5283,Z1923,Z1923⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R Z6454 u21 21) u85 85),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z289,Z3764,(R (R (R Z7433 u21 21) u77 77) u85 85),Z289⟩,⟨Z1374,Z4642,Z1374,Z1374⟩,⟨(R u112 Z2058 112),Z5597,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2866,(R Z6717 u82 82),Z2866,Z2866⟩⟩,⟨⟨Z518,Z4054,(R Z7545 u82 82),Z518⟩,⟨(R u32 Z1532 32),Z4910,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u107 Z2240 107),Z5820,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3109,(R Z6863 u116 116),Z3109,Z3109⟩⟩,⟨⟨Z768,Z4238,(R (R (R Z7640 u21 21) u85 85) u89 89),Z768⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5119,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2388 112),(R (R Z6121 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,(R Z7082 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z150,Z3572,(R (R Z7341 u21 21) u85 85),Z150⟩,⟨Z1201,Z4494,Z7766,Z1201⟩,⟨Z1958,Z5342,Z1958,Z1958⟩,⟨(R u113 Z2713 113),(R (R Z6482 u21 21) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z318,Z3860,(R Z7460 u77 77),Z318⟩,⟨(R Z1409 u89 89),Z4706,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u107 Z2110 107),Z5634,(R u107 Z2110 107),(R u107 Z2110 107)⟩,⟨Z2965,(R Z6765 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z599,Z4096,(R (R (R Z7572 u21 21) u85 85) u116 116),Z599⟩,⟨(R u32 Z1573 32),Z4988,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2285 112),Z5871,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3156,(R Z6939 u77 77),Z3156,Z3156⟩⟩,⟨⟨Z894,Z4282,(R (R Z7658 u21 21) u85 85),Z894⟩,⟨Z1759,Z5146,Z1759,Z1759⟩,⟨(R u112 (R u107 Z2432 107) 112),(R (R Z6246 u21 21) u85 85),(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,⟨Z3380,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z184,Z3639,(R Z7364 u116 116),Z184⟩,⟨(R u96 Z1238 96),Z4542,(R Z7834 u116 116),(R u96 Z1238 96)⟩,⟨Z1977,Z5420,Z1977,Z1977⟩,⟨Z2771,(R Z6546 u116 116),Z2771,Z2771⟩⟩,⟨⟨Z354,Z3879,(R (R (R Z7503 u21 21) u82 82) u85 85),Z354⟩,⟨(R u96 Z1445 96),Z4757,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2165,Z5707,Z2165,Z2165⟩,⟨Z2994,(R (R Z6800 u82 82) u116 116),Z2994,Z2994⟩⟩,⟨⟨Z634,Z4142,Z7590,Z634⟩,⟨(R u96 Z1605 96),Z5063,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2319,(R (R Z5982 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3201,Z6966,Z3201,Z3201⟩⟩,⟨⟨Z989,Z4332,(R (R (R Z7677 u21 21) u85 85) u116 116),Z989⟩,⟨Z1828,Z5192,Z1828,Z1828⟩,⟨(R u112 Z2472 112),(R Z6348 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3425,Z7130,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3462,(R (R (R Z7295 u21 21) u77 77) u85 85),(R u1 Z36 1)⟩,⟨(R Z1040 u116 116),Z4404,(R Z7707 u89 89),(R Z1040 u116 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5258,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2516 113),(R (R Z6404 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z256,Z3704,(R Z7416 u77 77),Z256⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4602,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2025,Z5473,Z2025,Z2025⟩,⟨(R u119 Z2823 119),(R Z6632 u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4014,(R Z7526 u82 82),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4833,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u107 Z2228 107),Z5781,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3078,(R Z6829 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z737,Z4210,(R Z7620 u116 116),Z737⟩,⟨(R u96 Z1649 96),Z5095,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),(R Z6058 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7010 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3534,Z7327,(R u1 Z91 1)⟩,⟨(R Z1147 u82 82),Z4458,(R Z7732 u89 89),(R Z1147 u82 82)⟩,⟨Z1930,Z5303,Z1930,Z1930⟩,⟨(R u51 Z2633 51),(R (R Z6460 u21 21) u85 85),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z294,Z3827,(R (R Z7441 u77 77) u89 89),Z294⟩,⟨Z1380,Z4656,Z1380,Z1380⟩,⟨(R u112 Z2067 112),Z5601,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2892 u116 116),Z6721,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R (R Z536 u9 9) u43 43),Z4066,(R Z7551 u82 82),(R (R Z536 u9 9) u43 43)⟩,⟨(R u96 Z1546 96),Z4925,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2254 48),Z5835,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6887 u82 82),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z774 u77 77),Z4254,(R (R Z7644 u21 21) u85 85),(R Z774 u77 77)⟩,⟨Z1725,Z5125,Z1725,Z1725⟩,⟨Z2401,Z6130,Z2401,Z2401⟩,⟨Z3331,(R Z7086 u82 82),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z160,Z3591,(R Z7346 u89 89),Z160⟩,⟨(R u32 Z1210 32),Z4506,Z7775,(R u32 Z1210 32)⟩,⟨Z1963,Z5371,Z1963,Z1963⟩,⟨Z2734,(R (R Z6488 u21 21) u85 85),Z2734,Z2734⟩⟩,⟨⟨Z326,Z3864,(R (R Z7474 u77 77) u116 116),Z326⟩,⟨(R u32 Z1414 32),Z4718,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u107 Z2125 107),Z5645,(R u107 Z2125 107),(R u107 Z2125 107)⟩,⟨Z2978,Z6770,Z2978,Z2978⟩⟩,⟨⟨(R Z613 u74 74),Z4114,(R (R Z7577 u21 21) u85 85),(R Z613 u74 74)⟩,⟨(R u32 Z1577 32),Z5007,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2304,(R Z5895 u77 77),Z2304,Z2304⟩,⟨Z3164,(R (R (R Z6947 u21 21) u82 82) u85 85),Z3164,Z3164⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4296,(R (R Z7662 u21 21) u85 85),(R (R Z908 u17 17) u50 50)⟩,⟨Z1763,Z5157,Z1763,Z1763⟩,⟨(R u112 Z2436 112),(R (R Z6294 u77 77) u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3393,(R (R Z7111 u21 21) u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3660,Z7380,(R Z188 u67 67)⟩,⟨(R u96 Z1245 96),Z4556,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2001 u55 55),Z5432,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2775,Z6558,Z2775,Z2775⟩⟩,⟨⟨Z374,Z3883,(R (R (R Z7507 u21 21) u82 82) u85 85),Z374⟩,⟨(R u96 Z1452 96),Z4767,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2176,Z5720,Z2176,Z2176⟩,⟨Z2998,(R Z6807 u89 89),Z2998,Z2998⟩⟩,⟨⟨(R Z643 u9 9),Z4154,Z7596,(R Z643 u9 9)⟩,⟨Z1624,Z5068,Z1624,Z1624⟩,⟨Z2332,Z5996,Z2332,Z2332⟩,⟨Z3206,(R (R Z6974 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z993,Z4342,(R (R Z7685 u21 21) u85 85),Z993⟩,⟨Z1845,Z5213,Z1845,Z1845⟩,⟨(R u112 Z2476 112),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3433,Z7135,Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38329 ok38329)
