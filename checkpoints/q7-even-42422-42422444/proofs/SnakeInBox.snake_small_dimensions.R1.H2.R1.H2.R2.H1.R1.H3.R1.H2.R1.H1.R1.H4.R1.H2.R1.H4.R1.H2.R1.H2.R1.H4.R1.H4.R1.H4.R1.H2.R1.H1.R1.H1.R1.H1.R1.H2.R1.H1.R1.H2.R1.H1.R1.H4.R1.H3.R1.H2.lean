import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s43393 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 878288798419763216) (lf 1106053) (lf 1106053)) (node (lf 1035923583082487942) (lf 9298140892434703007788) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1044949476249747592) (lf 747686058359308302) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66528037642281) (lf 9076545758776975998988) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 86321394720901) (lf 7896134284241535614992) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288703017) (lf 9372080995515052818484) (lf 3288703017) (lf 3288703017)) (node (lf 16174948553) (lf 1157562553523453978) (lf 16174948553) (lf 16174948553)) (node (lf 68177573347380) (lf 8560235084195285319694) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 46182978224149) (lf 8043537106642709839900) (lf 46182978224149) (lf 46182978224149)) (node (lf 12416639145) (lf 9150666034429723279432) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 1157552661676752978) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979451) (lf 9002758790178584969242) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 846764701413228684) (lf 9371873817837565493278) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564861) (lf 9372081032898448162936) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 7453232278088559411208) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 8560199086184591867974) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 918844288233209928) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 8855355985369596788782) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167996941) (lf 1125977980355747854) (lf 5167996941) (lf 5167996941)) (node (lf 136904835670185) (lf 9224317869750525509644) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2080514063) (lf 8855139800492854706200) (lf 2080514063) (lf 2080514063)) (node (lf 8855234388183685070992) (lf 8855419040162426601526) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 133605361344659) (lf 891803990382395425) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298262528114529304756) (lf 747687700647411732) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 963857191877623942) (lf 9371765730346996776988) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 16845873339) (lf 9298140910026889052236) (lf 16845873339) (lf 16845873339)) (node (lf 16711884953) (lf 630578715964833800) (lf 16711884953) (lf 16711884953)) (node (lf 8389615733) (lf 9076743924857162055706) (lf 8389615733) (lf 8389615733))) (node (node (lf 12819095695) (lf 7379517376979811090472) (lf 12819095695) (lf 12819095695)) (node (lf 1630403) (lf 725164211529007112) (lf 1630403) (lf 1630403)) (node (lf 14967038159) (lf 9002956938666584981512) (lf 14967038159) (lf 14967038159)) (node (lf 3522857) (lf 9076897073632771997770) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110512261111943) (lf 7379382255796850196496) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560081976655523119240) (lf 9298239972726016966702) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302214727) (lf 115459526115348) (lf 5302214727) (lf 5302214727)) (node (lf 8523751471) (lf 7305604285601620901902) (lf 8523751471) (lf 8523751471))) (node (node (lf 113811198828687) (lf 7379481339386699038744) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702591025317) (lf 9150512904345811009594) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 1125991177113255974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805995245751) (lf 945864778902454292) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 32437673631771) (lf 9150566931048665137180) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 9371927887421373104206) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 7748272096877392019464) (lf 122610245066955) (lf 122610245066955)) (node (lf 8523833407) (lf 9002902910864219226148) (lf 8523833407) (lf 8523833407))) (node (node (lf 2953117733) (lf 8855355982071061905448) (lf 2953117733) (lf 2953117733)) (node (lf 118211393167559) (lf 1125988426656464904) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 693631310173995020) (lf 2105567) (lf 2105567)) (lf 3424597))) (node (node (node (lf 7379454317793767399556) (lf 7822176171160722800656) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12684992653) (lf 9298077846437966217268) (lf 12684992653) (lf 12684992653)) (node (lf 5436465229) (lf 891801247240732698) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011328954544) (lf 7453232281387094294542) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 97316511015049) (lf 6641539521041959993372) (lf 97316511015049) (lf 97316511015049)) (node (lf 16577405111) (lf 9372026955618059157562) (lf 16577405111) (lf 16577405111)) (node (lf 119311441748167) (lf 945866983227408458) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 1126027458379579412) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120409073868947) (lf 7379508364282998194206) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341855) (lf 9298140915524447191126) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 7305604282303086018568) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 7748524314949199642662) (lf 2105585) (lf 2105585))) (node (node (lf 1026919682631049348) (lf 9372026945722454507560) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259986953) (lf 1157540562351046668) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892547) (lf 9002704739286475030540) (lf 1892547) (lf 1892547)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 981891931351760920) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 9372080991117006307372) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 909805195020738574) (lf 1663051) (lf 1663051)) (node (lf 65978214719528) (lf 8560181039900245147660) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 112710479126669) (lf 9371873810140984098832) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703081) (lf 8855337975369133785142) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 1157533966891794468) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 9076842997451894620174) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429659283) (lf 6862972507520915324956) (lf 14429659283) (lf 14429659283)) (node (lf 12416622745) (lf 9372081006510169096264) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 1157560358258262098) (lf 8120901705) (lf 8120901705)) (node (lf 69277555056698) (lf 7748524308352129875994) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 990895282853224588) (lf 9150666011339979096094) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105535) (lf 141300800765985) (lf 2105535) (lf 2105535)) (node (lf 6376087631) (lf 9224119709167897591816) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 8560235114981610897478) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 1135020368882270286) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 7896134300734210031662) (lf 101716168335497) (lf 101716168335497)) (node (lf 630797) (lf 141297579147284) (lf 630797) (lf 630797)) (node (lf 9150634525732254580904) (lf 693632409685622798) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43432789811215) (lf 6346391613663047041048) (lf 43432789811215) (lf 43432789811215)) (node (lf 475188) (lf 9298239977124063477814) (lf 475188) (lf 475188)) (node (lf 8929206032956583854226) (lf 909818394999078950) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827109511223) (lf 1044925280483049492) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386419810438) (lf 8043618171436002656284) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 1126004373065261210) (lf 9372026965513663807564) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626206978123) (lf 7305541231908302716936) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389566525) (lf 9224416956638909235226) (lf 8389566525) (lf 8389566525))) (node (node (lf 270367) (lf 9371765736944066543656) (lf 270367) (lf 270367)) (node (lf 5637767240) (lf 1157533965012746248) (lf 5637767240) (lf 5637767240)) (node (lf 14966972575) (lf 9224470989938833129480) (lf 14966972575) (lf 14966972575)) (node (lf 3359031) (lf 9076843034835289964626) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92919001325701) (lf 5829873768000938803216) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550791341) (lf 9372080992216517935150) (lf 12550791341) (lf 12550791341)) (node (lf 5302181903) (lf 141302814277652) (lf 5302181903) (lf 5302181903)) (node (lf 8456634414) (lf 9002704740385986658318) (lf 8456634414) (lf 8456634414))) (node (node (lf 927837191354318991) (lf 9371765728147973521432) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134153036562613) (lf 8855392020763685584954) (lf 134153036562613) (lf 134153036562613)) (node (lf 120960776315090) (lf 909835985037639750) (lf 120960776315090) (lf 120960776315090)) (node (lf 135805189939383) (lf 1126008766681628692) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 50031738724379) (lf 9298239962830412316700) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 9298276019115222040654) (lf 16980091061) (lf 16980091061)) (node (lf 122610245001371) (lf 693629111150739464) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578889919) (lf 8560199067492894195748) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 95119098552453) (lf 8043708250025619996712) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007083520135) (lf 141296639574028) (lf 127007083520135) (lf 127007083520135)) (node (lf 2105565) (lf 909804095509004300) (lf 2105565) (lf 2105565)) (lf 3539287))) (node (node (node (lf 221199) (lf 8855220860888101011472) (lf 221199) (lf 221199)) (node (lf 3154436111) (lf 9150512901047276126260) (lf 3154436111) (lf 3154436111)) (node (lf 7583965261) (lf 909811795781828634) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 9076545759876487626766) (lf 16846348531) (lf 16846348531))) (node (node (lf 6493974569610265067656) (lf 7526983236581629083676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16577388711) (lf 9150503904843137646664) (lf 16577388711) (lf 16577388711)) (node (lf 14564384967) (lf 1044946172882255946) (lf 14564384967) (lf 14564384967)) (node (lf 136905775456473) (lf 6125057707475405668378) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 981886983818403986) (lf 8855274911780210950174) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325179) (lf 9372026971011221946454) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 9002704737087451774984) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 7748542329347709157414) (lf 3514795) (lf 3514795))) (node (node (lf 3087335463) (lf 7822230229749414133804) (lf 3087335463) (lf 3087335463)) (node (lf 7047028745) (lf 1098966829160628236) (lf 7047028745) (lf 7047028745)) (node (lf 15638241445) (lf 7305649320498383061004) (lf 15638241445) (lf 15638241445)) (lf 3539321)))) (node (node (node (node (lf 11074084997) (lf 981891931620196380) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 7896026214343152943150) (lf 57727112241161) (lf 57727112241161)) (node (lf 49483258363979) (lf 945844441963970574) (lf 49483258363979) (lf 49483258363979)) (node (lf 136904835915945) (lf 7748542315054057996300) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552835717) (lf 9372080975723843518480) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702673) (lf 9371864823832450269238) (lf 11879702673) (lf 11879702673)) (node (lf 6040502355) (lf 1157536165915082788) (lf 6040502355) (lf 6040502355)) (node (lf 136905641074869) (lf 747682203089190932) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14429905049) (lf 7379508363183486566428) (lf 14429905049) (lf 14429905049)) (node (lf 16711622809) (lf 9298086866831360507980) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 1157560359734657128) (lf 14564384969) (lf 14564384969)) (node (lf 140204578660539) (lf 9224263834251578359834) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52231030431771) (lf 9372080983420424912926) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105533) (lf 725156514947497992) (lf 2105533) (lf 2105533)) (node (lf 8523604055) (lf 9002902895471056437256) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 9003056051943247773766) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 1080983770423492698) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289445) (lf 9298086850338686091310) (lf 128104984289445) (lf 128104984289445)) (node (lf 990906280989769868) (lf 141298384551956) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389533741) (lf 909805195020632078) (lf 8389533741) (lf 8389533741))) (node (node (lf 5301985295) (lf 7526983234382605828120) (lf 5301985295) (lf 5301985295)) (node (lf 7852204085) (lf 8043681238323460374586) (lf 7852204085) (lf 7852204085)) (node (lf 64327403610195) (lf 945847189870624806) (lf 64327403610195) (lf 64327403610195)) (node (lf 69277286588470) (lf 891803990382395412) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 84628054252200188107194376) (lf 9371783744745506291740) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 8043744299713359953998) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694811) (lf 9002641686692668473352) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975676) (lf 7453232293481722200100) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319071) (lf 8855274917277769089064) (lf 1319071) (lf 1319071)) (node (lf 688204) (lf 945844441561317384) (lf 688204) (lf 688204)) (node (lf 761937) (lf 6124958620587021942796) (lf 761937) (lf 761937)) (lf 3408193))) (node (node (node (lf 110511187435657) (lf 7379409277394614468624) (lf 110511187435657) (lf 110511187435657)) (node (lf 1523886) (lf 9371765743541136310324) (lf 1523886) (lf 1523886)) (node (lf 122609439695047) (lf 135250735710228) (lf 122609439695047) (lf 122609439695047)) (node (lf 925801) (lf 7305649321597894688782) (lf 925801) (lf 925801))) (node (node (lf 26939175854093) (lf 8043681219631762702360) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 9298122885732774887482) (lf 1499191) (lf 1499191)) (node (lf 134155184308437) (lf 1044943976006484038) (lf 134155184308437) (lf 134155184308437)) (node (lf 9150697582724241866934) (lf 1107996566926999572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 405355854314045467) (lf 7379454321087469649950) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 4228341815) (lf 9298140914424935563348) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855771) (lf 909801896485748744) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 8560235096289913225252) (lf 2105473) (lf 2105473))) (node (node (lf 125905424130181) (lf 9371873823335123632168) (lf 125905424130181) (lf 125905424130181)) (node (lf 7896134315035445444742) (lf 1157516373094875148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1777825) (lf 1107962482066096140) (lf 1777825) (lf 1777825)) (lf 3440993))) (node (node (node (lf 1155085) (lf 9371783738148436525072) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 9298113875234985246772) (lf 12819226791) (lf 12819226791)) (node (lf 4132435506966810918928) (lf 1044923634571608090) (lf 4132435506966810918928) (lf 4132435506966810918928)) (node (lf 2007157) (lf 8560181040999756775438) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 8855148809891132719132) (lf 1269907) (lf 1269907)) (node (lf 3825655833) (lf 9150512912042392404040) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 1157559258209747018) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238713) (lf 8560027925209495666714) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537051025429) (lf 7600959365160463040542) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819226783) (lf 9298239996915272777818) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 7305649318299359805448) (lf 8389369885) (lf 8389369885)) (node (lf 3522827) (lf 9224281855247157641254) (lf 3522827) (lf 3522827))) (node (node (lf 96218610196615) (lf 8043699245025388494892) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455614601) (lf 1125988426924900364) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 9002749775282748817420) (lf 15638257863) (lf 15638257863)) (lf 3441021)))) (node (node (node (node (lf 1122439) (lf 963877534855512118) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582280) (lf 9371783754641110941742) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119860593516738) (lf 1098966829294845966) (lf 119860593516738) (lf 119860593516738)) (node (lf 128108474212521) (lf 9224281840953506480140) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918828891648401540) (lf 7526974227183351070744) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686381) (lf 9150512902146787754038) (lf 16174686381) (lf 16174686381)) (node (lf 120410819158163) (lf 1157559255659610148) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513108) (lf 1044919782924828692) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429708423) (lf 9297969746852769595420) (lf 14429708423) (lf 14429708423)) (node (lf 8254890043) (lf 9371900864724097204300) (lf 8254890043) (lf 8254890043)) (node (lf 16711885013) (lf 1157560360539963508) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663316666) (lf 9076707896060143026202) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 86441664369572614550798350) (lf 8855220874082240544808) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 639585922534457352) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 9002920909869565952008) (lf 14967070935) (lf 14967070935)) (node (lf 3522847) (lf 9076743951245441122378) (lf 3522847) (lf 3522847)))) (node (node (node (lf 39585103151113) (lf 1144046259834699888) (lf 39585103151113) (lf 39585103151113)) (node (lf 128104984289417) (lf 9150548926545760272430) (lf 128104984289417) (lf 128104984289417)) (node (lf 120960239378572) (lf 111061479538708) (lf 120960239378572) (lf 120960239378572)) (node (lf 8322416684) (lf 1107963581577723918) (lf 8322416684) (lf 8322416684))) (node (node (lf 96217938927759) (lf 6420223625954293252120) (lf 96217938927759) (lf 96217938927759)) (node (lf 7852171301) (lf 8855355991966666555450) (lf 7852171301) (lf 7852171301)) (node (lf 5704933397) (lf 1098969579348983846) (lf 5704933397) (lf 5704933397)) (node (lf 140204444672215) (lf 1098969576328445972) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119309428007049) (lf 8855355975473992138780) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107757) (lf 9371909873022863589454) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 6051171642093026263048) (lf 138003542139091) (lf 138003542139091)) (node (lf 2089087) (lf 9224119724561060380708) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 7896107275837910876200) (lf 1351717) (lf 1351717)) (node (lf 47284235075655) (lf 1098966828892192776) (lf 47284235075655) (lf 47284235075655)) (node (lf 106390194915959185433296928) (lf 8559928838321111941132) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3547567))) (node (node (node (lf 7379382255801213173892) (lf 7895918111459421437968) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686309) (lf 8855337974269622157364) (lf 11879686309) (lf 11879686309)) (node (lf 999913480378728646) (lf 738678859909857306) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 7584161841) (lf 9002749776382260445198) (lf 7584161841) (lf 7584161841))) (node (node (lf 82209907429036952849072136) (lf 9298113859841822457880) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7986405415) (lf 9298140900131284402234) (lf 7986405415) (lf 7986405415)) (node (lf 65427317907539) (lf 1157560357452955718) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393833) (lf 1108000964973576212) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120407060603027) (lf 7822203200455068467230) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309023) (lf 9298276022413756923988) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 1107960283042840584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 9076843009546522525732) (lf 1056881) (lf 1056881))) (node (node (lf 810742502202318980) (lf 8855419032465845207080) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1646665) (lf 909815644810723340) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 7305604284502109274124) (lf 1892581) (lf 1892581)) (lf 3539297))) (node (node (node (lf 24740957921293) (lf 8043681215233716191248) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780697969049742) (lf 9298239976024551850036) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448465) (lf 1107974029354909722) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 8560199055398266290190) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46731190542357) (lf 6641584557038233780252) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 9150548940839411433544) (lf 3825541145) (lf 3825541145)) (node (lf 16577650887) (lf 1157560357721391178) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302006923448) (lf 7305658335394219212826) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85837127663781805736280076) (lf 9298077834343338311710) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516153) (lf 9372081016405773746266) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 9002749773083725561864) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 9003056034351061729318) (lf 3457297) (lf 3457297))) (node (node (lf 127005875364007) (lf 7896134299634698403884) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035209) (lf 141296773791758) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 7453232280287582666764) (lf 15503777959) (lf 15503777959)) (lf 3383707))))) (node (node (node (node (node (lf 1204357) (lf 878287699444989976) (lf 1204357) (lf 1204357)) (node (lf 1035927981128999046) (lf 9150666019036560490540) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1044953874296258696) (lf 1157516373229092878) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129453998121) (lf 9224119711366920847372) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95117487743109) (lf 8043708236831480463376) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 8043618185729653817398) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 747687708901818404) (lf 14027399313) (lf 14027399313)) (node (lf 136905641320629) (lf 9002956941965119864846) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46182978256917) (lf 8855193845887406506012) (lf 46182978256917) (lf 46182978256917)) (node (lf 12416639129) (lf 9298239987019668127816) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 1098993765584617505) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 9076545766473557393434) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 990879889489084556) (lf 8855419026968287068190) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564857) (lf 141296773898254) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 7748380183268449107976) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 9002920943954426413126) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 981894683016511560) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 9150503890549486485550) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996941) (lf 1125988427059118094) (lf 5167996941) (lf 5167996941)) (node (lf 9150666052579048063176) (lf 9003056020057410568204) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3154255887) (lf 9297861658262689251352) (lf 3154255887) (lf 3154255887)) (node (lf 3959873589) (lf 9150566945342316298294) (lf 3959873589) (lf 3959873589)) (node (lf 8929206034056162730178) (lf 891803996489564198) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040562678857908) (lf 891802890870751252) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 963870386419859602) (lf 7379535384781250838556) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 12819325083) (lf 9371927886321861476428) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 5682227753418909384712) (lf 1794139) (lf 1794139)) (node (lf 8389615709) (lf 9224317877447106904090) (lf 8389615709) (lf 8389615709))) (node (node (lf 14966579343) (lf 8043600163634562908200) (lf 14966579343) (lf 14966579343)) (node (lf 1663171) (lf 738678858701897736) (lf 1663171) (lf 1663171)) (node (lf 17114587351) (lf 9076743914961557405704) (lf 17114587351) (lf 17114587351)) (node (lf 3391797) (lf 9224471026222716846154) (lf 3391797) (lf 3391797)))) (node (node (node (lf 84122371432581) (lf 7526956208386795044880) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118005452542083208) (lf 9372026949020989390894) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 43435743043599) (lf 115457378631700) (lf 43435743043599) (lf 43435743043599)) (node (lf 7583948847) (lf 7453178238191565750286) (lf 7583948847) (lf 7583948847))) (node (node (lf 783713206245908614) (lf 7822203197156533583896) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702859460773) (lf 9298086856935755857978) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771155) (lf 1157562554328760358) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310323415) (lf 1044943972181000212) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 50029859676187) (lf 9298140883638609985564) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 9150666037728258162766) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356819) (lf 8559928836122088685576) (lf 138003676356819) (lf 138003676356819)) (node (lf 8523800671) (lf 9076689887159191650340) (lf 8523800671) (lf 8523800671))) (node (node (lf 3489988645) (lf 9298077839840896450600) (lf 3489988645) (lf 3489988645)) (node (lf 127007486189767) (lf 1157562552315494408) (lf 127007486189767) (lf 127007486189767)) (node (lf 1826977) (lf 738667307118788620) (lf 1826977) (lf 1826977)) (lf 3359063))) (node (node (node (lf 122893) (lf 6715398548333900709904) (lf 122893) (lf 122893)) (node (lf 846773498580074636) (lf 9371864822732938641460) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465225) (lf 1157533966220705818) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 7748380186566983991310) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 6715326497336932417564) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819292327) (lf 9372062984415078187066) (lf 12819292327) (lf 12819292327)) (node (lf 135804250415315) (lf 945866981079924810) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 1108019656671526932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 837756402579759250) (lf 8043591150937750011934) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325111) (lf 9371927891819419615318) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 7453178234893030866952) (lf 6241869909) (lf 6241869909)) (node (lf 3416479) (lf 8560181054193896308774) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 9298275998224501112872) (lf 1368103) (lf 1368103)) (node (lf 5436416009) (lf 1044923633632083980) (lf 5436416009) (lf 5436416009)) (node (lf 1990851) (lf 9076491715581447454732) (lf 1990851) (lf 1990851)) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 878288799225069596) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 7379508373079091216430) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 909815644944941070) (lf 50033081294923) (lf 50033081294923)) (node (lf 61579698176040) (lf 9002902897670079692812) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 112711552868493) (lf 9371927853336512643088) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 9150485880549023481910) (lf 7583703057) (lf 7583703057)) (node (lf 49483795300435) (lf 909817289648668705) (lf 49483795300435) (lf 49483795300435)) (node (lf 139104933028053) (lf 9224416950041839468558) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282224793) (lf 7379481341585722294300) (lf 12282224793) (lf 12282224793)) (node (lf 16711622837) (lf 7822347340931912024140) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 1157562557281550418) (lf 5973286937) (lf 5973286937)) (node (lf 68177976049722) (lf 8560181047596826542106) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1302559) (lf 9298239963929923944478) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 141302814277665) (lf 1548473) (lf 1548473)) (node (lf 8523604059) (lf 7453376393276635529224) (lf 8523604059) (lf 8523604059)) (node (lf 3440925) (lf 9002956972751445442630) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 1144027568137027662) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 8043708253324154880046) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724082829) (lf 90170758299668) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579047833768) (lf 738668406630416398) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43433863553039) (lf 6641539518842936737816) (lf 43433863553039) (lf 43433863553039)) (node (lf 475190) (lf 9372026953419035902006) (lf 475190) (lf 475190)) (node (lf 8929206034056095482002) (lf 1157536166049300518) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440148023) (lf 1098968476816801812) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1253401) (lf 8855274910680699322396) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 9298276018015710412876) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195859) (lf 7453115184498247565320) (lf 67626341195859) (lf 67626341195859)) (node (lf 114852675792889672658288700) (lf 9076897047244492931098) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270365) (lf 7379535391378320605224) (lf 270365) (lf 270365)) (node (lf 5637767240) (lf 909801896485855240) (lf 5637767240) (lf 5637767240)) (node (lf 17114587295) (lf 639588114242846732) (lf 17114587295) (lf 17114587295)) (lf 3424567))) (node (node (node (lf 110511187370117) (lf 6862891436130552741904) (lf 110511187370117) (lf 110511187370117)) (node (lf 12483674284) (lf 7527091336166825705524) (lf 12483674284) (lf 12483674284)) (node (lf 114912858300615) (lf 134148203487252) (lf 114912858300615) (lf 114912858300615)) (node (lf 7516831790) (lf 9076491716680959082510) (lf 7516831790) (lf 7516831790))) (node (node (lf 927837191354310790) (lf 8043618169236979400728) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 134152768102564) (lf 9371900854828492554298) (lf 134152768102564) (lf 134152768102564)) (node (lf 1098999269854716114) (lf 1157536168196784198) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372063017957968363734) (lf 945866977925742612) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3959676955) (lf 9372026939125384740892) (lf 3959676955) (lf 3959676955)) (node (lf 12684992669) (lf 9372062995410194464846) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356763) (lf 738665108095533064) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445881521099733975230) (lf 9002920925262728740900) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905692598437) (lf 8855364989270316662824) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023109831) (lf 725164211797442572) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810593) (lf 945832893064839180) (lf 1810593) (lf 1810593)) (lf 3391835))) (node (node (node (lf 614415) (lf 9371729694952907980816) (lf 614415) (lf 614415)) (node (lf 4228243471) (lf 9298086853637220974644) (lf 4228243471) (lf 4228243471)) (node (lf 7583965257) (lf 1157536165243994138) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 9224119712466432475150) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674638256168252850316) (lf 7822131141761518780444) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107989974287311014) (lf 9298077857433082495048) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16577667287) (lf 1157552661139882058) (lf 16577667287) (lf 16577667287)) (node (lf 136905775456441) (lf 7305649328194964455450) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 981886983952621714) (lf 9150422816960100646942) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819292335) (lf 9372062999808240975958) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 9076491713382424199176) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 8560199068592405823526) (lf 3547567) (lf 3547567))) (node (node (lf 3624206375) (lf 9371765739143089799212) (lf 3624206375) (lf 3624206375)) (node (lf 57729796874249) (lf 1157559254048997388) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 7453223273088327909388) (lf 16443547813) (lf 16443547813)) (lf 3375485)))) (node (node (node (node (lf 11074117765) (lf 900827138461597726) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 9150404811357684154414) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416455883) (lf 1157540562485264398) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608430249) (lf 8560199054298754662412) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552966797) (lf 5829873772398985314328) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686383) (lf 7896134305132256542774) (lf 16174686383) (lf 16174686383)) (node (lf 120410953392339) (lf 945846092506480676) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461525) (lf 891797393312530452) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282224787) (lf 7527082315773431414812) (lf 12282224787) (lf 12282224787)) (node (lf 9150418326558640242840) (lf 8855392030659290234956) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885015) (lf 1126027460996972648) (lf 16711885015) (lf 16711885015)) (node (lf 138005018534075) (lf 7748542322750639390746) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10551816850933027127310) (lf 7379481348182792060968) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1515697) (lf 1157502079175065608) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 9076689871766028861448) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 9224471024023693590598) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926082057) (lf 1144034165206794330) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 9371873826633658515502) (lf 101716168319113) (lf 101716168319113)) (node (lf 114362968260748) (lf 108862456250388) (lf 114362968260748) (lf 114362968260748)) (node (lf 7583932461) (lf 945833992576466958) (lf 7583932461) (lf 7583932461))) (node (node (lf 43433863667727) (lf 8043492068447412797464) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074917) (lf 8855337977568157040698) (lf 4094074917) (lf 4094074917)) (node (lf 6241820755) (lf 1157540564095877158) (lf 6241820755) (lf 6241820755)) (node (lf 65978684325942) (lf 909818389160312852) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 12416393353) (lf 7527172387765978988572) (lf 12416393353) (lf 12416393353)) (node (lf 4094074909) (lf 8855401038958056620110) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 9076428662987640897544) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345000124) (lf 7748380198661611896868) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319069) (lf 9150422822457658785832) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 1157540562082611208) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 7305550241306580729868) (lf 729169) (lf 729169)) (lf 3440961))) (node (node (node (lf 110512261177481) (lf 7526983229984559317008) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 7822257255745224917044) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 141303753916436) (lf 113813078204559) (lf 113813078204559)) (node (lf 925777) (lf 7453223274187839537166) (lf 925777) (lf 925777))) (node (node (lf 44531361898509) (lf 9298059816646293913624) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655847) (lf 9371909862027747311674) (lf 3825655847) (lf 3825655847)) (node (lf 1761367) (lf 1157552660871446598) (lf 1761367) (lf 1761367)) (node (lf 9372063017957162926262) (lf 1126010965704917012) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 87421711769747) (lf 6715398556030482104350) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 9150666041026793046100) (lf 4228341791) (lf 4228341791)) (node (lf 138003407790235) (lf 945830694041583624) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056895) (lf 9002956954059747770404) (lf 1056895) (lf 1056895))) (node (node (lf 99517413499013) (lf 8855401018067335692328) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 891789696731193356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105553) (lf 1125976880844013580) (lf 2105553) (lf 2105553)) (lf 3473761))) (node (node (node (lf 1946296333) (lf 7527172381168909221904) (lf 1946296333) (lf 1946296333)) (node (lf 11745419407) (lf 8855419039062914973748) (lf 11745419407) (lf 11745419407)) (node (lf 14027448525) (lf 1157552657918656538) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 9002902898769591320590) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1728659) (lf 9150296715071022415900) (lf 1728659) (lf 1728659)) (node (lf 8120639543) (lf 9298086864632337252424) (lf 8120639543) (lf 8120639543)) (node (lf 14430134471) (lf 1107996566926999585) (lf 14430134471) (lf 14430134471)) (node (lf 136905641107641) (lf 9002749782979330211866) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237069845) (lf 8043681222930297585694) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325167) (lf 9372026973210245202010) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 7453223270889304653832) (lf 14832853205) (lf 14832853205)) (node (lf 3375377) (lf 8560235097389424853030) (lf 3375377) (lf 3375377))) (node (node (lf 127005338443943) (lf 9150503889449974857772) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906183) (lf 1157562552583929868) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 9076536751577721241612) (lf 15638257831) (lf 15638257831)) (lf 3506557)))) (node (node (node (node (lf 11208302727) (lf 981891933365026870) (lf 11208302727) (lf 11208302727)) (node (lf 89464347826477860678565896) (lf 7600959373956556062766) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679437) (lf 1157559254183215118) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 8560235083095773691916) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828892453732493) (lf 7600761203478323494936) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879653521) (lf 9371900852629469298742) (lf 11879653521) (lf 11879653521)) (node (lf 133605361377491) (lf 1157560355171254308) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513076) (lf 1098962979258581012) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429905055) (lf 9371756723147742019612) (lf 14429905055) (lf 14429905055)) (node (lf 8254906427) (lf 8855401037858544992332) (lf 8254906427) (lf 8254906427)) (node (lf 14564368537) (lf 1157562559563251828) (lf 14564368537) (lf 14564368537)) (node (lf 1135045111048782010) (lf 9224281848650087874586) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10551960982613844549646) (lf 9371729708147047514152) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105521) (lf 1157503178686709768) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 9076707886164538376200) (lf 14967070927) (lf 14967070927)) (node (lf 3424553) (lf 9224317903835385970762) (lf 3424553) (lf 3424553)))) (node (node (node (lf 84122371432583) (lf 1144052856904466556) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521160329) (lf 9371909855430677545006) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 111059332055060) (lf 1695823) (lf 1695823)) (node (lf 7516815404) (lf 1125977980355641358) (lf 7516815404) (lf 7516815404))) (node (node (lf 113810124972175) (lf 6641584554839210524696) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852171285) (lf 9371864826031473524794) (lf 7852171285) (lf 7852171285)) (node (lf 64327135158293) (lf 1157559255793827878) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672183) (lf 1107976775717404692) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972878685320454280) (lf 9371864809538799108124) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107741) (lf 8855419053356566134862) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 6124958618387998687240) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523833463) (lf 7453376408669798318116) (lf 8523833463) (lf 8523833463))) (node (node (lf 29140078370853) (lf 8043681228427855724584) (lf 29140078370853) (lf 29140078370853)) (node (lf 5235081287) (lf 1157559253780561928) (lf 5235081287) (lf 5235081287)) (node (lf 1827037) (lf 9002650696090946486284) (lf 1827037) (lf 1827037)) (lf 3457353))) (node (node (node (lf 7379454313395251101828) (lf 8855148803294062952464) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686285) (lf 7822338320538517733428) (lf 11879686285) (lf 11879686285)) (node (lf 8191291231262545068174) (lf 1157515274522755098) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663492304) (lf 9076536752677232869390) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 82209907429036952849055752) (lf 9298239960631389061144) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11437512784544570728486) (lf 9371927876426256826426) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65426781003847) (lf 1126008769299300422) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393817) (lf 1126015363751493652) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 120409073885339) (lf 8855220868584682405918) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341879) (lf 9372062998708729348180) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029609626) (lf 1125974681820758024) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105599) (lf 9224416962136467374116) (lf 2105599) (lf 2105599))) (node (node (lf 1026919682631073957) (lf 9150566937645734903848) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5436416071) (lf 909804099200434188) (lf 5436416071) (lf 5436416071)) (node (lf 1990885) (lf 7453178237092054122508) (lf 1990885) (lf 1990885)) (lf 3482023))) (node (node (node (lf 42333143965709) (lf 9371846788543219826704) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719405) (lf 9372026952319524274228) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 1157560354500165658) (lf 14027432137) (lf 14027432137)) (node (lf 68177774944340) (lf 9002920913168100835342) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 46732801155093) (lf 6862945485923151052828) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639529) (lf 9371909869724328706120) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 1126010968322555978) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854496202495295672) (lf 7453232287984164061210) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85837127663781805736230924) (lf 7896134291938117009438) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516145) (lf 9298276037806919712880) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 9076536749378697986056) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 9224416963235979001894) (lf 3490065) (lf 3490065))) (node (node (lf 127005338427527) (lf 8855392013067104190508) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668906121) (lf 725164211931660302) (lf 128107668906121) (lf 128107668906121)) (node (lf 1108013067185733798) (lf 7748380185467472363532) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3441023))))) (node (node (node (node (node (lf 1597573) (lf 918841536568459288) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 9372026947921477763116) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262142083443769480) (lf 891801246435426318) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 7453376395475658784780) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112709673787525) (lf 8855364976076177129488) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583703085) (lf 9297996782744185028662) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 1157516374705487908) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576213) (lf 9076743918260092289038) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671562899) (lf 6862963500321660567580) (lf 10671562899) (lf 10671562899)) (node (lf 16711622839) (lf 9372026963314640552008) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 1098993768604794962) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 9224119719063502241818) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 990895282853224602) (lf 9298140884738121613342) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564849) (lf 10805583892) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 8560036922513145774088) (lf 16980353181) (lf 16980353181)) (node (lf 3522841) (lf 9076707920249398837318) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1368199) (lf 954875284275494988) (lf 1368199) (lf 1368199)) (node (lf 97318121824393) (lf 9298077843139431333934) (lf 97318121824393) (lf 97318121824393)) (node (lf 663629) (lf 1157562552718147598) (lf 663629) (lf 663629)) (node (lf 9150666052579048063144) (lf 9224416948942327840780) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5301739535) (lf 9371648634557661675544) (lf 5301739535) (lf 5301739535)) (node (lf 3892756532) (lf 9298140897932261146678) (lf 3892756532) (lf 3892756532)) (node (lf 8043744303020015894674) (lf 891803994342080550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 909817289648668692) (lf 2023543) (lf 2023543))) (node (node (lf 963870386017157254) (lf 7527109337371195686940) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 16845889723) (lf 9150666036628746534988) (lf 16845889723) (lf 16845889723)) (node (lf 67626206978131) (lf 6051162634893771505672) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615677) (lf 9003056027753991962650) (lf 8389615677) (lf 8389615677))) (node (node (lf 8191210140627843104910) (lf 8855256902879259574312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1728707) (lf 747686057956655112) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 9224317867551502254088) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 9224480033421971603530) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92918464454789) (lf 8855121781696298680336) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560118009301034123400) (lf 9298276001523035996206) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302214671) (lf 141301337702420) (lf 5302214671) (lf 5302214671)) (node (lf 8523472943) (lf 7748326143371455447054) (lf 8523472943) (lf 8523472943))) (node (node (lf 927828394321764486) (lf 7379508360984463310872) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 103366442524836) (lf 9371873833230728282170) (lf 103366442524836) (lf 103366442524836)) (node (lf 134705007206611) (lf 909835981346619425) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310323383) (lf 1098987168514752532) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3959660571) (lf 9371927859933582409756) (lf 3959660571) (lf 3959660571)) (node (lf 12685058221) (lf 9298239990318203011150) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 9002650693891923230728) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800639) (lf 9224263839749136498724) (lf 8523800639) (lf 8523800639))) (node (node (lf 3490021413) (lf 9371864816135868874792) (lf 3490021413) (lf 3490021413)) (node (lf 113812943986823) (lf 725157614727577612) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810649) (lf 747674506507747340) (lf 1810649) (lf 1810649)) (lf 3424599))) (node (node (node (lf 221197) (lf 7379481334988652527632) (lf 221197) (lf 221197)) (node (lf 1433647) (lf 7822347327737772490804) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 909811792090505242) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 8560036925811680657422) (lf 16846332147) (lf 16846332147))) (node (node (lf 97316510998665) (lf 6862900449926877265948) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802505322663) (lf 9372080998813587701818) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384979) (lf 1157540566511796298) (lf 14564384979) (lf 14564384979)) (node (lf 136905775554777) (lf 1126034055449444372) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 981871590655615122) (lf 9371765731446508404766) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325103) (lf 9150666042126304673878) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 7748326140072920563720) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 9002902911963730853926) (lf 3449251) (lf 3449251))) (node (node (lf 30239724216359) (lf 9372062974519473537064) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047159881) (lf 1157552656979132428) (lf 7047159881) (lf 7047159881)) (node (lf 133056343867586) (lf 9224065668171392303116) (lf 133056343867586) (lf 133056343867586)) (lf 3473785)))) (node (node (node (node (lf 106662426886276) (lf 878304192388087836) (lf 106662426886276) (lf 106662426886276)) (node (lf 26940786663433) (lf 7600869301964008489006) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231115) (lf 909805198712061966) (lf 5302231115) (lf 5302231115)) (node (lf 65977744687144) (lf 9076689873965052117004) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 95118293049477) (lf 9298239956233342550032) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 9371846809433940754486) (lf 11879702701) (lf 11879702701)) (node (lf 5772050515) (lf 909817295487451172) (lf 5772050515) (lf 5772050515)) (node (lf 139104933028021) (lf 9076897040647423164430) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429708441) (lf 8855220867485170778140) (lf 14429708441) (lf 14429708441)) (node (lf 12416524441) (lf 8855365009061525962828) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 1099005860212703265) (lf 8120901657) (lf 8120901657)) (node (lf 69277487677498) (lf 9002902905366661087258) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 34636696870927) (lf 9372026940224896368670) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 141303619682337) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 7748524298456525225992) (lf 6376087583) (lf 6376087583)) (node (lf 3473693) (lf 9076743949046417866822) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666230281) (lf 1080980471888609364) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402121) (lf 8855364992568851546158) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793849485) (lf 141298250317844) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052578913616040) (lf 747675606019375118) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3154370575) (lf 6862900447727854010392) (lf 3154370575) (lf 3154370575)) (node (lf 1482805) (lf 9372062982216054931510) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 945847186716147745) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 1107975676205760532) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330573028833030774804) (lf 9150422815860589019164) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094124077) (lf 9372062994310682837068) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694859) (lf 7748263089678137262088) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 9224470999834437779482) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270361) (lf 7600896320263237877800) (lf 270361) (lf 270361)) (node (lf 622664) (lf 909801900177178632) (lf 622664) (lf 622664)) (node (lf 778329) (lf 5682236762817187397644) (lf 778329) (lf 778329)) (lf 3522871))) (node (node (node (lf 110512261111941) (lf 7379400270195359711248) (lf 110512261111941) (lf 110512261111941)) (node (lf 1425580) (lf 8855256909476329340980) (lf 1425580) (lf 1425580)) (node (lf 114912858300559) (lf 134151224066068) (lf 114912858300559) (lf 114912858300559)) (node (lf 8456355886) (lf 9224065669270903930894) (lf 8456355886) (lf 8456355886))) (node (node (lf 1187857) (lf 7600959361861928157208) (lf 1187857) (lf 1187857)) (node (lf 134153036538020) (lf 8043744288718243676218) (lf 134153036538020) (lf 134153036538020)) (node (lf 134154915848402) (lf 945864784204152902) (lf 134154915848402) (lf 134154915848402)) (node (lf 9372063017957968363702) (lf 1044946171204288532) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 50031738740763) (lf 9298275991627431346204) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 9372081009808703979598) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855819) (lf 747672307484491784) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153061709118423230) (lf 9076707901557701165092) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 99517145063557) (lf 9150512894450206359592) (lf 99517145063557) (lf 99517145063557)) (node (lf 127007486173319) (lf 1157509776025010188) (lf 127007486173319) (lf 127007486173319)) (node (lf 1777873) (lf 1044912086343385100) (lf 1777873) (lf 1777873)) (lf 3375457))) (node (node (node (lf 614427) (lf 9371765723749927010320) (lf 614427) (lf 614427)) (node (lf 11879702695) (lf 8855392017465150701620) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 945844442769276954) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 7453376396575170412558) (lf 16846315731) (lf 16846315731))) (node (node (lf 7674638256168252850312) (lf 7895918118056491204636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655861) (lf 9371864833728054919240) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 1098989367538040865) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775325369) (lf 7453223280784909303834) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1286173) (lf 9297996769550045495326) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 9372081014206750490710) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 9224065665972369047560) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 9002920926362240368678) (lf 3383707) (lf 3383707))) (node (node (lf 3624255527) (lf 8043618180232095678508) (lf 3624255527) (lf 3624255527)) (node (lf 99135754527527676485877768) (lf 1107974028415385612) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 134155989721252) (lf 7748371178268217606156) (lf 134155989721252) (lf 134155989721252)) (lf 3391869)))) (node (node (node (node (lf 90169349832837) (lf 954870333990141982) (lf 90169349832837) (lf 90169349832837)) (node (lf 57727112224777) (lf 8043618181331607306286) (lf 57727112224777) (lf 57727112224777)) (node (lf 113263389532354) (lf 1044923633766301710) (lf 113263389532354) (lf 113263389532354)) (node (lf 136904835899593) (lf 9002920912068589207564) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 774704907479523460) (lf 6862891440528599253016) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879686313) (lf 8043708257722201391158) (lf 11879686313) (lf 11879686313)) (node (lf 118211795902611) (lf 1157540563961659428) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664461493) (lf 909811792090447892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429708435) (lf 7822230220953321111580) (lf 14429708435) (lf 14429708435)) (node (lf 1531963) (lf 9150539935839179931724) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 1157562558757945448) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663513306) (lf 8560199061995336056858) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 10551960966121102983182) (lf 7600842277067709333544) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1515681) (lf 639585916092006408) (lf 1515681) (lf 1515681)) (node (lf 8523604047) (lf 7748542312855034740744) (lf 8523604047) (lf 8523604047)) (node (lf 3440927) (lf 8560235117180634153034) (lf 3440927) (lf 3440927)))) (node (node (node (lf 21991843299337) (lf 1117024662070427760) (lf 21991843299337) (lf 21991843299337)) (node (lf 128105521160357) (lf 9298113871936450363438) (lf 128105521160357) (lf 128105521160357)) (node (lf 990906280989769868) (lf 141300532297748) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389238829) (lf 1044913185855012878) (lf 8389238829) (lf 8389238829))) (node (node (lf 96216999387271) (lf 9150296712871999160344) (lf 96216999387271) (lf 96216999387271)) (node (lf 7852236853) (lf 9150485882748046737466) (lf 7852236853) (lf 7852236853)) (node (lf 64327672045651) (lf 1044926383820439590) (lf 64327672045651) (lf 64327672045651)) (node (lf 69277219209270) (lf 945847186716147732) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 14563877001) (lf 8043681221830785957916) (lf 14563877001) (lf 14563877001)) (node (lf 8389107765) (lf 9150548944137946316878) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357895706) (lf 639585915219591176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606779068) (lf 9002758795676143108132) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319065) (lf 7600959370658021179432) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 1044923633363648520) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056857) (lf 7453124193896525578252) (lf 1056857) (lf 1056857)) (lf 3506497))) (node (node (node (lf 110512261243017) (lf 7600770206279531741200) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009381) (lf 8043618184630142189620) (lf 4094009381) (lf 4094009381)) (node (lf 122609439694991) (lf 137449758998548) (lf 122609439694991) (lf 122609439694991)) (node (lf 925745) (lf 7748371179367729233934) (lf 925745) (lf 925745))) (node (node (lf 26939175854089) (lf 9371846792941266337816) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228309031) (lf 8855419042361449857082) (lf 4228309031) (lf 4228309031)) (node (lf 48934106587207) (lf 1157559257941311558) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372058511608756486326) (lf 1044950569250865172) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 102815008792731) (lf 7379481342685233922078) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 9298239993616737894484) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675210) (lf 1044909887320129544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 9076743930354720194596) (lf 1056893) (lf 1056893))) (node (node (lf 125906229502117) (lf 9150548923247225389096) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 891801246301208588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1712289) (lf 6051225687487578062860) (lf 1712289) (lf 1712289)) (lf 3490145))) (node (node (node (lf 5167521805) (lf 7600959357463881646096) (lf 5167521805) (lf 5167521805)) (node (lf 12819226767) (lf 9150566944242804670516) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 1098966830100152346) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 9224263827654508593166) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161240211) (lf 9297870667660967264284) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 9371873840927309676616) (lf 3825639449) (lf 3825639449)) (node (lf 16577650899) (lf 1107996569813041226) (lf 16577650899) (lf 16577650899)) (node (lf 136904835801273) (lf 9076536759274302636058) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537051025421) (lf 8043699237328807100446) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 9298276025712291807322) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 7748371176069194350600) (lf 14832853197) (lf 14832853197)) (node (lf 3408145) (lf 9002956955159259398182) (lf 3408145) (lf 3408145))) (node (node (lf 127005875314855) (lf 9298077842039919706156) (lf 127005875314855) (lf 127005875314855)) (node (lf 119310502125705) (lf 78067540328462) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 9224110704167666089996) (lf 16577781959) (lf 16577781959)) (lf 3539325)))) (node (node (node (node (lf 13355786375) (lf 1144021519950659638) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824421) (lf 8855337970971087274030) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448843) (lf 1107974028549603342) (lf 5436448843) (lf 5436448843)) (node (lf 136905372803241) (lf 9002956940865608237068) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918828892453707908) (lf 7895909108658213191704) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686377) (lf 8855401025763917086774) (lf 16174686377) (lf 16174686377)) (node (lf 120410953375891) (lf 1125990077601628196) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298276040563618382004) (lf 1107970178647539732) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14429905031) (lf 6863008536317934354460) (lf 14429905031) (lf 14429905031)) (node (lf 8254873627) (lf 9298122895628379537484) (lf 8254873627) (lf 8254873627)) (node (lf 16711885001) (lf 1157562559697469558) (lf 16711885001) (lf 16711885001)) (node (lf 1144052310303523002) (lf 8560235090792355086362) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10671579279) (lf 7379508369780556333096) (lf 10671579279) (lf 10671579279)) (node (lf 2105505) (lf 88519813005320) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 9224281838754483224584) (lf 17114587355) (lf 17114587355)) (node (lf 3457321) (lf 9076843030437243453514) (lf 3457321) (lf 3457321)))) (node (node (node (lf 92918464454791) (lf 5756068777307456864272) (lf 92918464454791) (lf 92918464454791)) (node (lf 6789194545579406164104) (lf 9371927869829187059758) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465227) (lf 141300800765972) (lf 5436465227) (lf 5436465227)) (node (lf 8322121772) (lf 6051225688587089690638) (lf 8322121772) (lf 8322121772))) (node (node (lf 113811198713999) (lf 7527028270378879615000) (lf 113811198713999) (lf 113811198713999)) (node (lf 64324987297813) (lf 7896134307331279798330) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385237) (lf 1107976778603741222) (lf 5973385237) (lf 5973385237)) (node (lf 136905775308983) (lf 1125991174495322132) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1269787) (lf 8043735265026314502172) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 9150566958536455831630) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 7305550239107557474312) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243728959) (lf 7748524313849688014884) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 28590255439909) (lf 8855337967672552390696) (lf 28590255439909) (lf 28590255439909)) (node (lf 5771952199) (lf 1107974028146950152) (lf 5771952199) (lf 5771952199)) (node (lf 1827033) (lf 9076437672385918910476) (lf 1827033) (lf 1827033)) (lf 3490121))) (node (node (node (lf 7379454317793297612932) (lf 6420223621556246741008) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12684992677) (lf 8855355988668131672116) (lf 12684992677) (lf 12684992677)) (node (lf 999913480378728590) (lf 747686059164614682) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140753663492272) (lf 9224110705267177717774) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 79724190736521) (lf 9372026936926361485336) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639143) (lf 9150666026733141884986) (lf 12416639143) (lf 12416639143)) (node (lf 12618104422856315822162) (lf 1157562556476244038) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 113643749955258445950812216) (lf 1099005860212703252) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102815008776339) (lf 9371729702649489375262) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228243487) (lf 9372081013107238862932) (lf 4228243487) (lf 4228243487)) (node (lf 9224362949183415074970) (lf 6051225685288554807304) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105597) (lf 9076897052742051069988) (lf 2105597) (lf 2105597))) (node (node (lf 1026915284316102788) (lf 9371927866530652176424) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7047028807) (lf 1157536164304470028) (lf 7047028807) (lf 7047028807)) (node (lf 1876163) (lf 7748326142271943819276) (lf 1876163) (lf 1876163)) (lf 3375481))) (node (node (node (lf 42334217707533) (lf 9298077826646756917264) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 9298276004821570879540) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 1125984577425514522) (lf 16174948557) (lf 16174948557)) (node (lf 68177774944308) (lf 9076707889463073259534) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 46732801187861) (lf 7379454319987958022172) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639513) (lf 8855419050058031251528) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 1157562556744679498) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 7748380193164053757978) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 8855364983772758523934) (lf 103914386186381) (lf 103914386186381)) (node (lf 499769) (lf 9372063014101892137072) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 9224110701968642834440) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 9224471006431507546150) (lf 3522833) (lf 3522833))) (node (node (lf 819750800968704134) (lf 9298113870836938735660) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1044953874766045382) (lf 1157509776159227918) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908841) (lf 8560036924712169029644) (lf 1908841) (lf 1908841)) (lf 3506559))))) (node (node (node (node (node (lf 1204359) (lf 927848735823216664) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 9298276000423524368428) (lf 1384489) (lf 1384489)) (node (lf 1044953874766045320) (lf 1157533965415399438) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 65978214719560) (lf 7748524300655548481548) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 95118293082253) (lf 9150512881256066826256) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670225) (lf 8043681236124437119030) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 891802896977936420) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 9224317870850037137422) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282175635) (lf 8043555121041219354652) (lf 12282175635) (lf 12282175635)) (node (lf 12416622761) (lf 9372062992111659581512) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 1157559258746617938) (lf 5973385241) (lf 5973385241)) (node (lf 69277555056730) (lf 7453376403172240179226) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 8117414157133615939724) (lf 9371927861033094037534) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564833) (lf 88521021857818) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 9002758780282980319240) (lf 6376087639) (lf 6376087639)) (node (lf 3375389) (lf 9224281872839343685702) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1630343) (lf 981897981551394894) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 9371864819434403758126) (lf 128104984289447) (lf 128104984289447)) (node (lf 761933) (lf 88521021014036) (lf 761933) (lf 761933)) (node (lf 8855486620552901755048) (lf 9076897039547911536652) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 25840603766799) (lf 6198817661073102192664) (lf 25840603766799) (lf 25840603766799)) (node (lf 442420) (lf 9150666024534118629430) (lf 442420) (lf 442420)) (node (lf 8929188018558074372242) (lf 1157533967026012198) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827109511255) (lf 945846087204503572) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963870386419859590) (lf 7822257242551085383708) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 16845856923) (lf 9298239989218691383372) (lf 16845856923) (lf 16845856923)) (node (lf 51133398278171) (lf 6124949611188743929864) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389566557) (lf 9076843004048964386842) (lf 8389566557) (lf 8389566557))) (node (node (lf 1318945) (lf 9150404808059149271080) (lf 1318945) (lf 1318945)) (node (lf 5704884297) (lf 891801246032773128) (lf 5704884297) (lf 5704884297)) (node (lf 17114587343) (lf 9003056017858387312648) (lf 17114587343) (lf 17114587343)) (node (lf 3506485) (lf 9003056058540317540434) (lf 3506485) (lf 3506485)))) (node (node (node (lf 110510650499205) (lf 9297843639466133225488) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118009301034107016) (lf 9372062977818008420398) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6375989319) (lf 127554154201108) (lf 6375989319) (lf 6375989319)) (node (lf 8456634446) (lf 8559982882616152113166) (lf 8456634446) (lf 8456634446))) (node (node (lf 927837190414786694) (lf 9297969744653746339864) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1098981675520925860) (lf 8043735281518988918842) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716114) (lf 909835987185123398) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310192311) (lf 1107994367903711252) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6107144219) (lf 9150666010240467468316) (lf 6107144219) (lf 6107144219)) (node (lf 12685058205) (lf 9372026966613175435342) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356811) (lf 9224011622776840503304) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634616894) (lf 7748542328248197529636) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517413531813) (lf 7896134297435675148328) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 88520081440780) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810641) (lf 891789696731086860) (lf 1810641) (lf 1810641)) (lf 3490135))) (node (node (node (lf 614413) (lf 7822203192758487072784) (lf 614413) (lf 614413)) (node (lf 3288719399) (lf 8855364995867386429492) (lf 3288719399) (lf 3288719399)) (node (lf 5436448841) (lf 909815645750247450) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 9002758783581515202574) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697043081) (lf 7379409283991684235292) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577454263) (lf 8855355999663247949896) (lf 16577454263) (lf 16577454263)) (node (lf 135804250415303) (lf 1044946171204288545) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 1126035154961088532) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 981886983952629915) (lf 8043618172535514284062) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 9298239994716249522262) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 8559982879317617229832) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 9224263840848648126502) (lf 3482023) (lf 3482023))) (node (node (lf 29689901285415) (lf 9372080988917983051816) (lf 29689901285415) (lf 29689901285415)) (node (lf 5973286921) (lf 1098955282677243916) (lf 5973286921) (lf 5973286921)) (node (lf 16443580645) (lf 6125057699778824273932) (lf 16443580645) (lf 16443580645)) (lf 3506553)))) (node (node (node (node (lf 9463472261) (lf 900827138327379996) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 7600878309163263246382) (lf 31338833174537) (lf 31338833174537)) (node (lf 6107537483) (lf 1157536164438687758) (lf 6107537483) (lf 6107537483)) (node (lf 136904835915977) (lf 9224263826554996965388) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112710479093893) (lf 9372026932528314974224) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702697) (lf 8855355989767643299894) (lf 11879702697) (lf 11879702697)) (node (lf 6040485971) (lf 909817293339967524) (lf 6040485971) (lf 6040485971)) (node (lf 136905641205973) (lf 738675003700232212) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429659271) (lf 6862999529118679597084) (lf 14429659271) (lf 14429659271)) (node (lf 16711622825) (lf 9150512914241415659596) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 1157559260223012968) (lf 14564384981) (lf 14564384981)) (node (lf 139105067032763) (lf 9076689881661633511450) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 52228882915343) (lf 9298275992726942973982) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 141304022384673) (lf 1548449) (lf 1548449)) (node (lf 6376054863) (lf 8560181037701221892104) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 9224317901636362715206) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852274697) (lf 1135023667417153620) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121808009) (lf 9150512897748741242926) (lf 97318121808009) (lf 97318121808009)) (node (lf 120960239378634) (lf 91270269943828) (lf 120960239378634) (lf 120960239378634)) (node (lf 8389533773) (lf 891790796242714638) (lf 8389533773) (lf 8389533773))) (node (node (lf 5301854223) (lf 7379409281792660979736) (lf 5301854223) (lf 5301854223)) (node (lf 3825639461) (lf 9372080996614564446262) (lf 3825639461) (lf 3825639461)) (node (lf 5973385299) (lf 945847192018108454) (lf 5973385299) (lf 5973385299)) (node (lf 69277286588502) (lf 1125990074983677972) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 10330573028833030774792) (lf 9297996768450533867548) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124061) (lf 9372081008709192351820) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 8559919828922833928200) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245757) (lf 7305658340891777351716) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270353) (lf 8043618178033072422952) (lf 270353) (lf 270353)) (node (lf 688200) (lf 1157536164036034568) (lf 688200) (lf 688200)) (node (lf 761945) (lf 6051171644292049518604) (lf 761945) (lf 761945)) (lf 3375425))) (node (node (node (lf 92919001391241) (lf 8043483056850111528976) (lf 92919001391241) (lf 92919001391241)) (node (lf 1523884) (lf 9297978767246163886132) (lf 1523884) (lf 1523884)) (node (lf 114912858267791) (lf 141303619682324) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 6125057700878335901710) (lf 1974385) (lf 1974385))) (node (node (lf 9346855575561) (lf 7822320290746845429784) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675520925860) (lf 8855401027962940342330) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134155184283858) (lf 1157540566243360838) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372063017957968232630) (lf 1098989367538040852) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 6107389979) (lf 9372080982320913285148) (lf 6107389979) (lf 6107389979)) (node (lf 16980091037) (lf 9150566961834990714964) (lf 16980091037) (lf 16980091037)) (node (lf 120410684874907) (lf 891787497707831304) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061708849987774) (lf 9224281854147646013476) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 125906229469349) (lf 9298086847040151207976) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093634) (lf 747686058225090572) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105561) (lf 1098955282677137420) (lf 2105561) (lf 2105561)) (lf 3408225))) (node (node (node (lf 1197998184555724812) (lf 8043618164838932889616) (lf 1197998184555724812) (lf 1197998184555724812)) (node (lf 11879702671) (lf 9150539922645040398388) (lf 11879702671) (lf 11879702671)) (node (lf 7583965201) (lf 1157540563290570778) (lf 7583965201) (lf 7583965201)) (node (lf 1126035163149394130) (lf 7748524301755060109326) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 7674638256168252833928) (lf 8043492070646436053020) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655849) (lf 8855365006862502707272) (lf 3825655849) (lf 3825655849)) (node (lf 14967038163) (lf 1098989370558283850) (lf 14967038163) (lf 14967038163)) (node (lf 136905641238745) (lf 7748371185964799000602) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15944730714125) (lf 9371783745845017919518) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 9150666044325327929434) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 6125057697579801018376) (lf 6241820701) (lf 6241820701)) (node (lf 3358987) (lf 9076707902657212792870) (lf 3358987) (lf 3358987))) (node (node (lf 100617059377319) (lf 7600977387255553949740) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035271) (lf 1157560353560641548) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 8560027917512914272268) (lf 16577798375) (lf 16577798375)) (lf 3416479)))) (node (node (node (node (lf 9597689991) (lf 954870335466537012) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 9297996778346138517550) (lf 57727649128457) (lf 57727649128457)) (node (lf 119860459299010) (lf 1157552657113350158) (lf 119860459299010) (lf 119860459299010)) (node (lf 136904835899561) (lf 9076707888363561631756) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918820095555379332) (lf 7379400274593406222360) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879686289) (lf 8855364996966898057270) (lf 11879686289) (lf 11879686289)) (node (lf 133605361361107) (lf 1157552658589745188) (lf 133605361361107) (lf 133605361361107)) (node (lf 134705544077493) (lf 945840589646282772) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429905043) (lf 8043591149838238384156) (lf 14429905043) (lf 14429905043)) (node (lf 4094124059) (lf 9298113888429124780108) (lf 4094124059) (lf 4094124059)) (node (lf 14564368585) (lf 1108019659557224564) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663513274) (lf 9002920919765170602010) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 10551960982613844549658) (lf 7822203205952626606120) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105529) (lf 725157614459142152) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 8560199052099731406856) (lf 8523603999) (lf 8523603999)) (node (lf 3490079) (lf 9002956974950468698186) (lf 3490079) (lf 3490079)))) (node (node (node (lf 39585103085577) (lf 1135039060579942512) (lf 39585103085577) (lf 39585103085577)) (node (lf 128104447385737) (lf 8855401021365870575662) (lf 128104447385737) (lf 128104447385737)) (node (lf 120960038027404) (lf 111055640731668) (lf 120960038027404) (lf 120960038027404)) (node (lf 8322416716) (lf 1098956382188765198) (lf 8322416716) (lf 8322416716))) (node (node (lf 113809185431687) (lf 9297870665461944008728) (lf 113809185431687) (lf 113809185431687)) (node (lf 3557072917) (lf 8043699252721969889338) (lf 3557072917) (lf 3557072917)) (node (lf 7852433491) (lf 1157552658723962918) (lf 7852433491) (lf 7852433491)) (node (lf 136905775538391) (lf 1044926379994693652) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14564139161) (lf 8043699236229295472668) (lf 14564139161) (lf 14564139161)) (node (lf 4094009373) (lf 9298122896727891165262) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 5682236760618164142088) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609204125884) (lf 9076545771971115532324) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319057) (lf 7822320299542938452008) (lf 1319057) (lf 1319057)) (node (lf 47284235075655) (lf 1157552656710696968) (lf 47284235075655) (lf 47284235075655)) (node (lf 729121) (lf 7748272099076415275020) (lf 729121) (lf 729121)) (lf 3522881))) (node (node (node (lf 6198790635083801870468) (lf 7822131135164449013776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3020201997) (lf 9297996781644673400884) (lf 3020201997) (lf 3020201997)) (node (lf 122609439662223) (lf 141304022384660) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584161873) (lf 8560027918612425900046) (lf 7584161873) (lf 7584161873))) (node (node (lf 82209907429036952849072140) (lf 9371864807339775852568) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7986470967) (lf 9150566947541339553850) (lf 7986470967) (lf 7986470967)) (node (lf 52232641470535) (lf 1107994370789785670) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 1098993765584617492) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558611) (lf 7600842271570151194654) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309039) (lf 9372026969911710318676) (lf 4228309039) (lf 4228309039)) (node (lf 8191345281055680184474) (lf 1098953083653881864) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056889) (lf 9224317882944665042980) (lf 1056889) (lf 1056889))) (node (node (lf 125905692565637) (lf 9371909852132142661672) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 909804095509110796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445732885817342951584) (lf 6125012663782550487052) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3514795))) (node (node (node (lf 5167620109) (lf 7822320286348798918672) (lf 5167620109) (lf 5167620109)) (node (lf 105015105872015) (lf 9298140896832749518900) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948559) (lf 1157559254988521498) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 7748542316153569624078) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004497941) (lf 9371657643955939688476) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 8855401035659521736776) (lf 8120639541) (lf 8120639541)) (node (lf 16577716439) (lf 1107996567665557578) (lf 16577716439) (lf 16577716439)) (node (lf 9445854497302812229816) (lf 9224110711864247484442) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127537679366701088780) (lf 8855355976573503766558) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516157) (lf 9372063002007264231514) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 8560027915313891016712) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 9224317884044176670758) (lf 3440913) (lf 3440913))) (node (node (lf 127004935774343) (lf 9371864818334892130348) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147913) (lf 88520215658510) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 7305658327697637818380) (lf 16577781927) (lf 16577781927)) (lf 3359103)))) (node (node (node (node (lf 1171591) (lf 981891933633462330) (lf 1171591) (lf 1171591)) (node (lf 101716168335525) (lf 7600977388355065577518) (lf 101716168335525) (lf 101716168335525)) (node (lf 630859) (lf 1157560353694859278) (lf 630859) (lf 630859)) (node (lf 132506789159081) (lf 9076743917160580661260) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171471) (lf 8043483061248158040088) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 9371909859828724056118) (lf 16174686353) (lf 16174686353)) (node (lf 133605092909203) (lf 1157562554194542628) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150688575524852891828) (lf 1125984577425457172) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 819742003801768070) (lf 7527091322972686172188) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 12685107355) (lf 8855419052257054507084) (lf 12685107355) (lf 12685107355)) (node (lf 14564270233) (lf 5239505895649074839560) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 9002956948562189631514) (lf 2072701) (lf 2072701))) (node (node (lf 12819095707) (lf 7822230227550390878248) (lf 12819095707) (lf 12819095707)) (node (lf 9445588753034933305504) (lf 141296371138568) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 8560235080896750436360) (lf 14967070879) (lf 14967070879)) (node (lf 3506473) (lf 9224416983027188301898) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110510650499207) (lf 5829855753602429288464) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560118009301034123428) (lf 9150666020136072118318) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465223) (lf 115454224113684) (lf 5436465223) (lf 5436465223)) (node (lf 8523751503) (lf 6125012664882062114830) (lf 8523751503) (lf 8523751503))) (node (node (lf 113811198697607) (lf 7822176175558769311768) (lf 113811198697607) (lf 113811198697607)) (node (lf 93091568025198314593222676) (lf 8043708259921224646714) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7852433429) (lf 1157560355305472038) (lf 7852433429) (lf 7852433429)) (node (lf 140204310421719) (lf 909835981346619412) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 2080612379) (lf 8855419025868775440412) (lf 2080612379) (lf 2080612379)) (node (lf 12685107373) (lf 9298140911126400680014) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 7453124191697502322696) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523833439) (lf 8560181053094384680996) (lf 8523833439) (lf 8523833439))) (node (node (lf 28590255439909) (lf 9371846801737359360040) (lf 28590255439909) (lf 28590255439909)) (node (lf 5772001351) (lf 1157560353292206088) (lf 5772001351) (lf 5772001351)) (node (lf 1827025) (lf 9224011624975863758860) (lf 1827025) (lf 1827025)) (lf 3539273))) (node (node (node (lf 7379454317793767399558) (lf 7527028265980833103888) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611185293) (lf 9150503893848021368884) (lf 11611185293) (lf 11611185293)) (node (lf 999913480378695822) (lf 1157516374034399258) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140753663295664) (lf 7305658328797149446158) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 97316511015053) (lf 9372080980121890029592) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802102669479) (lf 9298239979323086733370) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856315822150) (lf 945866977925742625) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 113643749955258445145505848) (lf 1108013059601661972) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120409073901723) (lf 6862999530218191224862) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 9150566962934502342742) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956382669815962) (lf 6125012661583527231496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105593) (lf 7453376409769309945894) (lf 2105593) (lf 2105593))) (node (node (lf 1026919682362613892) (lf 9298239969427482083368) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4899528713) (lf 945844441829752844) (lf 4899528713) (lf 4899528713)) (node (lf 1990887) (lf 8559982881516640485388) (lf 1990887) (lf 1990887)) (lf 3408249))) (node (node (node (lf 42334217805837) (lf 9371864802941729341456) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 9372062981116543303732) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 1125988427864424474) (lf 14027432081) (lf 14027432081)) (node (lf 65978550091828) (lf 9224281842053018107918) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 28589181566997) (lf 7822176177757792567324) (lf 28589181566997) (lf 28589181566997)) (node (lf 12416639157) (lf 9150566955237920948296) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 1044950573076250706) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979483) (lf 8560036932408750424090) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 121506572230797) (lf 9150512888952648220702) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788214909369626001440) (lf 9372081028500401651824) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 7305658325498614562824) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 7748542346939895201862) (lf 3408153) (lf 3408153))) (node (node (lf 1035927981531660455) (lf 8855419034664868462636) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 972891882211819656) (lf 738678859104550926) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66528037642313) (lf 9002758782482003574796) (lf 66528037642313) (lf 66528037642313)) (lf 878285499884830736))))))
set_option maxRecDepth 524288 in
private def p43393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17248468439210b01c4045886d035e4212848c2fb05fa26a402a88c8a11f19c4268508d85120a2c4d4805310d9422e2e7839d072e04ea844c62f1521421e09e875b0ebe2ab43b08aab0eba2abc3a885d30b9e17241ce839109a2061433889210dc205bc3f086310c5e1d944f58a910eee10e4045886d0516421623780daa10714cc67250818fde1fb283fc13b119141f62e9839d0736022c07741bd837a325a83dc67520d341a464c47f18fc61fc23c2c76b0f0941e625c8c4ea0ef024c8365075838e0b12839c04d001941c662986d9189141be2e7839d072e006409d506d8b920e741c88188a0d70e441c48499065141a615b8c4ea0bb19b482e506788823372832c19d02c9418e2e985cf001e101a830c0030b920e741c8816520bf02040c4505d8eba1d6c38a85510931416e2799050a0b3009c828505781ea003282ac2bd0389414e14a81c7047941461d083d6a09f11ec1ff504d8b82117a825c3890b8206920abc157001941260d98184a08f16e43a387f70f990d1e1a381b302b20612822c1b306820d8c1cf5043a06a155a820c6650bc940fe28b84ca8cc31d842408660a07b1d84330503b985a30ac1cf50398f620dfa81bc6510c9540d625284a70cda156a819d033015602a44aa503392e2029c50d50318cc61b32367c6cf0bbe1b4a817c5e3001940b63b587d8a0571d943f050298b721e243f787ce8fab06cc2c18093030d1da63b487d50b711fde3fc87f6a04f3d5c2978f4ea04b091401484048f470afc1bf87a30fde1ec2811c5c5080d408631086faa03f22dc33a88b4993b327464f839ea03b05ec15f878b0f4b1f8c3d2501b8cd2179280cc1c7202f0d1416350158be61792809cc2f18620e7a808c5810e6d403e1d18418879f0e841e7500d8fde1e22805c25f0129290e2f585e48f871fe43e14a278ec21d743ad8a49148618bc51350098ba6172400c800d1367003c21c49b18ba60e741cd808b01d526ae3b0875f136626ac2ff89b0949f19ac5275007802e03127fec7610ebe3ff2802c4f3004e04a2801c7610ebe188c800c3d907753ffe33286988317062c0944aa78ec21d7c3018605154d3ff6301860516c93fee079800c9ff3136c1df44998eba1d6c24c87190e2a199433483151f963fe416c8d189ff30b647e78c529f970c541554a078c6227aa486c39707220b22481c20703b9126624c85230ebe1d743ad8fcb0bb2177c38b8315140e3fdc683869b1ff20b6468485ef1a0224341cb839104ca079412682c50ca231bc3b085c9073a0e440e3825f030a31145f0816f1205243663787610b920e741c881e9040e082c1088c95176600440c28c4503ba092412f8be10ca205bc4864ff98bb2177c3ae875f0d360ab41524a978c8a190454b4ff78bbe17643af875d0922123c26984ad0d320aac7fac75f0eb60b4416c86cf1a313fce26984909fe3136c2484fe3803200325a4c6750551281e18a8a071fc529161648a80940f0c542e485c10aae148c3b0875f0eba1d6c1548fef1fe22dec5c086410c7e29145a482490826281c3198b2a9fe319dc2474fef8cf2123a7f1c5df0ebe1d6c7f185f50bde333c68082ab05a21b3c7f6c4d31fcf0f741de4fe39fae34227e5c4991f96199433487131fc6342416c8fe69fd7081c0f54fe98ec21d7c3ad8aad154e18fc54c4fe39fc63f9e1288fe584ca07b27f1c52305b234647f0c4b7091d3f2e24c85230ebe1d743ad8717062a0aac16882d90d9a34243af875d0552123c15684ad0d3a3f2a7eec26903d93f2e25b8d1889331d743ad866d0a9a1c5c18a8499149e3f2c7eb8cf89f9701b47eb8c7a9f83110466c4a4f8ebe1d6c525c4f50d951266336854d0eba1d6c38b8499062a3f84525866d0a9a1d743ad87170932078c18a8fc11f960e5c1c48a4f05d617242e9843507220e740c38fdd18ee33c45f58c4f084605bc48f4fdd857630f40368c28949f19b42a6875d0eb61c5c24c875f149e3f727ecc0fb189d293e1d286c901e629367ea84a6949719b42a6875d0eb61c5c24c85c90ba6078c18a8fc11f9610d41c883a5072e0e247ec82c91fc2292c17586c901e6129a525c7610eba292c526862f149d3f8616882d91fc2314c7e78d189fc319b43af875b1fbb13d43674fd989323f562e785c909a1126618a8fc11f9617641d2875f0eba173c1ce83970d321a6c2498499055a3f547ec8001002204ec7ee82a49fbf05bc0814fdd85a204927ecc5d9062a0774124800d003e174c2e0845d1fba3f6416c82a49fbb1d7c3ad86cf05a20a927edc42307613f5610381c71faa09327ecc5c90ba610d467c8c1f17de11141348423143d3f5613281e89f97174c2e4842f1f953f062ec8fd31faa3f0468c8fd785b20aaa7e0ccf103c61d842e985c107360e5c2fa85ef08b2335411f8fc11a1e110432889ca9fab3f3c7e88c2c9f9717241ce83910026097c7e54fd38ebe1d741cb8391058a1a6a7e8c2b905513f3e15d82a89f9b037400b80c69f97061404e4fc98d5a291a7e3c6ab16953f16648820b19d53f0e011800c9f8332641058d0e9f7f1d7c3ad84f10d953ef62e7839d072e03cc01384f307aa3eee092800d1f73012c09d4fb7803e00327dac017001928363af875d141a28bc33a8a309f672d043208b3a9f6313cc2554faf8c6618d45b84fad87360e5c0f7823e9f57174c2e783c107f9) (q (ReplayFast.packedGroup 6 0x431e010800ca18b0d641bf50c3867605ea855c2f70dc142963b0875b214a17fc85550a58ec21d6c8528b04a18316e406b87670fa542fe85e87cc8ef31e043f187d08ecf1d9c3bc50bd8ff21e423f8c7f10f8142ee0988aab02f542e618e82aaa16f088485450b58ebe1d6c33186cb2167134c24650ad8ebe1d6c85650b18bd61a6a857c75f0eb60e5c1c482eb0cc617d4856c4f90d9542661cd8391012e098a3ddc7bb07d2426284fc7610eba1d6c584862f1609298e3b0875d0eb6298c84f8b7ea15718144f050a98bd6077a84ac9e70bfe4252853c41f19f1429630089bea14700c45db50a18eba1d6c3af8b810ec22dfc2e985cf080e2c242ff802f176d427e3198a08a13b02d405b909b9492190c5a64a638ec21d6c531509987be334a84bc7610ebe18b43ad8b7d11ba27845828605212b00cc5db4a638c5e18d450247758ec21d7c2e985cf07360e5c11e83ff0be6188a343c77514c6179c343909387220e5c7ecc2c521152cb61c8838903de2ca60788aed8652094254dc6751fb1298e3ad875d165e1a1c3af8b2d072e0e44163907b14c527de1cb8391058927163b0875f0be608b431248d78ed61df243fc39b0d0e1d6c3ae8b2f0ec22ca41c8826313ed1dd63af875b165a1d845948775138a18043438c97072e21fa3bac6870ebe1d6c596876116522a6c1cd8397048e1dd457685ff192e21fe1c88c49058a0adc531477587220e6c34382630eb601c4015875f165a1d84594805300aa21fc46b81af051611bc06d850d05fa1dd2343c75b0eba2cbc3b08b2913ee097c343508b8ebe1d742e785c90d361a7433384c8a03b06ac80e46878eb61d8459486510d0d40962e985cf07360e5c0209024963300a41224a9b8eb61d84594875d13ee2cba3f2c5d3073a0e6c02980ee8d0f422c3f2875b0ebe2cb43ae8b2f0b9e1724343867309a22c62513c75d0eb60b6468e893b8e2e1e7619384988d0f1a1c3b0875f0eb62cb44e282fb0c5a42440dc879c8fcb1a1c848875b03721d7c59687610ce2422c4e2862d05f61e763ad875d165e0e442e4839d031224ec19d81ab0b9e0e5c3ce887f0fca00ac54d47e58ec21d6c594846f05121d441cd838904361e6c3b287770f6603641bf809f04d609e4513479d8ec21d6c59482890ebe2cb43a885d3073a0e6c077802b00a2086c46b879d0a1a1d9c3f286e0a1171d6c8458a630eba2cbc3b08b29038e27de31889f6a12317a43b0875f0be6088c312508b8ebe1d7415686870bd21d84845869b0bbe188c1ec82ad0eba1d7c34e83a9895a0ea2845c6870ebe1d6c596875d165e19d4845908f872e0e242f985ef19763464175908d85b206f2845c75f0d0e17a43b090898c46421e1ec83ac8d0f1d7c3ad8b2d0eba2cbc3b08b290c6227dc34385eb03aa343c33a8a628d0f1d6c3ae8b2f0ebe2cb43438d0f0cea1c843398d15210e19b43348d011a220a9c355848ca10f1d743ad8717210b0c5415446878eba1d7c3438699157712b41d846878eba1d7c33386870d3a173c2e484c8955b140437046878cce34043ad8c490d0e12e458c4a9b805a2a6a555c7890fde1dfa54dc13b11ad2a4655d870316452a361cb8391059d29461cd8391001a074c503c00f04c527ae3b0875f0c4a015431147db8ec21d7c6878c99046e18b631685d90c551eee5d483dd176d1a8e3ed87ba8d3b1a8c2ed869c923703ec07c891a9353004c006496581722922490c39b072e08fc12288c980223ed2436c5d30b9210e23d0c76b0f4106f60de8fd512c9125611b81dc837b1d6c3b08aab0eba2abc50381bd0bce1d7c3ae8761092a188c2ef869b0c5a0e5c1c89074837b19c43ad876115561d7c5568495151a17fc284875d155e174c2e486310c5e27ac548843900e2022c049886d1242232417d82f7135229440e381bc92cb1d6c54d85c90ba61d6c3ae8aaf0ec22aac24a8a8d0c5e2a4421c80710ebe2ab42ff8397072218c44f5808b012621b4490896505f60bdc4d4907514a112563ad876115561d745578495211141fe013800ca0fb03c40064a9f8cce179224ac49500561d6c3b08aab0eba2abc2e985cf0b9218c484a89eb20fa21b421c840700e2024c2fe892112ca2a6c54f908f11912a7e24a802b0eb61d7c55685cf073a0e5c286907e91931d743ad8aaf067615c43b08aab08de0a2c0d7875f155a1d441ce88c892cb1d743ad8aaf067615c43b08aab08de0a2c0d7875f155a1d441ce86730a0a232637087df0fc21d8c3b287890eee1f440bc80d70b7204f40c7809f2096259224ac5d30b9e12542fe84070eb61d84555875d155e42243ad876115561d7c55684950c0226a4029886d00aa2324848908d0ba6172421c875b0ec22aac237875f155a14340d68071103b036c3bac7770eca1e0409744958eb61d7c556876115561d74557881d0ba6173c2e486310c5e27ac5489095212610e4038808b012621b449081af051615c419d90850eea1d8c3c4817902f6421c26485010a1a2a7c46484952012422a84ac75b0ebe2ab42e7839d072e0bf4848907ea1271d6c3af8aad153614143ae8aaf0ce61d84555862f152218c44f5875107360e4437087e10eca1ddc8498bb720fa2eec43685e705161a8c34c90850bbe098c0e38624a1271d6c3af8aad153614143ae8aaf0ce61d4437087e10eca1ddc3b08aab0c5e2a4431889eb0ba6) (ReplayFast.packedGroup 6 0x17f437040d18fbe085c3ad875f0ec22df43a885d3073a0e6c06a8b690a02034444780ef0fda013c02889e10c5a0bec5f28c490dbe05bc06940d18eb61d7c3b08b7d01aa2da406882fb021e2782068c75b0ec2034453d80d516d21d6c3b087510fbe1d7c5be85010b9e0e741cb83910276064c008876d059e19c43704193a0de0e5c3ad875f0ec22df428088390ea20e4400687eb059219c436e410f873a0e5c2e7813b20de1d6c3af876116fa14043e7875d16fe15c40d588390ea201540248b0508da16e42c9898d020a003206ac75b0ec21ec43ae8b7f067606ac3af8b7d0ea204340848111021e26340de82f306b20dfc3ad87610f2606ac10b875f16fa174c2e7839d07360e5c09d80d505ae223c02780eb0fda18b404f8c4917ca05bc0c942d78ec21d6c41c828713c2012400640d58ec21d6c0288055111e0a1c4f040d18f621e4c3bf875d0eb61d845bf833b0356085c3af8b7d0ea2174c1ce839b05ee0b5c46e87650b5a14045b4810d022226340de835906fe066c04f80eb111e03543b0875b06f603440cd810d131903563ad87610ebe2df43b28509160a14045b485ad0efe0b5c46e82f70f621e4c3ae8b7f067606ac10b8751021a04444c681bd06b20dfc0cd828701aa278402a8b928fdb013c02890a481a71f3c3c9875d0eb61d845bf85710356085c3af8b7d0ea2174c1ce839b0d5606f4085898d0b2616e40ca809f01a603ac44747eb8eb61d7c3b087eb16f91d963ad875f0ec22df417b875d16fe19d43a887df0dba1b843bf82d711ba173c1ce839702761db43b287eb8212041c5b486ab03791db6025804921491d9683790d685af0bdc0d5850d01ee04b210bc75d0eb61d845bf875f16fa01c486888dd035a143417e821714f61d943f6875b0ec20b5c4c68b4721a223740d688390b920e741c88185027a055c838800d15c21fac0ac83530eda2dcc3c8858d032d41c63ae875b0ec22dfc3af8b7d042e29ec33a83350fda2d1c41c875102ae0034570815916e6159c381872aa06331cc36c8c7a921b41c46274217842e1fb41cb8391121a0b142f5825f03b92a6e0d690ba842f085c1cb8391058a424411081c715353f663af875b20612ea6333869895371d6c3b08a050fda085c5a388390ba6173c2038b050f7617e41e983d515362e6e08b800c95371d743ad876116fe0ce416b898d042e2d1c3af8b7d21a2237417e850d035a1d440de820506b22a6c4478283005e0dfc09787b30f031f8c3c04a9b8ba60e741cd80bd01d91fb63ad876121a223741cd83970722004c0078a9b0fda091c2f38fd895371d743ad876116fe1d7c5be85cf0b920e5c1c88b9a8fdb003c86887610ebe174c2e7909720c60ffc2f885e70c490b5e5a390d10ec21d6c3ae8b7f10721d7c5be839b072e0e4416b8113001a004c00782c514f619d4834908b0bce418c12390968f53132434e42d7842e1d6c3b090d111ba1d7c16b85f70d9a198c335875d0eb61d845bf875f16fa173c2e4839707220b242658a9a85af06f45a3875b0ebe1d845be90d111ba0bf428681ad00e21d745bf88390b920e741cb83910f52003400982c514f60b5c0c28765929615c407b90c3155604b216bc75d0eb61d845bf8391168e20e43d4800d072e004c1628a7b066a1fb4007875f16fa434446e82fd0a1a06b43a885d3073a0e6c0ce80ed111e2ea40968bf9173e1e0416b80d50eca43163d9837e97531d843ad8b4710721ea40068391072e004c1628a7b21a2237407b894b011a023c48dca630d0d1ea63ad875f0ec22df43d486ab022a2da23d4c0f10f51054e2e4839d0722054c0c247ed8ec21d6c1cb839100260b1464d8c53056e29ea3d4c21703c61d6c3af876116fa434446e82fd0a1a1d745bf87510b920e741c8838912360614338894b0dba15c419d87dd0fbe1db43b187a90fda0b6c39583510dfa0ca45704217968e1d843ad88390ebe2df45d4800d01e2085c4c68113022a06f45b486cf0d5631ec65f849920d6347418e8ae0842f1d743ad876116fe0e445d48b471072003407885c9073a06144a5833b21a2237448d86710ebe2df417e850d035a1d441cd8397071243843b1877f0f621f7c09786e10dba00ac2fe86a5048a0bac4f081bd042e4312870c75d0eb61d845bf839117522d1c41c800d01e217241ce818512960cec2b890d111ba246c33880f3035a01c43a885c10f121fb40bc872b02861bf42ac8b7292371d743ad876116fe1d7c5be85cf0b920e741cb839101e603c416484cb030a29ec5ab891b0cea313a5d4c75b0ec2434446e875d16fe1d7c5be85d30b9e17241cd83970722004c007823d212e418c1ff85f10c4a179c5cdc4d1059e2a6e5ab8a9b14f52d1e5a3801f0ba60e741cd801901d92d1e00c875b0ec2223c86888dd004e4384582802f003e2e6c5d487610eb6174c2e0845f08922d1a870c0270b9e174c1ff50df87360e2486ec1f104f1436e0d6813101b643663c087e30eed434683790d90f5b1d843ad875d16fe1d7c5be8751020a4344084810701e226344a58b69037a1b3c28086ab05e60d6463d814116922b8436e906b0fd20b6c3b587aca1b3434c86bc7610eb620e400650d58ff21ea2869c5cf073a0e5c007813aa1a317241ce839101e20612867c1ab02861634814d02902f143363f390cb8fae1e0a851c60321454326669844119d5))) (q (ReplayFast.packedGroup 6 0x36c03c8a51141120e63ae875b072217241ce800f0312253c0d5801100561ec42fe86710ebe2e0406887510736012c02388df11220bf4286828b08de1b843f087e30eee036c03c82631411043e3d885fd0d2e19c43ae875b0ebe2e043a8839d0ba6173c1cb83910276237c087883921160ffc16b828500260b12142c75b0eba237c41d839d0b9e17241c8907d030a253c07c819316b907363af875b0bde1b2a087c75d0eb61d7c5c08671073a0e5c2e7813b11be0bf43d885fd0ea2143437087e70fae1e0c3f087e30f661a5c3b0839b07122c2431686230bbe17bc2f885f30d3608f482981cd14120bac5318b2f0eba1d6c55780d1050a1d7c5c088df0a1a0bf40d6883b0ea20e742e985cf0b820e6c097802f112203bc0768089001a253c079833709f6043c4b281268f631d743ad875f170220ec068839d0b9e17241cb83910f6206140c4891b140a04ec46f8aad161217fc5db802f1122020483e4aad8eba1d6c1ce891b072217243d88189030a20ec831907c940b246c1c885c9073a1ec40c481850eba1d6c41d800f20f9246e00c8a048f63246c00c87b092371d6c3ae891b0f6128163ad875d123741bc46f875d0eb60e742e985cf0736101c8508b0911221eec01180ec8f631d6c3ae87b115021d7c5c0883b01a20e742e985cf07360e5c48d813b080e237c58485ff140a2edc01989e7048e03cc0e6800c92371d6c3ae87b115021d7c5c080d10ba6173c48d85ff0c022c244f383fd009a014c16b8397072241d404a491b8eba1d6c3af8b81155a143417e802b1236253a582c42908722cba570c00f00192ab6015875d0eb6253c0d586710ebe2e0406887510ba6173c46f8ae107fa014402a82d71122279c038828b08de180417d80db140a1dec27987d716da1f9c5564ae18eb61d743d88a810ebe2e0441d80d1161217fc50280f314a2298c8048b2e940b1d743ad85cf0b9213245028b5c923706ac338888f8ea21b843f387d70f0604ba3d8c697055a422a34bc75d0eb620ec2f585e715c21ec4582888f0d2e2a045a38a091236253c7fd875d0eb61d7c5c080d10ba6173c83788df01ee31242ff86011612279c020840692372c143ae875b10760e742e48391010e061444880f5123600325a3c75b0eba223c34b8a810bd6179c3d88b0515c21d7c5c0883b073a174c2e785c907360e5c1c88b6916ae061407a800d003a006c1fe823f168d2da63ae875b0ebe2e042e985cf07360e5c1238407168f279c8528b4696af1ec42f585e7160a094c04a875d0eb6253c447869715021d7c5c080d116ae2c242ff8c97189206ec07b89e7009e237a5abc5eb0bce1d743ad875f17020344029888f13ce1a5c3008a81168f06ec64b486d84a602723d8c7b110d92c163ae875b0ebe2e04068839b072e418c869800f1612237c1239094911f0e441cb85eb0eba1d7c4474ae18bd61d743af85cf0b920e5c1c88a7b8992223a502cc49097234024f0c6671fa5263633185e7129717bc2f246138c26179248dc027003203443ae875b0ba6173c1cd8397048e10144f390a316110b5e16b886c91bb13cc090488f858a1a72436c86d123521fe03d8686907306b417e850d025a4334370478f8fae1e3a1ebc3a10ba6173c1eb83d106af17c420342d78f620b5c1d0835720fa1fb60e9908a8eff198c2f24431833a09e216bc39107120b5c194886d0cca12641d080d1123610c42fc85f10ca232da218c7b10bc90b5e2e48391073a061c1d0875d0eb61eb43bf82d708621d8c64087ed129e251438189308ec71d8c4a28931029a23da218c5d30b920e74825876d08611fb61d087ad0efe0b5c128824f01a21d6c2e985c9073a0e6c1c88389086a098c3b6904b04f242443f587638ec625bc0a18ada8fd7194463942d78b920e441ce818701a21d743ad8687082e18bc16b894f16f2052457247b187360e442f582628f5b1d743ad86650e2d1dfe2e485c10ab61564333824f04a21dfc2e984388f132f94639816f18911dfe1d0839b07120d5c20a85eb08a617942fc82788edb0e8422984188ed70e8407986671f611d963b587988ec705240a0898686af0e6c1c88262842f32dc16c8d1081a31d843ad85c9073a0e4410b80d10312252a16bcc6b08462f32087c2f306ae0dfa069c49309910346068821710d90346068821707360e44343826314c5034610b85d30b9210e4068876301a6043c008875b0ec220e42e785c90032064e7fd84c8821f1a1c008875d0eb61d845bf8b57021e1e242b881ab0852430a087c7610eb620e407c88dd20de1eb400640d581e20ca2069c7610eb603443b1810f16ae174c3c485cf01aa064c069840683271d6c3b0839d072e173c09d88dd01ee29ec2e9839b042e03bc4478b05212e064c0e38079140903563ad87610ba60e6c1ce821701de223c3ae8b7f0ae206ac2e480d4821f1d6c3b085d307360e7410b80ef111e1e243ae8b7f0ae206ac2e4810f01ab430c03d80d4821f1d843ad85cf073a0e5c07c810e83271d6c3b085d307360e7410b80ef111e173c1cb8b93005e043e09d88dc81a742442e985cf01a60ffa06ac43910fd034e2e785c9073a0e5c013813b0992134407984f3215e0492068c75b0ec206ac10b875f16fa1d442e985cf0b920e741cd877f0fbe034446e850d05fa04bc096802b01f203bc5ab888f005e2c1420384d10ce2) (q (ReplayFast.packedGroup 6 0x4c3be479fa0da16c44a747778cd21c5a2d8c07b0eba1d6c2e785c9072e0e442688b5d0b6203f452245b18eba1d6c03d85cf0b9213445ae875f17020e5c1c8881d189d11a61398250821f17d42d8403f807e043c234877707ee1df603d875d0eb60e742e785c9072e0e44167813b0fc2134454088df0efa313a3bbc469007e01ec3ae875b0ebe2e0406885cf0b920e6c1cb8391059e1e7c540860113ce091c02a877709a2237c3bec0fb16b911a6234877c8f3f01ec6878c970eba1d6c1cb839114091df6068875d0eb62c24235875f1702142408783b30bfe0fb43de87d70fce00fc03d8751072e0e4416787e121562a02234c75d0eb62c241ce85d3073600ac07687b11121073633581cc850b0bec10d403f8372043c03d875d0eb61d7c5c080d1073a174c1cd803f112203b41428b090bfe223c3ed428580f61d743ad875f170203441fb8053111e279c3008d0e807f043c03d875d0eb61d7c5c080d1073a173c2e4839108d200441428189129e00fc1fb84d1111e2d746878c4f17d603f430080791502279c0e38a08807f1d743ad83910b920e742348011050a06244a780d1019a00fc3af8b8110762c2402d85ff046e41f43c4428580560344237828b035e043c1d9875d0eb61d7c5c0807101b61df43dc87bf050a2c242ff850907d90a16087803f00f61d743ad875f170203442e785c907ee13445ae879f111e343c30089e700aa0a12447c75d0eb61d7c5c0807b0b9e17242688b5d072e0e4440e479f989e243425b85f50b623112234c07b0eba1d6c3af8b810b9e17241cb83910f3e004c2348c4f09a22d7440ec677148916c63358fbe88d31d743ad87b116120e741cb85cf0276237c01f807b0b9211a42d847b18eb61d741ce83970b9e04ec46f807b005e2eec48d8b9e8f3f1d6c3ae839d072e173c09d88df00f617241c881890ef616c6524894e821f01ec3ae875b073a174c2e785c907360e5c1c8810f01da22442d8813b0312237c4a7877b01ee29123bdcbc9173e033c5fc45b18eba1d6c2d8894f0ba60e6c1ce810f01da1dec44847838efa1ee43df477b8eb61d741ce83970b9e04ec46f807b0ba617241ff84d116122d7401780f9173d16c601f875d0eb620ec2d8800d011e02345318a088b6300fc001875d0eb620ec1ce85c9072241f40c2446980f61d743ad883b073a173c2e48397072204ec0c288df001a03d481f82c916ba03ec540410f8eba1d6c3af8b8101a200ac23485ff0c022c244f3896500aa014c46f8891035a0bf4286846f103a1d6c3ae80d10ebe2e04234860113ce16c4110810e8b6301c4068875b0eba1d7c5c084690bfe2c2430089e700aa237c2d8877780f61d743ad83970722313c1678c2d05722a022d8c07b0eba1d6c1ce85c9072e0e440c482cf129e03dc5404469911e2594234875b0eba16c444881af00561ddc3eb877b01b601c43ae875b0ba6172458247778eb61d7444787b112ca00ac3af8b810f3e043c0f1822d13ce0bec10c45b1911e2594015807b0eba1d6c3af8b81073a174c1cd80eb00a6014403889e711be0bec0d6850d0eee29445ae8a631412021c4a780f90b6204c4199878315021f5c546879f0372086a531c75b0eba2cbc31980d094a301ec7ea47778eba1d6c3af8b810a1a01c403d85cf0b92022c0448a09129e0cdc3bb85b181f215bc54d4469805601ec3ae875b0ebe2e04068839d0ba6173c2e4839b0b6616c4237846911222cbc075805300a2022c044807113ce237c504894f05f60cdc54d8a4981f21dda502cc49059e0af4540496581a21d743ad82890516279c0298890911f223c3d8cc1719a61d743ad85d30b8211243d8491b80f61d743ad85cf0b9212fc3bb488f8ebe1d84316822d021f174c2e0839b0712043a3f0c07b0eba1d6c3af8b810b9e17241cb8391059e1344540867716b91ec622f8b4c8eef13445ae403f8b820e2401f801b003a174c1cd810f88be09e43bb403f804e043c2e9839b007e1d843af85c1071218b422f90dd0eef1d743ad8b4d111e0342087c75b0eba00fc3dd8b08807f00fc3ad875d021e2d3234bc7d70ef5043e3ae875b01a20e6c1c486431492009413c407b8eba1d6c3af8b8101a21d4433887b10bfa043c83788df035a0bf428686e10fc21f8c3bb807b00e21a5c01e8891051611bc06d802f005a2c244f3803f169a437c447403f8ba617041e2845e807b1d843af839d0ba60e6c076803f007a18b234bc07b00e21d743ad875f170219c4087906f11be0bf43d885fd0ea2143437087e10fc61ddc0d680d1013e064c84e889083270a2c23780d680f71d743ad875f170219c4087906f11be0bf43d885fd0ea2143437087e10fc61ddc0d680d1073a173c2e483910312253c0c98891051611bc34b891b013e008c06b80d900f600bc597904f1611246e068875b0eba043c2e985c107360e24013802508be09e484d488f8c86292241cc7e70fae1e0c097c1ad025d1a5e00c810e83270e742e9839b01de005c075410f8f62043c41c86970eba1d6c3af883b0b9e172444788df13d6177c0c98698911f1d743ad875f1702143417e810f005606b433887b10bfa223a41cc10f00561ec42fe86970ce21d743ad875f170220ec06887610ea20e742e483910006003c8458189129e06ac41c8b090c5a11ac2848049008a237c44882fd05161b843f087e30eee) (ReplayFast.packedGroup 6 0x2dae667801f0bc2134c3648b6b01e20674006811f176f27845cfc16516db148c2484b6b999e33745718c629357007c2f0875f0eb626ac078819d001a2dac367812105a22d725b5c5e1003e03c4006819d09a61b2408f8a89018a10ec1df4a89a1a60e742e9839b15112d764f08fcb02c52786869906c93572a2c2f7875f0eb617242e0855913c20b4436784d3135617841df843b088210646728c6b15c714c424849ab89a60e441c4832904a2099400f8cc31a2a342c6408ae3000604245b58ab516ba01744d5821117852dae6618b63840e07a25aec3d907792b8e68a8cc30bc20e6c1cb83910712248451e800d156a26ac1058211193a00445e149d98ec21d7c57e8b6f0c0a276255ac14f092127861c88389065209441328ab503da278255ac39107120ca4128826516d92a2e3af875b156a2a2c5b549998ec21d7c3288998951703d42e985c10d922d740ce845915152ad62f785e10bbe1d7c3ad839107120ca4127825104ca13d436782d101e6129c5718b6303da32dc55a8c5e96c732040328bf295c717642e785c904be21fa55ac31d0bc21d7c4908a3d13562914301860115692b2e32880d093c342e462f4799832a173c2e0839707120bac3cc84fb13c22b1600f8b4693c3173c2e084fb10e21d6c2e4855913c22b1416c8cc31966317c39d84db0a622d8a562c5c10b9215641c8838906521d7c3ae8d1d197e342463d8531063a2b6456b8ac396923fda4f0c39107120ca4128826515851e662fd8389072e0bac3cc80f50bc20e742e78397003e0674006811f13c2012409d49e18ec21d7c1ce85cf072e3ee4316479990e20e241cb82eb0bc2177c2ec839d0b9e17243cc801f01e6049400684a7027624c6008887f93c21342438c389072e0bac66e8cd9169a329a3ccc5e10b8203cc00f800d07220e24194824f0f3209942fd839705d61d6c1ce85d30b922e0c5cf8ac508b2030405e811f21a6061c16c8cc318be2f4439d831d0ec624c4438841310fd2b161c883890652177c2ec875f0eba1d6c16c8cc318be1cec18e803f15c62b142208cab201e124c34c8acb0ce6423a5cfc5e101e6007c006839107120ca41cb82eb1a3a31ec18e8b9f0182047c03290d317dd2e7e68e85e1173e1064502844119f12e7e63d85e10b9217042ad8415012201945f74b8387122b0e1cb82eb037a2b0c39d8b6d83da330a561c1ed197d1e661c4839705d60e44128832901ea2b0a0cac75f0eb6174c2e0839b07220e246128c0716ca09e422f8251062a0ca40ca8c130f3212445b4c4d3154e1b3a3ccc5e10a4614b420c8c0e8b271d845b44195827a09443528b830bc2177c3b0875f0eb6121c07a8b6d0d922d742558c0f02be110448d8a110b2606543cc87b90f9213742808b93969628bc5bec641168528463b0875b142228a25b6c75f0eb62dae27a86ce96d307b454b81bc96cb2d5c6124afb8ebe1d6c0688b6b0bfe2bea549ca930d522cd2583c7610ebe2d943548a9c93a71d844e94af79f8233e2559ccd31a223fc46804a4593ca1d843af8a1d0e0226ac56e8605156528763b0875f0eba29124e9c9d31ffa2bda4f2c75f0eb6034485289e50c062c1a4ccca3f1332181450e4b618a9e41825aec5e10bbe153c2554ac3833a007c561877296af0e241cb82eb1806307c5a6c73b21192d1e078819d0251275e3af875b01a22dac30089d6965f03c40ce816a954f0b441554a8b8bc20e742e9839b003e048400680c521a62a2602180ee93431d843af89a1154e2a243008a8a96133474582c2d903d9269e16c8c9b00222efa4d2ccb7042e07b24d0c7610ebe26944d385ff1341272e4e58a1a958717840068a9b873a173c1cb811f008604ea4e5ca9b0c82272c5a1860515dd27364e589cd0bfe26d24f2c75f0eb642944f24aafa1922ab639d864c8fb71d7c3ad87da94371d843af8a2f145a17fc50d4a9b8ebe1d6c8528b4a94232ce43208b328fb71f6c54d86a90d4e284254dc75b0ebe1f6c0de86ab14752a3600f819d01952a161cb838905d6085c0de49d58bfe2752540cb610e022d8a531c6ad0e192946008800c9493134c1df4a4596f6277c3028b02947b174c2e783fc94731d740de8a830dfe2a12509c7050e0600fa504ca0516821c0459f4a058eba1d6c55f8ac50dfe2b0a434c63f10d202a44ad49ef8ba617042fc845893cf108c5f946458c8a190c068496581a2190c51e49578846237a48dc7610eb626044be864112ad24365908b1f0c6227c246fc6870ec21d74586888f8c7e27bc3188b109077286c57a864115dd0186819887480bf0184000805e8d2706ac07c82f902611a1634286930bc920761a581888fc30a5c07547db94263f2451c44038c921804358440188021734201434f869e1cd23dfc00f03051ef623d85750bad1e7e24180ea831306cc0c447918cd2252a3bec5bb0b7e10d23bcc5110b4211d42eb4773803e030a2d8c5b9217e066a03dc2fd0a1a16e43bc812c807f1d6c3ae879f0efa00fc04f875d0eb620ec068839d0b920e4403d802b002e037400688910b6206bc145846f01b2253c3b9818502ae054c0ac87f9027a2b944c88b790f220d4c2c6819880f701ec1cb83910eb61d742e785c909a22d743af8b81103a1d6c3ae839d072e173c09d88df00f617242688b5d0efa00fc41d8391189e03e44a781850f63007c83e477d801e)))) (q (q (ReplayFast.packedGroup 6 0x403c21a8bef13de255c67c4a2b8bc2009400685f30ec21d7c1268a5903ea27944cc86450c8220ec51589cc94b3009452c4fbf8092091a0fdc39107120ca42e785c1158617dc27d85d3032a027c22f85e11f7e07e40fd824913f227bc20c816102be04a27dfc39107120ca42e785c1158617dc27d85d3032a027c22f85e1049a28444f78415083226c40af8bfd9452216605580b310b12b0e0ca809f07120e6c56182790ebe1d6c128831516d2065404f8389073609e41288bfd064e41ac6538a3b077d2ff60ca809f07120e6c561827904a217bc1c8832901e228f45bb8bfd1332334c7dcc449077d2ff60ca85ef04d22f2604f8389073609e42e085d308be1d843af8cb7147620ec4f289cd16bf190451549cd8ec21d7c4e64ac3832a027c1c4839b04f217042e9845f072e0bac2e784fb0ebe1d743ad8251062a2d7c4388ac11372274c22482690fb628cc5178a311a121bfc5614b5f832a027c1c4839b04f209441938b5f20d628ea560c09f07120e6c13c85c10ba6117c2e784fb10e2112450849cf8aa61c524d6ca450ebe1d744e78701135a180456049d399ba274c68e49b9937232fa5bbc5e107360e5c11f824500223f8a4fcc7610eba2ccc59b863113f12d866698d1109b634024edc75f13b52d7e193906b154b329c5528cbe947711246534a298ec21d6c5148a37946e18fc51d49db93b226ee4ed85ff13752ca61ce85cf072e0004008813b024126e665384db19651eee3af87bb13712a967fc8cb295371cec390803e93df11142248cca93ab1c8466a49d389b6342a3ddc75f13a63ff44ea41958bbe1d743ad8a9b0e2e1c5419387bb17fa06542a6806d181d065654d875b0bbe1d743dd81950bee307c2fc8c070e2a148c7f88c128f771d6c2ef875d15361c540ca85f90bc20e742e9839b04e6008412687bb001a2a942a689ef1792031c008825f01dd2a9654d875b0bbe1d7438b8aa516030c545534aa58b8206542fb85f90b9e13ec2f080210f760034139824d0be629661cd839703fa0724123804902491eee079875b0bbe1d7454d8717062a2a9c0ca85f90bee1d6c2ef875d15361c542918273049a00842f985d90ec21d7c2e985cf03fa1eec6888cd91a122a9411081c7080a2efc34d865107c234645818fef14b12a960ca85f7040e09cc12682530382326a3ddc19504e600840fe85f90bee1d6c2ef875d15361c5c1938715049a17042e485570b9e13ec2f987610ebe0e742e9839b0fb61914552822104be101407780c708261eec594909f0c822c1c3538b0096531d84343864115cd2a960ca85f90bee1d6c2ef875d15361c5c193871504e617042e485570b9e13ec00180210be617842ec875f0ba60e6c1cb8391048e2a9408282c50d360ff402c80bb082a284441d841b1596136c1ee8d009597333c61a8acb19a92a960ca8273049a00841cd8391018603741314a9b832a17e42f085d30b820e441c48a9b04e600845528251001a0ca4594819d151a030c5b0845896530e441c48195153609cc12883290bc22a94010800d0bee17e42e785c109f6067457cc1211512030a579c1c9140e091a565c4bb07612a6e0ca85f70be62a6a552c19507220e241398b289537309460b8c1f150f1cec56549b993a62be430089b89347024421c41958bbe1d743ad81950e2e24c6193849907af0c542ef85d90ebe1d745794195832a17d42f085df0b9217041cb8389150e0bac5b28023001a268c27984a709560f5c1e88453158a156a1ebc5d90b9e17241e1893107ad268e2f08023001a17d41c4839705d617242e089a308a610642ac89dd833a27724d1c5e1004600342f889210bea0e241cb82eb13462b140ce83cb13bb2a6c06249a38b9217042aa85f50be21d7c1c883890652268c68e8d1118f62a847d8831d15ae18044d749a387220e2419485c90b8215542fa839705d617c44ee8cc31a2a32046858cfd0a5e0b644d149dd8bea0e241cb82eb0be22a84552821716be2772551c651182d2a86550908318dd2a86298852d18d5268e3b0875f15462a8430089a293bb1d7c3ad80d116ee18044ee4b5f8ec21d7c35686a916be2dbc4ed83c70c062bfa543c1950bea2d9454380f30b9217047d9c0f10ab12a562e485c10ab603d42aa4a878eda03cc5434a399472284c5524a8781e217d43ad839107120ca45438cc318be32fc659831d0e7614c456d4a8787220e2419485f5072e0bac2f887610ebe3ecc68a8d1d1902342c67e852f05b206f45518aa10c7e17fc54a83c3150d3ece2fa8389072e0bac2f88fb31f622a943288216954b1d740de8a390e022a927d9ca1314720b6463d853319f13ec63b0875d01a22dc43808ad4993b1d843ae80d10dfe2d120cac5df0bb21d7c3ae875b032a1c5c18a832709322bce15482ad0d3632ec15d8c30939f273c3018af2985b037402f4bf98e421c2a5f9c64103d92f262e985c107360e4422c8b31818e2b4e041826290771d843ad883a95a31d743ad8b3716721bfc59847998eba1d6c3cc8a1315a61bfc5684bbb8a5e2cc24d5c7610eb633e468484410a5a26aa5b5cb6b20ce33f25b5cd1d1ff2342a5aec73b0e192a2e317868695030f64103862c945718145a149ab9f6628aa3ccc75d0eb62a0456641958bc21d7c3ad81950f322a2c00f89ab16d61b3c1688bbb01e206740068b5d02412eee66e90b918c5) (q (ReplayFast.packedGroup 6 0xf5e1c48195013e0e6c13c83d704a101060ca809f07120e6c13c8251049a17042e9845f03ea05742f085df0bb21d7c3ae839d072e08fc122898104be071c0e480eb0d36221483580f512f600340208269143627e2442c09f07120e6c13c8761196e32ec48d8651141a029c442498183ea065404f888116ed25f600e8a5090eb25f405388750bfe22124bec97d0bfe25c24bfc269197d22264c080a71111221e4bf80a7110d21a63af875b10d23f1c0de48698d4e1ab454c483b873a174c1cd80ed001e03aa0fac15d032a027c2f085df0eba1d6c2e985c103ea17cc2fc85f708be21a4688883b04ca266c4bd8aaf1a2a0c9c38b499589a604a241dc1f50be617e42e085d3032a027c22f88690bee344452c89990fb617843ad824d04a220ec4d883271a2a1cec06889d11466009400681fd132a222405390a31236042c02f49b18be6266e0ca806918e52666079815c90d307d42fc85c10ba6065404f845f0bee21a466c84490fb61eea434c1f50bf217042e98195013e117c43489e50f7627bc4eb84490e763372434c1f50fb717e42f98a3c83eb065404f839b071209e40fa47bb8ec227343dd86050c022bba3ddc7610ebe2d0c3018af083f7266c3dd41f582ba065404f85e10ec21d7c3ad839d049a07ec3ed85f10bea32fc688826913320f0c498844519f210544bd89b1209621a40fa47db83f6065404f85d30b821f6c5148cbf0bde117c51d8931196d28a63ed81fb04a205740ca809f0bc2174c2e0906b08be25ec4f7893113f217bc0358cf893f306540358cea9397134c16886ce8fb707ec0ca8a29194e32fc2f78a3b20022f220fdc1fb13961f6c352839707120baa3edc15d09e61f6a4e5c1fb0d4a065404f85d30b820e5c1c489cb08be28ec1758858939707ec352825102ba065404f85e10ba617041cb838905d641ac22f885913de25ee2a7841890b3283c3af875b14661aa451741fb832a1d843af81fb0be218b41ec8a29194e28ec1dd43c98ba617241e3c25f087107ee352825102ba065404f839d072e0e244fc82eb145232dc32281fb1396216419383c9078e412c079812883f70f0c4bd81fa945309a40ca49f98d4a17ea4ebc15d0bbe26b63ae875b1343153438a499b8d5a26824cac39d0ba60e6c04180ea92631d843af8995145e180451641f98ebe1d6c51986a7145d07d60688a470c02266a0aec15d09a6065404f81f50bf20e241cd82790bea17c42f08397049a26b40fc823f048a072400e800d07a2220402a82eb024d07e60ca809f03ea17e41c4839b04f2094449881f50bea0e242fc839705d607e41e48195013e0e6c13c825102ba134c2f0839d0b9e0e4419480f11f75272e3af875b0c8a09a465b8cbf19861cec0688b4b0c0227424d6c195013e07d42fc8389073609e4128824d0be217841cb83c3079a07e411f81c9001a03c41ebd06b07ad07e60ca809f03ea17e41c4839b04f2057426985f50be20e5c4bd8269133207e4688497b872e0e2465b8cbf13ca1ab417589a091030e742e0838901e20692435c553093105760ca809f03ea17e41c4839b04f217c42f0839d0ba60e5c126825110d6220411f824504be072400e80eb001a05744bd843b17f905761ce85c1071205740d2488190d610ec0ca809f03ea17e41c4839b04f217c42f08881078e1914222899919d634045b68418910321ac0ca809f03ea17e41c4839b04f21d843ad8645146d21ae0ca809f03ea17e41c4839b04f209342f885e1073a174c1cb886b047e0914008825f003a00340758881142225ee1e3895d82120162440c195013e0e6c2fc838904f217c41cb823f0bc2091400e8011001a09442fa83c307960bac078906b197e32dc57d8651160d21ae0ca809f03ea17e41c4839b04f209442fa85f10eb607ec50883c710b232dc688826914661cec3ce8d1490b320ec3b0875f110227920fdc195013e17e41c4839b04f217d42f8839707860f2c3dd8cb71a2209a40fcc2eb0fb507d62e785c1158617dc27d85d3032a027c22f85f30bbe17643af875d0eb60e742e48397072207ec38b8715064e0c542ab904b10b22d8401281f503f207cc12481290006077432882c501a21a6c435844919b21ab4155486b872e0e4416287610ebe1d745a18b4520f6299a0fac5c10eb6177c3ae81fb0e2e0c9c2e487150aae0e740ca809f209617842e9845f082a1d8412689b103ea1914434886b015225720fac5e10b82174c0ca809f1586117c3ad85df0eba07ec38b83270b921c542ab8415072217dc2e784fb073a412c42c80250be62d8420d85d90ebe0e5c4bd81f5024e04ec1108055058a20ec1ee869b159525ee2e085d3032a027c22f85f30ec21d7c51e89ca910327345af8a1a90b317842e085d3032a027c22f84150bee17cc42c81f903e609244fc8a5913ae112431f8b0719b121660ca809f049a28a44d8885912f6029c44041fb8b82174c0ca809f1586117c2fb85f303f609440f98a2b16c2274c51e8a4513ca18fc4d64a2b958607ec12881f30b9e17042fb84fb0ba6065404f845f0be628ac51e87bb14b311246694a2b8ec21d7c3ae875b157a2ccc59c8b35166e271c30087011a29255e5498b3883f7173c2e08ac30bee13ec2e98195013e117c2f985e10b920e441c4832903f62d8401280f1147a003451581f903e609240948125134227940af90d30d5a) (ReplayFast.packedGroup 6 0x7b210bc6fd0b921704498855b20d6085a498c93103c60e241cb82eb0ba6170422c86fd073626641df83bb09a621a41ec8ac51a2209e45b28269143526662e985c108b2078c4f790c916ca269c1328a8c9263164c504415d807a17242e0815d149e272c1d185e50cd226644d884190ab203c455e81e302ba00f452785c10b92272c1d185e50cd2266468a89b1083215640788cdd0ba6173c1cd838904f230941348449143624c4559c9eb080926c601e85e50cd2337421d89b1156609424d8c6690cc626c468d499982ba00f44e583a30bca198c4cc8cd319aa2b2c20a841b0ca21c8431b4acb8876266c12889d784ca40da4cdc31513ad26660ae803d13960e8c2f2866903c6293c2e485c107360e244cd825104f2266420c855901e22af60ce8ac293330944132843b1331266e0ae803d13960e8c2f28a4f0ebe1d6c18a906b01e22af420c852302be2b0c415844918260aac4cd8490957b057401e906b13960e8c2f2843b15792b0e00f800d018a2a265448a58957b03c41d185d30b82117c00f819d001a296454480c3156709944cc4a59823e1b0409049cb94b205744e58cdd155f126454cc3270eed272e52c85d30b8211640ae803d03c6293c2e489cb0eee342c2aa8cfd08623454640852f20ce2a62218c39b071203c40b5843104a12a663b0875f0eb62d0459e8b3b0c0219040f447778eba1d6c3bb49cb94b2057401e875f0eb60c54835832719fa419c4e54a5994b2332c0ae803d149e333c2968cd30b92170437e8555153219447d84a9994b2332c0ae803d149e333c2968cd30b92170437e85550ec20c543288bf910621dfc66a4a93981e304c533c52d092129660ae803d149e2964504c5c90b821bf42aa85d308b228144f78441181e2cbc2e485c10dfa15543ad8aa118d63ec418e863f15b528165028a13141129662e0803d0dfa174c22c875f0eb60e441c4832901e229144f786450882303c0f6801f05a21b344ee902e948b0c54415c75f0eb62da41df48298eba1d6c41388290dfe20aa51dc3a50bc928be52486ca94571c846874a098eba1d6c50449a581a21944542415d9456269407a83a503c6174c2e0839707120bac517897b0a9e117c00f819d001a05740b24a2f83c60e241cb8a2b007a0e942f282eb0cce41743af85d30b8211645178cfd1a3a345468d906705b21b6454c4a2f83c628ac82e8871145e344467c8a37888228ce1ee83ba945f078c1c4839705d62d3210bc5d30b8211640f18389072e0bac51c82170ca203447d8873b15ee32724d2d06b03c60e24515839b04a2099413c89a5134f0e940f4820b042207b4079801f134e0032516ccd919a62a1c66e49f983c60e241cb82eb0b9e170427d839b13f128ae2e785c109f6078c1cd83970712164c1758a0d145327e41284a0d83c612641288265134a2c242e085c9093215640f18389072e0bac3b0875f14720b6463d8d09063a14c456b8ad50c0207a24f0c19d003e058c09089e10019164e2e785c109f6078c1cd839707120bac835859313f32b1413c459383c641ac19385cf0b8213ec4388389072e0bac2c989f9201e148c0af8161156628342248ac516c928360f185cf0b8213ec4fc8389072e0bac1cd8a8d02522d9400c8269048a24c24fcc1e307120e5c17585cf0b8213ec2e98ac52099164e0f185c110e20e241cb82eb0ba611644d58d1d05b2164a4d5c5c90b8215540f18389072e0bac5a689aa93d7006483949d785520aec61a49cd874600f43af875b0bca1b2c2f484d303e61244291841693970aac1688a490da526c618a82a90576315a4cdc2d109a61b4a4ccc75f0eb60efc4e581ec930317a40f9497f864e1c6248dc3a3007a400c2f4891b01ea153c0f98416923700f480185e903ea0e241cb82eb0ec21d7c2e785c109f603c400c800d024a0124025862a910f1d743ad832710d61c62442c98d197600f45278cb30ebe1d6c2e785c9072e0e442f286cd0d9617a408e8117190a0b1c0fa84c7001a07cc15c84b7001e296c2148bd090ff1d7c3ae85c90b821264835855903f633746318cd5199e21d618e853110b32b5c5a48ad883f700f480185db03f51f6e4f5813a87af00f45278cb318be32dc3af85d30b9e17242e0839107120ca46618559063a14c47d88ad70bfe0ff455841bf857206fa0fdc03d0ebe1d6c36681f785a207b20fac03d0ec21d7c2e985cf07360e5c11e83ff0c5507ce1cd8397032a402411e4195807a1d843af85d30b9e18ac80483fe808307ec4f2403d807a17e42f8804082bb278408f403d807a07d40f981f70be605742f0839b072e0e441268251032a03d4579800c832b17042e98195013e00f422f81f503e607dc2f087610ebe0e741c88389209626c419489d713de266400687db1076286c43a8886808307d40ae80f316ed00f60ae8195013e17842e985c107360e2422f827904a200f44f78a3b12f641aa01ec195013e0e241cd827904a209342e085d308be07d40ae85e10bbe17642e785c900820f5c07a8859007a057c25584a9023200340e4887e90b317bc0ca81f5040e25fc0f48cbe807b06541c483970bde0bac04f839b04f207d43b0875f0eb60e742e98859007a08dc0768884807b0e241cb85ef05d6065404f839b04f221640fa87610ebe1d6c11e803d110b222444386a9152d00f60fa8195013e178401e80450019))) (q (ReplayFast.packedGroup 6 0x7c006882709a624845db8a58924300f43af875b0d9a0b44517482781e21d7c3ad86cf160227821adc1f9007a0d6c3fdc2e9042d0d6e2e485c10aaa174c22c80410ec21d7c1c88389196e330c6598cab0a5a2824220882716762cf4194860101e224844e441f98eba1d6c50d835b03f219b44d041f986b6286c0fc804107220e246618af119020ca4128827300d230921adc95706b634446808c170f5711247fc435b94360e8c55184190a46255c1ad844918263fc460f435b8082286c1d18aa30832255c0fc8b09138e154c2e08389073a06942e784fb142234241df84d706b619943898251049e1eac0f78a3d0f751eae68c80251a1200f42e785c9072e080c80c8c5309960aec25d8a6486b700942e785c109f61d7c3ae875b0ea20e741cb83910e2e0c5451e82ab0f762acc168835b024e1d1c3fd813b18a61f8c11087ab19360b1416d82b705e629a2508c5d30b9e0ff4508495794360e8c55184190b9e170427d81f9008200f45778b091596255c38985e49613286c1d18aa30832148c02089b915e712446594aef954a330a551c03d0b82174c22f843b15462b4610b82d104e62af67e58250954b09cc128839107122bbc1944aa380822a924e3cc250892271a50dc1f9008200f43ae875b073a174c2e0838908b224c456883a515ea2bdc57d866d0bca1c5438b8551062a069455e8aa3093a2a9c012803d07360e5c5794a1190d21d843af87bb156607bc5088a1b0d4e2df257dccfd00d6309257cc3a501e612aa57ac3a5007a0e441c48a9315960ca433689570bc92b4602081f91262174c2e084590b9e13ec4e88af7138e2b44193825115ea21a455e4af58b9e174c0f783bf16c20ff43dd4ad183f2010449889d1157a07e42e985c108b2010449889d115ee271c3ad875d0b92155c38c83150b9e13ec551caa710d1271e2e785c109f61d843af8d1d1a2a274c4348b3514222ccc30081ef138d27462e985c108b200f43ae875b073a17241cd82730042085c06580c715260804089855713a21c5412685e3154527462e985c108b233f483385c10b92155c2e784fb19fa342c4e98bbb1901255e01e839b072e09cc01082170196031c12682010226072c0068045048d24c62e985c108b21d743ad85cf072e0e2465f8cab19861104175886909f619b438a855100da317a434c8690ebe1d6c4ab41f98ba617041cd839107121bf40fc83a513a22b44578832904a2093c139845f082a03cc1e4802512612bce0068203023e07447df4ab38ebe1d6c0688b4b0bfe2bd24e8c6fd0b822acc2e9845903f20e940208af315962bdc5028a9513a12b2e01e82730042085c065811315952ace02081f90ba6170422c8af30dfa0e441c4832915262bdc07a89d193a233ac0358c1693a30e944e8873b157927463af875b0ba6173c0688b4b0c0217fc4e88ab315e92bde4f78441181d2bce3af875b0ba6173c65b8cbf19561cec22080d1169617fc1fe8af495e30e9401e85d30b820e6c1cb80f512f6117c1398021042e2bbc1268201001a046c0e48247008a030a565c03d073a174c1cd82730042031c12582011547003404189e5808a03ba0fcc6fd0ba617242e08acb07462b445518b61004a07e4128824f04e6117c20c84150ab203c40068a3d01222bc439d84db13ca304c0f7844910d107e65688aa3004a2d8456583a30b9e170427d86fd0ba60e441c4832915de03c422f800d083220ec51e815f0252048486981f915e3307c0318bee83f31d6c39d84db13ca304c0f78449111207e2551cad11596173c2e084fb0ba62bcc128827308be2bc43ad80d1167211245514af38746173c2e084fb0dfa174c1c88389062a0ca4577845f0832148c3868af18e763ee460f4aef807a09cc010821704022cb40ce8af900192b460208cbf0e762692565c5cf0b8213ec37e80410ba617241c8838908b215545138a9716c228241948a93150e2af667c806b183d2a5e2e985c108b21bf41c8838915a21e644f784410652303c549c2731519289e2e485c10dfa15542e784fb137232ac2208ad092770094094493184c6164e048800c842f09cc010820482bb0e8c2f240418eba1d6c0ae85db042e010449d8cdc8083010401e815d0ebe176c3ad8a928083085c0ae85db03c60e5c1c482eb0b26417468e8a2713f203cc02084d31261010610b815d20ba34542ee85db03c60e6c1cb84ab0a9e28f48358041049e072c11f49f9837a1d842e985c108b22a5c0f6459393f2164c506c8870931164e2e785c109f6078c1c4839705d6085c5278ac50b2628324fcc5cf0b8213ec0f18389072e0bac10b89b113f22b145278a85864e0942527c9d315822d924d8c49916d5085e0ae85db007a1d7c3ad821713621b3436582d109a6293c6678a2f8556284c24849a784f2093210bc15d0bb600f43af875b1526078c1cd8389042e09441328279145e269c688873b150928be4fc8a0c842f085c835859301ea153c5174a938d9a1b2c26982d1126324c41df4a2f842e05742ee85db201e12ac4e5c43b1491085e0ae85db007a1d7c3ad8217199626c436584d3149e299c66749b18dfa28b210bc15d007a085c5278a091333176c3af875b007a1b2c3668a4f0236047408b85c90b821bf42aa84d30ba611642ee839d072241ac0b2800d133227bc549905f0189266601e85db0ebe1d6c51749318c8a) (q (ReplayFast.packedGroup 6 0x33c2e985c1037e06f41d1835b08be28b460341bd819e06f40df86fd13a227220dfc0cf008206f40df82d11f9600f43b0875f0eba1d6c38b82510bb607bc31241bf86b617041c4839d037e033c1d185d308be10642a981a5037a173c27d8041007a00940fc822d04050d6e4d081bc837f01040de90910b9e170427d80cf0dfa00f43b0875f0eba1d6c2e985c908b2274457b835b0aae0c9c38b87ad04a2093c2ed82530c4a081c0f788691a3206fc64d435b837a033c37e89d10b8201042e784fb0eba1d6c1ce83890e321c5418a83270bb606944e28025154e07e61ce85cf072e04ec09341bd8b9e170427d80cf0ba60e5c1c482eb03f2336465382d9093206f4443845910d23fa431f86a7160d07e60678389072e0bac2e785c109f6174c0fc83a306b6117c20c886b197e300c224886886b707e40678389072e0bac2e785c109f601045628499137232cc5b6803d0ec21d7c3ae875b0e2a403c2ed843b0c460f641db41f9819e0e241cb82eb0b9e170427d86fd073624c44d883271451033e02087610eba174c2e083970722033c66e81f906b6424464484310da6117c1d1898d19aa0b1c15c8721007e29e431f8a6a8da7033c2188c07199e07e466e80410ebe1d742e985c90b82116466585550a5a1b4c4f78a05167a2cfc18a8b49131a3352218c35b0f3207e21adc0cf0082174c2e485c107360e24653835b074610c422f8c0704f2105420c826904a207a42ac8161040e0652218c0cf199e07e4653835b074601044c68cd510b2209c4cd843b04ca21fc21880f10a463fcc4f0435b83f2033c66e8ccf0ba617242e08459199615542968cdd06b61b4e3b0875b105220cc31f883086b701044c68cd5133628142188fb118c618fc0fdc31d0e1907e62e985cf0b92170427d81fb06b60e8c552845f03f10d6e0fd80cf19ba336439d8ccf0eb6174c2e485c108b2332c2aa835b0a5a301c5a0827312c907ee43880cf808200f43b0875f0eb6174c2e485c1019e07ec3cc845f0da60e8c20c855905d2009407886cd0406176c3fdca110c451f6e131824c8da700f43af80410ec2033c3ad81fb05d21b342ed862307b21b4c269879915ee0eda3ccc03d0ff507ee06780410fb6330c0fd8c25089220ea0fdc7db1986033c685879900822164413843b04ca07ea3edc0cf00821e641d185d30b9217041cd83890fb6117c13c8415083209442ac831502c20654103882b089219140f48c028fb71e641d180cf008200f41ce85cf072e007c42c843b10ea03c40ce800d110609940fd88850bb61f6c52c4883807a1d843af839d0ba60e6c1268773010603bc02280470c5521d6067879910b210ec02083a3131a1d7c3ae85c90b820e441c485590652094413281fb196632ec43a8c5e90b3007c1d18041073a174c2e485c10736105420c855901e206740068195018a02144f24827803e0e8c02083910712094419480f1033a27340068a890ee51e6606780410f32209c6618c2515ee20ea413c38907361e6413c85c90b8215542e98459019e010401e87610ebe173c1c8825115ee0ca441480f1104e176c31189f90c4920ee13481fa8f33174c2e08459019e01041c883890f32330c67e906703f609941288a8d06511e66067801f0ba6170422c8041007a1d843af85cf07220e245048329033a03143cc88270bba188c312805307fd209e020803d110a26642f24799833a03c42f18ac2819f174c2e785c90b8213ec3cc845f104e033c1d181f9882a10642ac85d30b920094078800d08720244869824f02be0482067cafb15ee17242e085550082174c22f85cf09f60e441c48a97140a20a40fc831506520094078800d154e20ec012803d10d2080c0928d09183e08b4869852d177e2fbc0678882904f17042e9879908be01041cd8391071209e45278b651582112412889b90652246c4d547998b9e170427d882707462a942e785c109f61d841cb838905d61e646618d1d13a60b640de8bf315391e661c4839705d6173c2e084fb104e01042e48391003e2d1c2ac83290f3226e48078a39003e2d1c01e875f0eba10ec16c90031a1231ec2ed85e70a620c7442c8ff49423174c2e789f993d60ffa413c5d30b820e441c48459104e11a45498328904f17242e085550ba611641cb838905d6209c4e3ccc31a3a0b644fc482787120e5c1758a27104e11045a68cf8904f173c2e084fb140a2b1483541f999f2136c672404183f2271c413875b0eba19b438a854d0ba6170422c8041194e2bd44e4ca11180d209e4e3803d0ebe1d6c41389c8945f0c5450dc253049d271e50d81f9138e301c2e085d308be28441d18a2d8832154c0348c62943707e44e38c070b82174c22f8ccf007a1d7c3ad89c914220e8c20c85230922123c26986cb0cc6335425d8c34942301ac66549c983f228b24e3c04103f2329c4d0c03d15a10d6e66e8ccf0eb617242e08ccb0aaa27bc2968b4083f30d6c0fc89578ebe1d6c01e88278cd6292a1ebc2730042032a1adc1f9008200f43af875d0eb60d6c33487150d9a1b2c29184d305d22bca1adc1f9007a1d7c3ad835b07ae209c26982e90d9a178c2e085d308be255c20c8523077e11242488c1292af2bdc1df482787ae07e43af875b05d21b3a1ebc35b03f201041cd838904f2300c2248a4504a10d6e01e8ad106b60e8c0fc804107ae330c659819d01e2) (ReplayFast.packedGroup 6 0x145409d4b5f8e56420481c4b4d8ca2181c353864696970b441014a898bd208dc1fb8a8903ba0f4c14c89f8968f0b640f54b4389a62d0625684a6967f154407a8a289207094c4814b3d871a0e4c1644b39897e0ec259bc3a520ad2cd61a2828d073d2cce1568af69663372c25f8e1c96132f845ef839e960f31bc636839e95f70b640f34af785b20a9a23ec47d20792bd625b8eb895e70a6432f4af185b22bbe0f582071412077a557c5f3155d2b2e08f851509f52b0e1ef8d669583136c1de4ab388ee0f4a557c22304012a961f487e0954708d454ec2c121512a5e25f87ee951317a411b83f70c4d29e62468a6b87b2134c1ea4a6985d6047a532c5f107a5298e25687ee949b13cc3bb83d508ea2932527c00f01d529361ea8a2907e628b2525c66d0952129c2708a2c948b1c7438a83430e65290e18286f6947b0f741d64a39842207aa516c5390a86175a514c66d0955289e1ec83d2942317cc11582dd0405282615682a6940b11f432f49f988ee197a4f7c2ad0d392796328860a93c312ec24649dd8cca27562f385e493a308240e049cd88820efa4e4c79706fd271e2918b2e938b0ae40e249b9841207a24d8c7390e2d26ae15681e093370fa46b04999844207624c0c6d90cfd259625c8e9892630b0410f90a892370aec153488788fe03b2442c2ad03b1220e15682a890ff0ab434f487587be0ef2438c4b91d5521a620f885989720ec241dc215038120ce10381c084ff09fc8624831840e0802415d08707a520a615b82a6904f12e4246481d85720a9a3fdc4b709191fe638f864f0c6d1fbe20f83b08fc7009c1d087e28fdb199452147d787421f5a3f1c01320f91f8620f83ac8fb30ab40e247d7804e41f23eac6b509221ce4291871c8fa70a8c0e247d1874a3ef203dc1ad00f51f3e199901c8ad315a486747cd874a40d2349c5070d251f2e2f587ec8f731d7c81046e18eae1b8236fc7570dbd05e60d5817882ef06ac0bb417b835605ea3a3c7530e8d1b763ab86dc81b706bc06d40d7835e035a098c1ad026104b60d6812c8e571d5439547718f721dc23e3c7d70f8d1e5e3eb87968f8b1f8c3e247c18fc61f023dfc7ef0f9501be3fc806e8b731f642dc47b78fa616e23dac7d10b711ece3e785b88edf1f342dc437f8f6a0dfa037c76f00dd1dc63b8806e832f06a40cb41998352066206cc1af01b1066e0d4819a8f5f06cc3df408d811a20721a7c75d069d1e7e0db87e08f3706dc3cf4193835e064a3ccc011216d1dde013905a8eeb00f4856474f8a2e413a3a6c30720a51d2e009900a8e6f1d748084735860e4062077c1b701dd03a60db80e881db06dc07640eb836e03aa0c1c1b3030506060d98180830f06cc0c344158746105232fc7610cbd19763b0865c8cb71d8432d44a7874a129a252c3a50949128e1d284a287ab0e841ea43d187420f421e9c3a107a512a61d284a889570e94255413b836a04ea20bc3a3082d1cce3ae87368df71d7c37d47318eb61d3a37cc75f0df11bde3af86f6834b06c40d246d38eb61d32315c75b0e9512863ae873488631d7439944198eba1cc21dbc03d1fb10d1e2bc8346873b0d2c3ea421984320dfc3d9835b8fc61e6a0fac37f0b7240b43db41f38b0610ba0e6c7af06fd06fe1bf87b90f6d06f60ce80c4832b008c828418581ba0262067c2ab14c61242020c041019e061427a81cc830b033c3ae875b030a19b438a85510a9a0654631806d199506560c28041007a033c1d2866d0bca17a43ad875d0e2a15342e985c108b2417437e893101e600940ca8af71492033c33680f3008200f41d285e50bce29320cac39b072209cc0068b31049906160208185032a337466c873b007e06f40fa41958b82174c0df845f030a033c1d2804107220e240f9897b082a0ca4128835b03de03cc0ca435b808206140f980cf074a17042e981bf08be10541cd909107220e244bd8329049e098c048825106b6437c7fd435b808200f43b0875f0ba6173c315820300360ffa0f9c185037e2bdc52480cf01e601041d285cf0b920d6c2ed85e703e50d6e02081f5a12200f43b0875f0c4a27143ba41f389a2129a0dfc185019e0e94020802101e6003401e821704e62a9408d8882830b061443841bd8bce27520c2c0cf074a174c2e0839b07220e240de818508be09e44bd8aec830b06f406783a500820e441c4818512f61054194824f01e6007c0ca800d039207ca0c2c389072e0bac0de80cf074a010401e839b072206fc2a784130652094412780bf017a03040c2800d023e04a4869849b03ea17920c2c3a5007a0e742e4839b0722000c25081850bca025c0fac5e904c506fe0de80cf074a010401e87610ebe105c079819513021fea0dec1bd16ca27bc52485d30b8211641c48397037a0bac5b289ef037e0104067839b04f20d6c2e4855b04a2057c54a803d0252400c00c85e903e90d6e1c48391140a0ca407a8a49074a00f425585db200506fe1c4839705d6271a0dec5d30b82116406783a50b920e5c1c482eb037e156c54a81bc837f0e241cb82eb0ba6170422c80cf074a06fc07a81bc83f31cec67e41bf8ba6170422c838907220ca4128826503f22e0c16c8cc3037e32aa0fccd1d19f206fe2208a04837b007c4ee800c819f010401e875f0eba1d6c2e485c1019e06f43348777155e1c5436683270aae0ba41d18884837b))))) (q (q (q (ReplayFast.packedGroup 6 0x28fc006854f0ba6173c2e0838914e6179c020845307aa0694203804b024129ce07985db1faa129a51fc0270081284e4de89bf0c82264a4f1c0570c32016246dc4d307711ff625683ae8f7701fc020449780520f5203fc07f092e04241ec87bb05a200f401383d507a613e455c8ca68f7700f401383d509a613e43598d1c8d53126462f806d195517fe12f801303b9125e2ff849702120f642e985c1147e2e4c22e80230ec21d7c328803d0b92170481b860904ca081c54282010932155c62f8cb30a5e2dba2ffc3a102120f6401e85d30b82194451f8b9308ba008c1ea84d30bca19a467c90370c121acc132820703ca08046554497874220d21f5c03d12910d7e2fe88370f75042650980410742125c29185ff01a229cc03f88db142601041d084970bfa0e6c1cb8cfd19860424122801100d601b461287b1190104265c783a10bfe03442c583d9007a1d444f1856706be2f0c00e801102110d7e284860507d61da40f481eb0ffa0d7c3544a73807a1d743ad85e50e3219a418a832713b6126465f48db942617f41cd8397047e18142ff87610ba6172421788db1381284e509804107b200f401483d307aa0e842fe839b072e2aa41008205048e2e6c0e4824c942701041ec803d00520f4c1ea839b0722284c5398aa91592003c3ed4ac98ba600f401483d30b82117455483d514260e6c1c8805901ba1f6a354c6a90e8d29ce1ec8041005200f41e98a7315732f24554c5d30b8209cc22e4a7387b20104014803d02220f52509c03d1312088408882029313006c4c449db8d520aaa4c4c011044201724abc011202125261d085e4906f00f41cd8397106d125e24b88db80fe251c02083a111b5251e20f8cfc91b7107c01e85e50cca19a467886d9214d125e24b85ff0c0a0f642fe803d0ec2174c2e4839b072e104421d842f0082270441bc3d3003a2c6241ac03d0ecb19b42f244978ba61724217807f19fa17fc1ec85fd007a1d843af875d163e2ff41f48baf003a0f54269849719ca19b408784930d32400467c44978ebe1d742458fbd095a3ffc678407f8ec21d7c3ae87510ba617242e086fd0ca2034403f87010dfe1c8c3928721092e1d94284842f163e2ae42aa855b02b6057c09e893912ee165c55d8835175233c241ac1ab0822019c23190288ecb03443b0875f0ba617242e08b6f15ba2c942ad815b02be10d409e8947131201c41b0859702f2236c3c3449780fe194406886ff0dfa1d843af876516de17242e085550ebe1d8441a803d0bca1d843af8497074e2d4a3b2c07f0ca2034437f86fd0b9217041c883890eca04f42ad83291f611d9632880d10e7e01fc4a489570a12119c39187510f661d94806883692af107c5c44949883e31aa41bc5c90dfa17041ec865101a201fc37f87230e4a20dc2aa87210bfa00f43af875d07d2107c5fe8cf1175e199c34c801d20120f5241bc761127e10a40bc476580fe1c8c284875108ce1dbc85e87690c0a18d4390865101a21bfc1ec876500fe194406886ff0ec220dc0aa815b13060d840cb483780fe194406886ff0e021bf43b08fb1214e1a9c5679009074e2b223b2c7e70dfa17242e086a50dba0bdc3b289570aa91d963b083970722276c4ff907514e501fe32880d10dfa1d843af875d0ea217242e08b7b0a1220dc2aa8b711426162c5508adf027a18dc31c84670aca01fc4a481550eca262a03fc1ab066e01fc814476583520d843b248dba17a065a39ec7610eba172437e85c10aaa2dc42b28aa1027a03442c5875f16f61d44853873d0d521a9c5548b670222046c46d898b035a1d960cb87650b7120de3ae875f0ec219445bd8837007a255c2f286670c6e429c36c841f19e140b65b88a1315bd01f603e888ca0331cec3574b93807a40645c94a3f807a10ec80c8a3e821304241ea50219976126468d501d841607a24f1c3d90ebe1d7450e86030bfe278a80ccfc707a5404611081dca0170af40e14a998082043c2e485c10aaa2a642ab50098b9217042498554a007082c0e050018db233c27fec01d15c1055e003800300820e842e4839102ae41227fdd03118ed3fde21d8ff5a0a2134c7f4cb6d201d26b633689ac96b700fc33c8b5a99970ec425b8ccb19293f663af875d0eb60ec40e284b70cee19e461a8b809fa7414424d900e9f93094c0e04cd98746174c2e485c10736403c2ac87b1033a33640624fc787360e24011802904f13f062e785c90926131a7dfc26903d129ae25b8fbd14d60eba7dec4b709150426006810900b93eee00e800c99bb014c0764cd9808e03ba66ad0810f65334e0b180810185333e34c84ad21692e4e51f87610ebe1d6c5c94a418c7e2902665c2b9054932de5428498994f330c16c8d1c993b340425b8d0e9913322483c8d06991312dc25f8c448d830f5436084f30cdd31be64c8829189d318e01e8453018e1f941e94c359a121cec6854c179a2a1cec6884c0f805208f2603c4f90d9d300e21d8410948f08845f94a3f8c8a1d843af875b147e18fc5234bfd99d60f746654bf3803608020a9c39b072e091c11f801b001e037404b800d02a6030a3d6cd0f0f5a34525f7c5730ab52f860608bba97a30a4c32f4bc9805208125ddc3710349015602a830d02752ede328863a97071aa43044b7d8cda154407a84a896ef1ce43234b6b8db218225b4c3d90c4d2d962f8882a96c3) (q (ReplayFast.packedGroup 6 0x194419c8213008200f42e985c1206e0994545835f08ba008c100879d19552a2e3ba8ceb007a174c2e783d9080e182c5f98fc5195528c63ba833919221d843af8b8c944f1d6c3ae85db0e2a148c3ba803d0ebe1b2c08784d309223392510cd1b0eb61d742ed8717064e01b463b49df8bb600f43af875b0e761bfc68c86cb021e134c2488d0690571c54322c523082112763ba85db0eba1d6c2e485c1093a2a542ab81610e2d084e3ba87610eba174c2e4842f04261a1c322863f164d084e20f82128c8b174c3ba85c9085e2a2c322843b008200f43b08a211f8e20aa3fec3d90fc1165681587b48427191421d804106721dd401e87610eba2e246488a27007e28c431f85951f8e277c1e983d9042633ac2f38cf10ffa2d5425f8c3c84271d843ae85d30eea17242178b27084a109c3af8b7b05f617f410985ed0ffa19c43ae875f0ec22dec01f875116aa1a7428282ad0ed216e43f386dd0e8a071412a81be944f1dd42e985c9085e289c545c63f1515289e3ba833919221d843af8a27171b33c42f6862d07b20eb431a8b6b838a19e41d74a278eea174c2e4842f08761d843af85e719d6289c31a8b5393822c9430283ac944f1dd419c8c9100821dd42f38ceb007a1d7c3ae81c5055a20ec34e8baf095a007451383ae96272aa41004a73896e0eba1d4c02904050ce63ba85e90bd60ce46758651075227ee6758cf10ec21d7c3ae85d30b9e17245bd8a1d0db20ff467c810f19ca131c25b8b5487531dd42e985c9085e17ac67885e919d61944539842917ba176c3b0875f0eba1d6c31a872119fa1c541d487750bd233ac2f58cf10bb600f43b0875f0eb61b6433a867319f21b2c7e08a6d03aa27ea539c7610ebe29cc59289c10ce618141d543398ba61dd42e4842f0bd217ac2ed87610ebe1d743ad83391a1e107c3438041087a344439d8d150e2a2b9c5938b2516a61a9c7e08b1a95cf1d6c3ae85db0e2a148c501c63f082110f62ed803d0eb61d7c36584d30bd217ac0878d01193a123219cc41f06710ea612f8a028673194406885d30eea172421785e90bd6176c01e87610ebe1d6c3a88a73164a270417d860515ce2dac5c683a9162614142b683391a321b7436587e71f562c342ca843d0ed10ce617d873b0e8a2edc19c828116bd2dae3b0875f164a19cc1d54b538ec21d7c5928673162529ce3b0875f0eba2c9c4e18601165524861cd8397003a303a3d4c60303811dd6539803d0eea1ea4129892116d61c8431a8b5315012dae49087a904a61dd437e8a730bb600f43af875b007e30d436682d116d6341c5cd86510c6634042f4824f062a332a5cdc7750f522e4e1298b9296d71d7c01e875b0bb61dd437e8a73124200fc61a86cd0d961ea412986710bce17ac54086510c6e106c12684151f5a3eac50e49218f52094c3ba89210ca22dac5c9c637171f106c5c1c24f082e0c54291870a96d724843d48253007a18d45a9c041075a09341ec82651f8e0f4c535c43b206d290632880d1146b1bfc53549218eea1ea42ed803d0ebe1d6c51a85e7124218c439080d10e76346436584d3163124863ba803f0e76172451a85e70b9e29cc26387a90ec21d744908d19096e2d5431983b0924324843ba4a31807e1d843ae8a4114612d36132824c946b1ea43ba8a35007e1cec4908d10946b176c01e875f0eb618c4068873b0dfe28d46884b19904e313a540cd010bce341a3d4ca730eea1ea401e8a811a02194431d863908361c8468385eb192a105421d864b038220ec132820704162ecc5f98cb2950329cc3d485e70bd2341c64a905518891ea63ba89210f5129ae3af803d0eb6176c51acff30d9524862ed803d0eb61d7c36584d312411ea63ba8a731502106c20b86fd15022b7c61a873b007a1d843ae85cf0b92148c3d48d190e42131c25b8b550c8201045358fc714691ea63af875d0b9e17242f58c9b038a0ab43d44adf81a218bc01f4a818ec21d7c4e7873b007e1c8456f85e70bd232640e08a8107592b7e06886510ebe1d744e985eb192e07141d88a2b855a12b434e49d381a200fc3288a2a939f2edc688863d0bce1c8468c47758eb61d742ed87750e2a29cc20b89d3139e0f2456f8d1c93a71dd4539875b0eba176c38a8d0b007a1d7c64f89d30d96134c4138c5695bf1d6c2ed875f007a1b3456ec2d11f96093a4e9c775082e106c807843b14e61d6c3ae85db0e2a342c4e98253049a099481b8d150762179c25b8d1a93a72edc68a85e71fb2346a4e7cd0b0ec21d7c2e785c90bd617a42638d1b1a2a12dc32886d916a521ae01282008eeb1dd42918a730bb61d743ad85c90b82273c2ac871710d60c5402089d315ba17a401e82ab05a22b7c248848f09a612dc8108029040618641ea4adf9a0e3f4464a4add807a0aac15482d115ba34246598d011a0e00a41018651040e2daa56ec7610ebe1d74248848f15ba194406886ad1a323fbc33b8b7a95bb343c6888fef0d5a00fa4e9c5e7007a1d7c3ae82ab05520b44156869d095a123c6848cb31a0200a41018651040e2e0c06849cf8eea148c539803d139e342c68e8491091e134c4e9802707aa41441ec843b169a12dc68a85e71a351dd62ed87750081273e2ed875d0eb6273a567c017166d2b2600d800c9573153c20b496f8dfe25ba539c03d14e61ddc0204a7394e613cc0204a7381e617742ed84ab007a) (ReplayFast.packedGroup 6 0x10a410385ff17b90fb61af8ceb00621eec3af875d07da33c421e83ad075e18d425689ef038910f61f68cf10ba61724217835f19d6194401887bb0ec21d745938425075e1d743af876116f6174c2e4842f164e00c425685050d32199c33186650e7a33f21f6c35f19d6194401887bb0ce20ebc4f286070ce6081c4fd435f86be424464880310ec200f43af862307b21894103875d0382070c1d683af055a18cc31a84ad0d3a2dec33b8cf086bf0d7c1328cab006200f43b0875f03d2081c3128ceb1f8a194410885ff175e2f7400881dd085210f21afc04119561d7c3b0803d00620d7c31282070c460f641f68b4719f10fb60878ce503d60ebc16884b7076e33c21afccab19d60d7c67c821305a22af21afc65101a21cec65b8cfc867313e417542138ebe1d6c60341f995b205044a141cf89e612aa0e5c35f1649054e31889e880a71d843ae890c8063177401881530c3240940fc81d120fa054c3ce803103f207442e786190ba6101c02981cb01321dd40e783ed17b9073e3ba849d02a61e7401881f9039607442e786190ba6101c02980990b9217042ad81cf0bd6084c19c875d1a1e31cc390841f0a662c8219cc761067231dc328841f0a662c7a109cd1b13ce084c68a449d8062054c30c81f90b9e174c203822107fa1dd42ed803d0eba1d6c2e485c1072e0e2438a8717064e2a6417587d10aad07e60a9839700620e6c30c8247008207e4026823f204a1dd42ee85db007a1d743ad839107120934127800d1552414424e871501a907e601881530c3217b41cb839b048e014c02690250f3a1d7c3ae85cf0b920e4484c9049166e29ea0a9c031040e1dd40a981f904a6072c0e08c9083f31dd42e985c9085e1dd40a98031040e07e45ee83ed1922140612b81c087db1dd42f585e9039e33c467584290427194412a41f9808200c43ba803d0ba617041cd8397049a3f1c1e9845d155202f40c28099002608f20c2c00f0309054e0a985e90eea00c4103803d0ba617041cd8397008224841e9845d013e084c1268273017a08f4015824d04ca179c0fc81e9197507e62e987750b9210bc20f824d04ca01041d985e90bfa1d74280865306be07e40f48c8483f307e44fa8aeb10fa095c28481930f060fb2109c5d30eea17040a985e900620104490803d07a611741ea85dd07360e5c12986a3042608f2351c3910736098c06e800f12ba0032109c5e90eea179c1038aa9042614a60e08c988427174c3ba85c9085e107c34385010c82084a280c5d30eea172421785e90bce0e5c1c882cf04a9084e20f875f0eba289451186730fdd07e633983b082a71dd401885d30b920e6c1cb82130bd610bc11f81f900621dd42e985c102a6010422e883682a70e441cd8263072e08fc2ee827302a510f6129863a842700c43ba85d30b9217b421781cf0426343c20f80410d0e095421e8a3486bf1d7c3ae8b2b0c6227ca109c213006217b40e785d30eea172421783398ca2107c12ac7610ebe1d745938b250cea2972109c5d30eea172421787610eba194420f80d1164e01044ef8a2083f300c43ba8041106e2aa412640318062107c1af80310c66194419c8775192233ac2f38cf120aa30f2018c35f0ca21dd43b0875f006233ac843862c806307e401f835f0c82194432a821300820ce43ba85db007a1d7c3ae875b0ea2174c2e080310f3a2c4451289c3165611741e080c105f61b2c58e89790d4e14042c881a906c2326c36f87dd0fd21fdc0df874704aa273a018c1f90eea1d7c3ae85d30b9200c42178b2a80631d843af862d03f21dd43ae85d30b9200c42178aea80630d7c3288b8b03f200fc3208653042601041d987750ea2142401886a315ce3454208873f0a521eda018c75d0ba617242e083ed085e2c4451289c308ba02f4018887c86bf07e410980410eea176c01e87610ebe1d743ad85d30b922d141af86cb078218b450e8ceb083e10bc593435f8ba61dd43ae876103f2084c5a2803f00820ce42e4882b085e2c9c853873b128e107c1af482b8ec21d743ce8b270eba1d7c3b08b7b007e1dd42f690a70c5a1a9c1e08b668f3b1dd41e2c5d30b9210ba0fcc21300820ce43ba85db007a1d843af85d30b9210bc0fc879d0bda18b41fb882b01a2237c20f8b2513822c341e083c516361a9c64d8bbf04122c4c65f48df807a1d843af875b0d960f0420f8b0c90570f642e987750b9210bc2ed803d0ebe1d743ad85cf0c5e1a1c320882b0d96043c1e084c7143e237c5878b0b049219cc38b89df1a3520ae318862f0ba61dd42e4842f0d0e289c4158d1b16d6327a415c5db0eba1d6c415479d83f2174c3ba85c9085e179c3ce86510c5e1a1c5188a3595ce305a518c79d0ca2179c31785d30eea172421786870ce201042ed875d0eb6043c54c8a810e2a28d468a479d8f3a1d6c3ae85db0e2a148c0fc821313b3107c208479d81a2179c0fc85d30eea1724217821300821d843af879d182e2764513c7750e761bfc85384108f3b03442f385d30eea172421787610b82043c2aa879d1a2a107c37f8b1e8f3b17243ba85c1021e15542ed803d0eb61d7c36580d10ba610bc3b0879d0dfe27664a38b528f3b1d843ce8b3a83f301043ba81f9021e289c6728cfd0e4233c42f38a4119d51e761e089d883f31dd467c8a310bce33ac32880d103f20d7e2f3875b0eba176c38b877519d6))) (q (ReplayFast.packedGroup 6 0x121c64483b08e47173c2e484cb00fe014c2e0841d082e1c042ac81611912294a354c0310e4607821cec3eb0cc60d7c1ce80f10d511c8e12f872308522faa39eca71118e03e448c4723806242440f08d0f04a62eda354c48700fe1d742e485c107220e241948c770ab214c418e8ad88d0f1d843ae902c873b0fac331835f000609cc1cb8391059200c43b0875d0ba60e6c1cb839107120e7415d82b9207642440ef81e11892088412f865101da1dec446439d8b9e172424384cb0eba3224538435f84e622041f5835f0cc619ac68380f100fe1c84029875d0b9217041cd839707220e241948b070ab2093c18e841717f225b41ce83c5828624ba1afc3eb00fe1d741cb839107120d7c684866701ea0b2468c8c53065231ec39082bb063a295a1afc07f006200f43b0875f150e1cec56f80f32112340212ac5d30b92268a0abca1714321bfc50a410f883618f2084c60b120618ea068c0530746055a03fc04100a600c401e87610ebe01fc20d80d1082a105c68a84530c4630941ec8069075e32042a78d0b0972315a068c04100a601fc20d841508a6309421d803d206e0994134825119860c540148aa7040901fe018803d0ec21d7c03f90891a2901fe02980410ca217f401883a3007a17943b0875f0ba61724013807f021e03cc27986671a3a00341ea8d1b20c61b6421c8b2480ff014c020803d1a162edc129824d04ca3fdc81b4053878a014c068894700fe04241d6407f80a6421c03f410980a60344018803d0ec21d7c1ec81090c463452029c04107420f143ba825500a6173c2e484c900260d7c01889f72116322420f81ca893329b43178a7083971d7c3ae8b17162a41ec52d405384aa010451f8031007a1d843af875d0eb6174c2e7839b07221a1c029826303920044312840707a610ec0e587190a4610441af41cb84aa0e441cd8263007a072451f83270492080435440538d0e107402083a106be00c401e84990e46095c2f2824f064e1c4c02981cb0e7a316c2978c9483971d843af81ca8e7b00f4018804107421794332824f064e41ac334835f0e7a14bc62f90911ff51c8e20e875f13e61c8c39ec041074200c401e85e5049e19a418a89db1a111c8e3af89f3083a0d7c02083a1006200f42f2824f0cd20c54193871300a614bc4ed8c7a89330e6c1cb839107122c2402083a106be00c401e85e5049e0c9c389849917991a1e20f835e893314bc02942558d0e1e0c83685d30b9210d402083a1147e0d7c018803d0eba1d6c2e08397072203cc07885570932179438c8665062a0b2420f82550e460f543dd8a3f007a174c2e08aa90e7a080422e81130fca1dca3ddc75f197630c43dd82bb14bd1c8e07881170e7a1aa212ac03d006201041d085e50cca0e5c1c882c90eba1d6c2e480f10b8203cc2ab8719093228fc82884d3022e045412a8249040a32cc4138c3084ab17242e08557083a1d74029888f0e4609523c1c041074228fc1af8031007a1d743ad85d30b9217041cd83910f0603cc0788557093241242f287190cca0c543e883d320a2045c08a87bb07ae0814101824919ba02523e8c5c901e603c42e0855706be1eec553873c8f77173c2e484cb0eba32cc65d8c5f186214bc25d8b4916a11e0e3dd803d006201041d085e50cca1dd43ae875b0b9e17242e08397072203c42ab904909960b2438c83150f061f446228fcf1a0d1f461cb839105920d7c3af852f185231dc25d82bb14dd1e0e3af8b4f128229d433c87828f7701041d0835f006200f43af875d0b9e17242e0839707221dd42f2866501e2155c82484cb05922dd44a68b5914fa03f4614852f18891ede2cb8361208d01fe0688041006200f43b0875f0c462ba403f8d148f3b081c4f2478381fa313a12ac25518ed1dd601888348e7b28fc01e8aa904091c9649b897502822ada391c7610eba223c4bb814312711a9e06e80588d470c9c127415382a629b2343c041074228fc006447182f2064c3b3878c87d7010401883ea887b00c43b0803d0ebe422220ecadf0d0d014e3b0875d00a627c4500862f13fd034606880310ec200f43af862307b21f841af405384a61d843ae8faf00a5034602080d1021e00c41d0803d087a107454f8d18883b2a1c20e443d8e4200fc02080d1021e1074328873b214e18da20ec04101a2043c688841d1536343a20ec04101a20e840abc031007a2a7a068c35f0dfa010451f803d0b9217042aa80d11a0214b40ab8c1715be0eda0abcc490eba0e5c1c881571a1e0b2439082bb14ed0ede351841082af00c401e875f0eba198c66740d180621eec35380410ec21d740ab8aa10ca2034437f8b0320c61f5a0abc5c90dfa17042aa87610eba055c32880d11f622dc461a83150e42341c55383b682af00c43dd86a70b921bf42e08555087a0d7c02083a1147e00f43b0875f0eba1d4432880d11f622dbc5b8873b0e7e1d0439287210e46123c282800d0c16055c17d8491127e1b7426981ab0fce1fa48288769037e10ec20e828708e11a9e2e486fd0b821554353835f0e7a019c5f2473d8ba6172421a835f083e1d843288b1e8d4f174c2e4843506be1d843ae839b072e0e441c4852d1a022c2421186870dfe194459346a3887612767f99050887b1d843af839b072e418c007801315fe2bf4123860113750fb60078b3686bf0fb4648835f19d600c43dd83ad13ca) (q (ReplayFast.packedGroup 6 0x2f2202ac51f00a9223e3108246911b17cc4ee48818a9a28a243ec251067e093241bc26d0532093241ac5a70da520ae18f87eb82c61f961a5824e8faf08b45f947d18e761ad23e5c51105611ef6190824e8f770d040ad90488f1317e401487888f7309341b187ad86021d823c4c201060209441b187758eea09423bcc261049d1dd61268761852a0cfc029475f897e0eba3aec2230be618a23adc1fd0ea30d8c128473584b20932391c0210d551b060db81b50036004411080568d5b06dc0d886ab84e6030a1f5c5f507d51aa620d83b08d0f0f6402f46778972123a30cc5f907a5184e240865a8baf006483e45d38a1e173e2d080d08b930a5c569418581ba003c0c285c1812e0d2c82445b781de0a4412645b58d7a290a2d7c5130df114a62d785b50b6e1c041aa8b5e89b303cc27a866b094d131e18787b8896b0944126833f052e098a258c34d0941126e108860c8933144428f8124887b1864309441d801e06221f5c02709f241421e4caab02590ee629086fa873f22ec4cf80f911f1049e2f481da8247048c0038126873b17842ee86248737153420b4397849a0d9412743918aea15ec2544389813a025c14b80ec86bf08ac16f8202806300c459a42d780622932166c03114950b2e0188a2c856300c43de425580621de2109c0312089034601885d680a700c41cf4041859a0e2c165403f801e007c09a86a6807b136c1dc403180a600fc4d6839b072e0e441c48a0d01a200c45838cb3134201a46094031807e00f4018805307461794334804101a231ec5068cbf134201a460f404181a200fc01e803100a60e8c2f286650dfa1d843af80412042084c389824f04a2094c13282550f5a189484882070a5109560298bb7083629ac20a4213807e00f4018805307461794332900f082e10ec20d843d1a1e03565db825313ae0932020c0d5062a095425a84b10eba00fc3ad87190a46010402982511f8e099412780d1007a00c41d185e50ebe1d442e0839b0712124410984d309b2069413c905105ae10ec19582b11fde19dc325864d131e194c32a8355035207d216bc03f0cca00f43af875b054e0b4435686ab04061cd453f42558eba00fc3ad80d5062a1c640e5c523091d035601f803d0062014c1d185e50cca26b42e785c9099603543af875b05561ab43558b5b05510356029803f135a00f401883a30bca1994644848c81a300fc029875d0eb6154c4bf407f883610ec20a403f81a2035401f804103960e6c0188761007a1d7c31183f7072e189411e820700fe0e24109827916ae09347df83c9197e1cec20e42138082014c01e845300463fd20e5c0d5090e0fac01f866f01a201fc029875f0eba269460b865103961c0437f82a91456123a01fc3eb0cc601fc020803f0e4209544e9870105560b44109425581a232ec0208053006200f43b0875f07360e5c312862307ee081c11e81e904ca09a41268c1b04be008c631403f806200f43b0875f05ae18941038255007e034403f8053197607a432081ca85af01fc02982551a1e19440e5425581a201fc020805307360e2412a82530c7a106c20b84150a46114c5fc8279056b0c54128425581a20104029807f07360e24127824d062a09e45fc84530a46403a0e5cb930c71054e1298b8e81ab014c02083eb074600f42e485c101aa114c011900f082a0f4c7e985590f62067466c808501890356068804100a60e8c1cd8391071209e41268251065203c406a8ab904aa41fa06ac0d1008232cc609826903da0b4416c82131a1103460298041074600f401480d1040a080406a8b2d0019035602983eb01a209441c48391008200a401e820506520b4412682010b9e17241cd825503922ae413190d30d52132c644866f0d4a0e5c1c882c900fe072c63740d1808200a402983eb07460354006807f0ec21d742e785c9072e0e4406886a50cc619ac0a9801321a6131c1648c890396341c83484990ee9072e3b0875f0eba1d44390803f14e22d545ac88d90e82194432a82f7035a143436f87e9056a06fa0a9c39707d603443318391008200a402983a301aa003416b835f058e19ac03f87610ba6173c2e484c7087232240e5839d0e4241a40a9439d8ec21d744fe863316a90d7e1f5866b0cc600a403f803d0ec21d742e985cf0b9242440088fd5080e10e464483d509a60d7c39089fd16aa18cc58b435f9632341a16bc02907d600f42e985cf07360e4413190910022072420386c104050346020802900a60fac06a82730b9e17241c8838906be093c19480d10cde153c27984d109490346018909301a20104014805307460354006803d0ba6173c2e490910026004416b8439080e105c1ea852309a6124461a435f80a60fac1d1800d07360e4412a841706be2ae433786a90f96098a1afc3eb0b9217041cd8391071206942ac849b16520484869826281ab0e441c480d506be121c2e485c11f660d7c1ce848707d619bc029824f0e4609cc440807f0eba0e6c1c884170d0e41dc354816704c642443f585310f0707e44c2472386be121c2e485c11f660e441c480d507d6014c20b835f073a121c337827311020104014807f0ec20e6c1c8824f20ee059c354826305ae424438086ff15aa24a432887888d5300c412f9092873b0d7c1f58663073a01fc390848700060e5c1c882c90d5241a4391841b0ee91dee12b81c48eeb) (ReplayFast.packedGroup 6 0x18f20bbc1b7036206cc06180c90002104c04b40f78972304206bc395071e0e641c384b91611034e1ca8399048e006c11f40a7836e06cc0da80a7109a210458c81b70362029c42881b5108206cc426800300020e1c06b80f701a621dc2b78507023e05dc0bd8379032e309c2cb8163033221ea1bcc1b7036221440d9813f10990dde3c090c482f71e4c3ca900d0f0205ec1be812c83331b1c4fd417786ee0de41e4817a81ef06dc0d88851036621340b288790286309a06bc1b1036a0482053c00100062344009800f01ee035c05381b1036606640bb816512e6051c61341998002000c4688013001e03dc06b80a7036206cc0bb8165027e309a053cb9d005a0e540d881b3073206d447e823d014e07bc08f40a7836606c447381b70186029c485417791a2003c07b8b9d01ae00b41ca80130732000c00081b102ee254411e81b70362066421886ab17ed10c60db81b1036601a403580a5184e30e44b88a0b02c506660db81b1018625540518bf682ef06dc0d881b3014204fc5fb8c270186058c1d681b70366106c124809a81af06d40d98897036222bc09f80d6814f029c5fb40d7836a06cc44b83af0ade06c40d9800311a203dc61381650f1e15440098395071e172c0da80d70ce20b3c21888c50cf2234a06bc0f7036a06cc44b81770f1a1d9c3c587c10f0e42f43c78487036222bc26085ad0b6623040cc837b01ad23060d881b5014222ba3c7c003036606c446880f7184e058c0b281b5115e225c2e885c3036e172c62084c9119e15bc25b81770f1e1fcc4ce855511aa029c05488c1119a282e12484130135267637e870f11a60cec39548d5836206cc00180f7184e05942a98163036a22bc00085c3036e0e1c5fb80c511aa1b4c58d40f781ee234400983af036a06cc44b8395071e267246ac1b5036222bc1c38787217a06642cb88d50e2220d24eac5f313a9267607e82c5118903de58c80f692c306dc0d882650146030c5cb49118bce1b8c31440f78002000c4688013001e06cc07b8395071e0b1415b891081ef0e540db81b103660e640da8ba3005a047c07b88e711fa08f40f780c3161a242a07bc1b503622e8c08f802d072a06dc1cc80f7161626744b0823d03de030c5058b0d814e2ffa585c395071e0b12468c1b10366234458588e716322f1a585c003036206cc585831502c6052c5e54b0b978e23440db81b316162c544264b0b91a22c4458e8b0b179e2c3416881e6961723445e381b7036a2c3c5c8805f16322c2c0f78b0c961f2f1c4688b0f162b2c5458f4b21875e03ec0e14b1f81ee0a9258ec1b7036a081c016805f172123460da81b3112e06c446885230006000409084d309222f7c27983bd17a92c6e1b088d4963303e41d74b11800206dc0d88b1081a717442e580d291a306d40d888af000606cc0b288d102862f2a58bc4f505d52c560018001036206d4589c2d1023d2c4613280a701862f12587c1b7036606d44268897005a23f45858265161a0b440f781e7179d2c360da81b10006000408f4b0b836606c447381b7109a0004061890b014e2f1257fc1b7036601d403b884c95fb0fa41ee8ba695d70c0c1014a0188f22802574cd9f07ba3632573c30705fe080a56fc3e9075d2b4e0b18abd8af20622554c3f7003a0f4a341c62506161a0c164439d851e0a4c1ce4aa18bc6177434c869f06920c1c02940d985fa143409790d901b12a6e1d085c50b8e0ff254cc3a50742144427d4a95814e0d740cd4a8b874616042174a8986020a3c0f78244950f0bf436e4a81803204a253fc531091d29f628b850f07a929ee2fc802904ee030c1b68bc894ef114c20a4a758bf200a430c90510a22101a537c5f30c4d29b62fb901a94d70094171820494bf166c22f4a5d8be6080a52dc2210022006c2f485f3155e077c4ab898984060dac17f8030886f006c008898906120c0c21b81de94af097c127498980ae1e6c4c44a538e621c72526c40707a9292e1ba85ab034929062bb84a0947f00040ef4a3588f6408c21c4a318036248417f8936945b0f7c1dd4a2b88920eea513c4491465289625086a0943f096450f4a23849e094412e8259144309c402949758be6088c2f4830b060a25d40ef4a1f84ba17cc11185e904922abc0ff800106c6077c17f80529377097c4dd4a1d88ee196a50cc5e90f21285e4fb86d2941b17ac3bf49bb849a093c1cb89ba93df16044f74a01852202f407549ff896e0ec24fec5bb087127ee2ce87110c5527de1b9836904a11d461b5875093eb0dcc2d349f38e3227c638e86650e6527be258894d094127a620a900f13cf0f4c82887cb8b321f2a4efc5a5177526ee009825f0bfe26644dd81e093b71c8434049d399aa1caa4e7c5f10022007454449bb867a26ea084c6510211270e19381689383093c126836513770a3c02949ad8b0606224d2c1e1060e07724d1c011046607724d0c0110466077a4cfc3e90759266612f80130bfe0c1c0f0498f928e076a30cc0290c3125fe008822103ba0d140ef497989f204924bbc2230be607744bac001040525760149050929b0d0c1274947867a093a49bc957044210de2ec8202886710dc2e38432924300444cc49198e96004c04e81d908fe0884076490d8682093a481c6cd0daa144c37d48f98682025246fc3df0759169e2d3873091b30c3408f48c7803608a40fe48bb8bf2)))) (q (q (ReplayFast.packedGroup 6 0x1e563b981b1036a099405f8b1303d90586128843102c20ce61ca81b1070e06d4013811f06720482218c43100c601a45e54431978a01945fd40ad827e105420d843100e602b41d884b9188d1e4e0f682ab0b67099415a40af80be0164008823e815b01cc29180ad090e123c07b8bf6815b02b421885d5073240f40db81b10ca240dc05780a510b5034e0db81b5001e034c02c4431886216cc1d18073090e17442e181b10b9606d43c981230ece13ec07885f113ba15623c9c0730b6610c41d184870b860e542e583870f2606c40da85230f2a00943e0cff302411e561ca838705d51e4e0788559111a0baa3c3c4d302411d9e08f8123004e13ea218c415083610c2343c65f0c5916ce20a841b07462634218c07308622164626443193fe01ca1bec1b1036a009407882e9023d0de65ea8063180902c60788162815b06dc0d880ad0162028c42a417785a2048a0a5c3d9040e18a209fc1b703620df2039c1b7036205dc1be813f06f205dc3c6814b087601cc5ea8a2d172101ce1bc841300ca04fc1bc81770f1a17442ea83ff0ece01ca09fc37902ee1e342028413027d05de1bc843100ca018c0bb443182960de45e280690f0d10160db81b1200d04fe218813f0bde1e540a5837907460e541c78399070e10140328b0917d2153433585b317e1101609f84310bde1e540a5837907460e3c1cc82cf080a15342a7866b18fe31d42d9c5e50bd2098c3908b82880b0de40a5878700c605dc0db81b1002e030c1328723082a10ec0da8caf03d2081c34383ba827f052c1bc85d1072a06dc0d885d5073206d409f878700c605dc3c687230f260de409f814b0f0e018c0bb878d059e06dc0d885d10baa10142d947958862052c1bc83a30ba206dc0d885d5131a04fc3c3806302ee1e343ca8405059e16ce3e085b300e51f063e0854f18e20f845d042cf859e3332039c1b703662bfc439807312651f065d883e119fd1e560db81b106f20e8c218898d027e052c3c3806302ee1c8c3c685d1072a17541cc81b50f27005c3e0823f00220ff402c413f82960de42e18395036e06c41c785d507320e1c0348065178a2c243c687230a9a2f3c369903d0f261e540618265027e2d8c3e0c5d1036e17540da83fd00bd04fe0328bcf17aa2f8c2e88395036206cc2ea839917220914202821107c223f409f89508f2b2f3c5ea8be30ba20e542ea8399002e02fc5c88245080a08441f08a128f272f3c5ea8be30ba20e540db81b10baa0e64062801717220914202821107c226fc4da863f137910c60a58379072a0e3c1cc8387086201a40328bc5161215345f88bed003e06dc0d880c3018a1e3e132843b155910c60a58379036e06c40da878700c605dc3c687230862153c62e801f0ee603cc08f81f784ca07da218cccd072a0e1c17584308f1b06dc0d885ad8046114c06244318ba2170c0d881b5076613ec09141779822153c5fd40d3803a17440db85d5036a0ff4069805e82970de4218854d036606dc0bb874b029601a45ff8c23063a16b20a5c3790862153c0d981b70296003c04a82530e9631640e282b7184d10c60d981b70296003c04a82530e96324c0e282b71881052e0bb81b703661d2c0a58c1119262ec42188caf04123efa218c14b06f206dc0d9874b086205dc608806918da324c0d88c410e7a104c04b800302c60c541e4473d882a186421ec41b210d052e218817706f2148c2a6854f087a01a461183a30ba2170c2ea83870da61cf460085f90296307433584f10bca125c3658615080d052e0d881b30e762d740a5814511ed1cf61c3838f0732078c13c8aec887b0de42a7843102ee06dc0d9873d087a104c04b8001033110f61ca81b703661d2c1cc823d1742316420a841b18ba08245fd81b707320e1c0da827904d222e421e885c8e7b10c40148198886305dc21885d106f206dc0d985d507fe01c43c68069172e0f7c39e478d8ba206dc0d985d507fe01c43b3873d814e025c33cc41b075910c61bc8c05199a01a4167c54f18c105de1bc81b703661d2c0d8817704ca09cc218854d059e16ce209837c859f06dc0d98071074617442ea8097082a29dc007843b07fe029c57e82cf07be328c4dc8c86859f0e3c2e584a10ba20e540d981b517822e8c5ce8bb5155a2ef44c682cf09a22ee439082bd0e7910c60db81b300e217442ea85b3012e29dc00783ff199a10c45d845b3836e16cc33c83a30362106c2098091018a3ed40118bb10f17237c66645b3836e06c40d98003000e16cc04b4787872a0e3c1cc83871612153c5e547678d56153c66683df17611aae63083df174119e60db81b10366025404d80010b67104c062437986f206dc0d881b30b663384605806300d22f64633874b01ea32340b18315079230e22d9c379036206cc036806b17f6304407a8163062a01ac0338bc5036e06cc3a58bff0b5b0f245fb43798b8606dc0d885d506f211641bec01f01890de61be8395036e06c41c78399070e008c06186ad06f2019c03685ad03322c222d6c395036e06c40d98399036a1d2c04d80970492000c0078163174208f462e8c590412107c42f88bd087b00bc1d6443187be029a1bec1b70362007c06285c30baa11641be837887930adc154437d836e06c4062843b083619121bccce1033306c40da80f311b9065e1ca81b7073206d4007805700b210f411f417b8e42) (q (ReplayFast.packedGroup 6 0x3ec49481b112ce0e3c2e58333067629541a981f881f306d446581b3125206dc43781b112ce17440d3837f2072432c84081311562131c2368ac70a0e03e40964131a1961a5c285813088db19c434581f90ae21caa143c1b710de0a1c14589af039a2b521bbc5c3070e1ae439843538d1a1cca18bc5c3070e1aec3984283850605162e1838702890a0e0f785c3072a0e3c2e58399070e12843998675047e1cc436287ec828b1cc446286d281f7051407d4131805e11b4098816f01b503ee2ca8395036e06c40d381b3071e172c1cc88ef109e0d4c14189430e6619c418b868d0d16245c49e832b05ea03ec2838b8506ee24040e6893f051643143c087a502620afc015802f0372223c49a4377805a0a1c1bb8130862f172c1c781b30506250c39981b111de0d4c2ca85d507322504392903d127e204418b81b3036e213c145850d05fa1d5c33885c3034e0e1c0df87e9115920460d982831286172c1c7872793e21282392c1b30b960e3c25087330cca204438e86758b860e1c4c68730850706c40d988ef06a606dc42785950baa0cc439289410e4e17f4141850d05fa1d540d98395034e0e3c0df87e90dc219c433a82c9122d1c9e17e850d112a1d540d981b7109e069c2ea8399207a24fc14581bf06fe1a5c865871f0e4e1c62462c6690e351c9e0d983990baa40f449f87f50fd206dc427846f0a1a0bf43aa81b111de055c0d387270e5616e43398675031e064c7ef812c8e4f14342e183870e4e22b654386a50e6122560d981b10b8617541cc8387112a18ac3b188c50bfa40f445648c5836206cc47785970eaa06dc42781a7118624fc145846f037e07d43f487270dc1230e2ea83990cbd22563aa81b3036e213c0d385d50d4a22542fe86df0fd206fc141c2830516241c579893e912b055c0d985d50732230a392c71f036616540ab85d50732225438c8725118740f468988ad8ca224fa392c157036606dc42781b1115a24fc31786310e4a241c45f8bc1005e00b449a8621120122fe0db85d50b9606d400c88b30c4226cc02b48b3836e0e3c1cc81b500be016411b8a06915b06cc0db884f036a073430d890100be00b45e048958e3e17442e18395070e225431586f70cca1c6a44ac1b1036a1aec35c812282af170c1c386fd0da6055a3c1c7b50f8a1372320c1b1036625ac0a1892c878b06c40d983c48c3b06c40d981b5112a050c45645b1832605bc0964595836206cc0da88b30282227a16dc75705fa14342ca86de839b17541cc861d2079055e2e5838f0dfa12840d881b30ec61e0c45f892915b215c44b3859706c206d446581b710de1d4c2e181a70baa0e6432f8ad50c8211bc31f8157157e073422c845d013e0b6c2d848c1a17a066a16dc5030a162b341e08ab0839b172c1c786fd09421e0c45f85d50732197c56a863f036e21bc14586410e7606c44b381b312522b6419d859706c206d44658753034e0e1c46088c304f2078c46289af03de2a0c17881cd21aa0b6a462c28b005a0be43288218918706dc43785d50732197c56a828b036624a419d881f036a232c0d88967034e027c13988c30ca207b465a898d197923062e5838f0dfa12843c188bf157e06dc43785d50732197c56a828b0362259c0d9892915b20cec2cb8361036a232c3a985c3034e230422f809f04e6230c39081ed1971230e17889c9033523061cc838708a609e439081b1036a345c27c82e902451e0e0d881b30e0a1c043c148bf836206cc37f83c5878a25b245ec0070a9a0e6c251857b117329f406848af86e609e42fb873090f70a341314871896e21c243cc475149921de0d581af0352212402888e690e70c24433c51b027521861398200830f15e40c3485f812626b242ec29701dd11d61ea847520a1215620b8473201d2136001906490830e8c4bd47c184ea09bc02947ad8d320c2c35043578b7a16fc828835707a11e1e15b85d3838a28bc1544391862a093a0b0c36303c21eb485440d784a21c7413a8730816311cc33683910cda28a42e984a8815b003c7da40a187020c944fb89f280e702842e585c300e6121c2ab8555036606c419380b08143035c2918073015a104c05087c1014202b421d81b1036a05843c347c1887606dc0d983bf09a61e5404b8677178d1e560d881b50002000c0904787874601cc29180650f6219dc61341618002000c3c383be81af17542e180ad01420ecc22f40a180e602840b087c10a46121c3ca80d7091d03de1328aac81af03dc03180d68f8306dc0d8872282c302b420981b3036e025c001800100e6148c0b04379856e07120b0c1b1036a1f02050c0ad08260e540db81b3071e0e641c3837914ee09e40508c0100c62f3c3a5825119060c541e49012814302b42098a7707320e1c13c8073014205823cacbc700c62fda050c399070e09e424385d1072a06dc0d985cb0136025c12980010026003c11e84c9014230ac4e88b9c814306dc0da80a117fe2e8c13484b9132e230c0168866814306dc05084b910c2219c1048269172d028625c81b3036a028410488ff117e1e5458c40a183622e5c4b080a112b11e560da88bf132e00bc4b04379815a104c03983791946121c2e88395036e06cc2ea85cb073206d403880970026003c11e8c87186613245d383ff041212e40538861005e22fa1bccca3015a06dc0d883790f2a2f5403280f118c1) (ReplayFast.packedGroup 6 0x6c40d98167005a01ec07c80aa80f3172c03d85d5085d00be0d881b302ce00b403d8c6701f2170c1ca81b7071e17542e58399070e197c05f8c790e6227cc2508c7f0e7600bc63a8667160e14b44a28adb16462dcc5bc888b065e10d42b8807100d611c2017c1b10366059c0168c790e7601ec07c802f170e17441ca81b70ce21c840bd86f7129e2dfc5bc889115ca0cb403c8b810ca61b6c2b440bf8baa0e6432f85c3072a0e3c2e583870cd2198c33584a118fe1b4c63a8b070e4214b45b88a0316f101ee0d881b302ce00b41c785cb201e0944127843b082e0994129841b00f61ccc63a80db026219a405f4131836206cc0b3802d0b860e3c2e5838718f21cc455689f318fd036e0d881b302ce00b438d80bf82f631fa03dc25104ca10ec1d185c30baa01ec62e827308be17e405f85e50bce40dc63840bf8cca198c63f8aad18f101ee2ea839908360944132824f0b960e1c0f182790f1a02fc03d83c703c60e8c1c7839904c6065c35583ac81b319444de407b8cc62c1463c402f805a06c40d98167005e036403d80db0746172c1c787330ca219d463840db836206cc0b3802d01f2286c06d40f9883e319a06dc07b01571c7c31e407b81b202ac2e1838700f5036607c80ab805a06c40d981670b860e1c63f80ab0da603643818701130d03664b78966815706c40d98167005a31fc2e5838f0942170c1c3898512da1c143698990805f00b40d881b302ce0e3c2ea85cb073200bc2508c7f0cbe25a44c18703131500be07c8b77005a06c40d98167071e172c4f985d50732197c21d81b70362216c055895b019200ba055c73904ca192203dc8c50e6100be0558bfa805b06c40da85c3070e036401687310d861b14091402d805e19c406c81b300f600b40a681b70362052442488c311e20a2c3ac81b51126055c0d3838f0b961d8c4f98355094223d4328856706621cac68987f50be606fc66082f905e207aa017c0d90bbe00bc0d9807b005a05340db81b10292212446188f108de0a2c3ac81b51126055c2e88395071e172c39980db11ea1c6c3b1856706620d5432881311a2614342f786f711e5036601781b300f600b40a681b70362052442488c311e211bc1458759101606d444981570ba20e541c785cb01b21ccc47a85670662036c3b1871906aa194468981310a06142c28688ed11ce23cc37b86150d6e1792098c1b1036a06cc44985d1034e1dbc0fa87f705e20bf43a388e311e61a9452140db8b960e3c399814481b300bc0d9807b005a05340db81b10292212446188f108de0a2c3ac81b51126055c0d3867101b223d42b383310e561fcc3b485070a06143447588ed11e61a441bb88e10ec60bd429440d98b960e3c250802f036601ec016814d0362052446188f113e606cc0d885cb071e128433281b7109211bc40581b51126170c0d383870e621a942f286850d1223ac47985630ca20b6a017c07b005a05340d981b10292202c2e1838f0b960e1c2c3858b11da1d8c39886d30d8e1afc36188e30bca1c6c399869505462382016c07b036206cc016814711c900b606d85cb071e1c9c0db81b300f6050c42588c3125611bc14581b101b61d8c3a980d90b1a18740ab81a7078a1c642b386310c5e194448289251a2600b432082fd0a1a07d43b487290fce1b82016c1b70366212c45f8bc1005e00b4491862111f503e61c785cb13e5036e0d9807b028617541cc80db0cbe24aa06dc07b028606cc06d8909036e212c2c6861d0b860e3c2e583870e621b4c07c86a50cd2190428681310ace24bc3998671150e1f7485e8a9481b7036403d858d028618742e181b3071e172c1cc83870e621b4c352866901f2190428681310ace24bc399867101b62a1c45787dd013e2302098c07b0c3a143417e81b70366050c425846f0eb216340d3838f0b961da43f386dd0ce203ee399871a81f306c40da831706ee048a06dc1b3101a0e3c2e585670ac624bc49386850e6503660db81b300f6050c425880d0c3a06c41bd8361031a0d741ac87631212247446183171256190423780d9005a0a0c47d407b81f617541cc80f9036a03ec46580db15ae143417e8131103e06cc49481b710de06c44b38395034e0e3c2e58399051611bc03d81f909421ccc332818f02e60ccc19b817102ea29544f690db0d2a00ac01689af038e1d3480a8246831f207c0da88cb036e21bc0d8896703660d840c6835d06b21d8c06c8a15150619d4015802d151226ba0b9c18f08de0a2c0fa837f02e6432c096418f8516063a03dc28b0a1a0bf419d807b031f06440c7837f0d2e432c2d8407b867615c4237828b0a1a0bf40fa85b9031a235c0c9816f00f5036e09880fb036a232c0d98929036e21bc0d8896702ae17441ca81a7071e172c1a980db05f20bc417a89af150629540e6831715aa1d8c237859704361ccc37b84c703f21a9455885710a161eda10dc1b5119606cc49481b112ce069c33886910d1a2b1c0fc856f0a0e274a098c0fb0baa0e643ac80f98cbe2b5206dc0fb0b2a0d4c14381b5119606cc49481b710de06c44b381570ba20e540d3838f0b960e641bf9039218a1a5c865813121020d6c55880f9135e00b43498ac708da1ccc37d81f90bfa186c10d8ad5037211bc31880db13da01c413140f981f616541a9828702ae03e22cac1b112ce06cc1b083590ec60c5c54143538366))) (q (ReplayFast.packedGroup 6 0x5b2348c2b90ba505b634888f302da36846ab80f507360adc6b484b11b5105b6001816d01e6354a348c4170a461a44479c3df11db1054471c43b07751a466bc8d7501ea0e6c6ae86911af9056647188e1082a179c21d841711ce056447648f184e609320acc415087628b447783dd075e12e420a80070bb2056405e89e5040e082c1008d4c91df10dc25c8d5491db148c516848f0972352a473c0dd02b1238e46888e2819b000c10489d1019a00da471c4170a46105421d8fe1086e12e45168d5691c322b472888e11cde238c0c8841b0bce39c471782b701ea39042588e750a9a403c472c43b01a9238e4568e5111c239bc71782b701ea39041cd84b11ce9238645684351c5d237684380588f531ea41d64435897210d433b48ad915a064246cc2e9040522b636d841b115a28f42f387871c6922b62f38a3d1cad1b6e20a84170b361b6c0acc00302b2026404b834b1159235e25c859491a303c446848d5857604020acc003082e056404b48d38e4229c2468c191000e037446185ed11a206d40828135018a115429448d1800e000c4f148c381ba000c20b88c30309233e1ef875e919b12e41d74473919611cc0c248cb8b76171c22c48c58876106c06a48c38af2025a39bc7370e351ea63d4863a819b094c0668098918312dc25c8ec4828f051c081446d897211b245fc8691c6918ce1ee81c1147a18cc30548af87ba38d2456d049012615e420b48958a1e1322448c0950132160c824488f84b6093a445c59b17dd221e26982f48e0700a4178822d17e6080c143870290df0f6426982da90db13cc1ea48618a520344225841490bf17747fe447388e610ba42dd00f082a16642ba8558909f1144294484b812a221c04e4831836606dc04a470187ba1c0240fc22700a520462e3845e901b0d144a347f7801e08b407383f900b51fd61b986cc8fe70d8c0294529885614a23dbc45109da0d5a3b4c3630f6d05362ed85d90ed102ae3f980ab11c205244b140ab829a02aa3f9c90f14aa050c4af47b786ca22ea3d2c34120911e26132883103851da62708a7d094d173e80788550b9d1d8e01282dd11b2080a3aec05305be1d323adc5bb0b7a13423abc01b04051d3611482028e6b390c2208e4087db006c1f64729894e1ca4255470387821c0c39a4747852203b239ac3c113f218b2394c57309a11c9e27083f305b51c961b986d28e070a4c316470187be350a36dc47908bd1afe1ec82da8d770ae434646b7820e003234bc3c5091d1a360e1820716960a9a345c8691c55191618786fa8b8310d40ab41918bb6064425685c108e21a2c73d86450d1a39ca322c4ad088227341dd84d3074e1914251468b8d2e12fc25685db0d16134c71789cd1c61170623885c10d2f12b42ed868d89e61a2a2e0c4ad0bb61704345c0f3094d1706256868d0bb603cc25485370a821394068842b082a134c21d83bf0d1506462e086bb0321170634b86b70b8217641d8841b075e105c20a83d90a6e150422585b71832034427084ce8b830ec420d83af082e105455c85370a82117c23c85b71ce60f7c6a2800f0b82026235bc6971cb20ec420d841715720e6c2918e3d0d22397234bc6970d6e1aee3f785b71cf51ae626d848c8d6f39542078e528d5714f420b46a7804e0fcc27483d48d2f1a5c21b8e830b6a0af47194697886e395234ac4371cc51a4e2b9857b082d1a46390831d0e151a3660c84bf17ed11c6238837f1d0511c625b84708d1739cc25f8e2e8d130ae457b4685825600e2341c3bf08763fa233ac5dd0c83003c7f14631841227440f4861d84a62d32058c54d073602c4807461b8ae603421c8c01d07ee0f52152c25307220a92207c3b1081e123a30ac4f9099f009c1ea44cd899e171426645d7864e1c722dbc2b90b6b0ec43408635038916c63c38e308b4f107c4ff45978a5a123a2cac3dd075d16362d981ec8b174214127456f8cfe134c16886d70da115a616885678e721b522afc3df075d157613087bc8a5310b406845038ab200b2263c2b909630c7415444978f96403a238c4bf1c6511be2a6839b085a2912236c6a9082910de247843587620f1629183b98836105a0b6c4bf057a0ec420d810320aa05b4436437f896e12e471b437b882a106c4ff437784be24621b0c5df0d050d7e0008cd285af17c416b41978af6065a1aec221086d05862f5816086b7003c2eb435984e21d6a1a9c85d0b6d0d3e3c488ba867709b439a4337801e1a9a098c50d0261036e2f780da817f17bc05f424380422182120c243072609020e7c0f3039d0cce2f7835e8663006c49b432d8bd225da18bc5e90eb90516012814485f30d2c42f4199804e066217ac5f912b90bc62f88aa885b717e424b42c38d82296a145c31107710a1e28985b485071604258421b804a2842046c57f011907e62c2834e839b148c26984aa838f080c102821f043a28820cbc4c90327173421c41918fde394a0c7c34d0afa12820c6c3a10bf217920bac5eb0586076a0b9c2b9056e38da0b8c55f0b7615720abc4bb091d05162fb82e9040905062ce86d282630bf436f40ab8282245a03dc5f70bc901e638d87190cd2169a017c66b09e212aa016ca1b005a06c40d98167005e02ac38d8c7f00f201ec07c81310c7a2a4437f8701156d04c601780ab0e36170c1c386d281b7179c3718622817f179c37186248157) (q (ReplayFast.packedGroup 6 0x3d476a494f8bce3bca4a1c5eb1e49244e079895e907303cc0788f1281ff06ac0d680fe826320e4098490181e63b2a47cc8f9112123be0798ea688e703cc4a7415981e23a52082c94300da04142f489671286056423984bf057623bc7ef85951c2523be4b3847312e60412239c94302b2260c082894308e6097c126826514ae0c540ac88ef1d6511ce0ac890100d238c2082c9670ce2250c09e8159020a10cc4b582bb008224bc4568deb085205bc489410592ce19c44a1813d12d612fc4568069032205641d783b3000e0f641ef8d7301ba0cdc0828473018925ae0ac8ea512ce03cc4b549679286259c2f5815912da26460328e1492db05642f589911eda097c52b824d062a25b24c8c5eb02b224040348e7a93170194708498780ca37aa4c1c0651b9125de0328e1292d303cc7cb496782b2259c2fe89690bce1e1c767496792ce260c4bb81590f0e26160798f46930705644bdc0f31f29259e4b384b90b2a05643c3896892cf259c4bbc94302b23a940ac80690c6638c410589011d65259e0ac8ecc9287259c2f485eb01e2250c4bb841f12f62ce451e8e9892f7019c6f049779286259c2f480f102b2376c4918f149287259c078897712f62a5c4bb825f14ae093418a806b04ca23bc4a1497b92ce03c44bb85eb04be295c035824d062a3924132890111de3c024bbc5eb02b23c5c52b83151f9e3a524b9ca5712e30c547e7496fa10a295a4b6c26511dd25ae0ac84051d95259e0ac896701e23bb420f896b0bce3bcc54b8e8e92d728f477849699e96179c7a4496781e21a444b38787146e056474a49678f0e258e74c85e71d35258678b85e71e2924de76785e71d99056607981588db73a3c0328dc28b6b12fc49b41598cf2056403286db0b6a17a44afc0f11e3916d62da86db12bb03c477741598b6a1b6c0ac8ded0bd2256e33c8e1a92b301a46ee49559dde17ac78f495181e23c7a2dac0f312a20adc3bd85b492a316d436d8065129f03c474b494581e6372a2dac0f3128a0ae436d81590b6a372a4a2c1590db619e40798944928f3c742f38f1e928b38742f38e1a928738a44808e909283018c740492d80c638f2484c5db0d460c9c542855310f60d3438d434784ca0d1c36a46db925a1b6c2f389090bd221c407880651d1e1704779493f82de2452497c1810fcb0d043f2492d8db6179c48485e910e205646f885c11b851cde2f585db0aa61a8c193841704ba1cda36dc92d125e17ac36d83dd075e12e425b80f100ca3a6a36dc92f0bd624b436d893d88520ec249bc2bb1fbd1b6e25c86da925f2424496892301e20194778492d921224b41ee89370bd624ba49bc909125a0f740ac8933075d24d614c903c926712e425b8dce925f05644668dc2925b05644968e23096e17046e6492d8bd6179c6f7492b81e23a42494c0f11b81249615b8dce828f051c33b4923885228f2484c9091246179c492492392462422492c78702b201943488dce92470564032890b8cf210d46e649098f0e24242f388fa92131e1c4848415087628cc3dc49098836216420d81590f7203c46e088d184ae2eda3eec54d201d19e61ee890a86ef09341cb89090f4a0dda0acc0f302b1182e328816d8422182a0acc15904be000c078890914ae1e9404e841b0e9609343ee816d0cf20e5c1bb80dd12490dde3a5829104be000c13c884b06ee28c440682c88cf317a47d383dd14ae097c00187a50cf202720acc0f1124605b477789230fba05b47a983b300d20564468841b1249249e4568e96924b0ec446f84bf1aa516d625f85b492471f740b68787121f1a4476b48ad897e0af42da47e78aa6403a3eec0f3115a03c42f385eb02da3d441d9890f02b2106c51e47c78f8e1f9a36ec7dd0db9245e15b81c2915b17ac1d988ad013e056420d8a3d122d22b648b85eb0766289c456491d8bb6176437286ca922f03cc48b49198f0e3a6248bc16d0bce1e1c76a490f80d23bba476c41b11d9242e1dd807f1479183636b860c9213000c21684170af20272483c43b16ed240600385b691fb082c0e1461d8382187480e48ef800622160f48207110a0aa2470c205060208021a3c7390c9905b621a88fd082a106c80788e102da17ac2f4890107ba23bc1ee85eb000638dc4f28bb7040e094c46f81d91aae0d1c482c0dd012924061bd8edc91fb23f4471c3dd11c523f6470816d0bd617a476e8c471c6a12dc22a848f0a46105c20d85290756237c1ec803f1aa9238651388e091df12dc1d548e182da17a447046db896e3b720b6c3b302da027c36d841b10b20ecc0b688ef11fa01a447fc0f11d1d23f620d885900d223ee20288f781e23a6a477c5e7076605b420d8a2b07ba216447048e782560402470c0690f7303c474c416d82b223840b685e711ce19e41ec87b9000e037419b81050189239e2f3843b11ce0eec3dcc3df07ba23ba2dbc6ad0bb209cc10b82430f7211a20b6c16d02b2106c46888f7201e148c2db83ad076a124247bc41b087616de5168405076212e46ab4405896e16da0b6c159083623840b685e7080a0eb41ef88f587ba35da202c41b000e0374473900f080a03142cf8529210e00fa473c5e711cd23ce139814491cf238c22a83d901a600fc294416d82b2106c46888df1af212dc2e08d4a82b323840ac816d0bce239c0798415087628b420a843b15d20eea0b6c15911a2) (ReplayFast.packedGroup 6 0x81c1108aab154a01ac6a04aab92423652554c00715231ab4139834e8c13000c57880f11e4104be06a80031072107c3f78651025e2edc256863712a2094c38f81dd0d32081c36b8608950f035400580030bca296c0788efd15e23c8252dc663025e25422d7c95d02df05bc07985af01aa1e340348c111376290e0328db68f1b035408ac00708a61e3453b900f137615d421c847b08fe0f4408a85ac8b5f290c2fa85df02de03cc2fe80d5000e19440348e5508a629dc20d83ad076218dc1ec84ad097e1c7c1e88f530d421a6418585ae9487290c0b780f301aa001c0018b07140e27ce103822113ca0f641f483d3176227ca521c16f01e60354003815d149a282c51080691cc5288606a800300d22bc46088e851376198c509cdb708e224f2505c0691ca905be079816e865f2c140a2832f07d60a4e2d48bba82df01b432885fd1e8e338409e80d5052626ec7088433125e10a40b7449f893e1792503c1df14aa080a4fdc71f13db0ab43504571863a2d721bdc25304950a4e32e8259052609320bcc5f52035035608281790ae2259c1bd8ebf01aa2a243d4c4b7086d03564f680d50bfa17b4082857102f20dec75f8ea312ce2adc2e982ad0376282c03f87a893db04142b8817906f63afc21b896686f715c4082817901e201b474940d5820a15c40bc896701e23a4c2f58ec500da3afc2f48ec3118203541bd496781e63b022b8c0f1020a05e42b888c5086a21a478348c581e203cc7844571918a1e1c2b848e59e7a17a47c4457181e62394082817912aa17042b8495593da17ac2f48f90929f0aec7a048c5918a1e1c07988e50972035423648e5820a05e479e85eb1f1612fc15d8fdf12de381a462c0f3118a01b415b8179020a3dfc25c8146918b03cc2b8468180da3cea2b8c10502f215c403685eb02f204147bf8f8309720aec7ef896f1c0915c679e83e590d23cea1bbc2530d450cbe1f58b05018205120bcc17906ee15c447f80f1065e1a444b1432f82f20ddc2b888ff07ca15c42fe85ed02f20ddc19788fe8ae30ddc0bc847301e217ac74d84b7157e103c0ac43e595ca0562197ca4308e505e63c3817885fb0dcc41a417994420ddc4ae894f06ee17a4489812f857612fc7e7810302020f941d88adf0cfe1a04197857105fa10a40978aab02f11d36105891686ef01b41bb451185ba1d321bbc967159a255409e8511140e23142f585e906ee3b7425b893d1b9923165668a870d222b6a288ca1312ce2b344aa813d0bfa231433885ed06ee296c4cb89450a2210a447248c59426259c4aa8b1b118a17ac75c8c4d13f523162fe85ed159a290c7158aa91189290e5218a910ba6106c1568b1508292c6e509896712aa265c4fd80f3188127ee2ec800713f52c5621d8a0a960b0ba427c8b050c29284e5098b1512ce2b344aa869100d22b6c2f48e34962b259c4aa8a13150f2b340348a869427259c566895514262c542f58a43163301a41bf4b158bfa17b45668adb1627082c55b4adb80d238aa509c955140f01a40798ada92cf25544808a070372296c4b34a0792aa240475286911d9e179c7668a130ca2290c54884ad074e174c30382ad140d2c460348db886ef097c1bb8a56960f324c4fd4b0584060154091495581e62c1c4aa8b11097e0aec7ef8acd00d228845824b11960e25542f580f3159a28840348e8292ab2c1c0dc8955097e0aec7ef80f3144225cc7084b0781e601a43c38a21160d25565108954961f097c53c4b0d8bb21c0c2f64b0b86820602288c5e90bb2001c82883d3082a1f2c288847b0d82101a583cf47159a3952582c9731b6d2bfe25f8ec095db12fc56f4939842a245a406c80d15ce0b120b7c16f12712ba622b844f01a12b960dc85fd0bda107c3d485d30fde06ec50848bd800e176482884750bb622f21f2c3e5097a0eba45ec45111792b6e7658acd1c6527d62a984168ebb09b43ae461d841618722ebc9f50aa6175a56cc0651b692b5e12990028ebb09c43ae4ad58ca239c2566c5d9000e2932563c4d30a460f5420b83d908360eaa55fcc270bd23a642ec800713d2035621d80d493631c7c4d84ab7942210da4f3c84f0a8e14f443048c59856176400390370876279c4624ab188362db420b4aa998560994134834f1d411c0e3818390952b14bc1db4a91976e284c0dd85d295133b142f38ec2950f38dc2f38e34950714d43df8c6518d21eca53ccfe50499296e25b8a4293cf279c20a484fa01e213c20b469789ce0fd41ea40d58d2e03522e0c4b70b8124861f489e486630cc44908a5585a2282224bc78d092d2936229878d13d1290e2ec8007146329e41d74a218972176450ac00714f22332509c5d9000e27945088a78940f06ec50347cba01e1f2c20a4a11895a19444f2860903860e9c36b82ad140618da505c4ad0ca240dc06a8265074e09343038253140f1b5c31c8a038e3e1a724fdc9e913e70d3c4ebc43b13ad234621488d093e33e0c2f38f8093db3cfc2f38f4093c71b5c39c86ca93a71b444e4c36f1069231680788c5082d1f2e20986190f960bd24dfc3f309ce0f5224bca7708a6186424b82f49367112472949af860a1bea4aec0f312b926760788eec932f03cc75a496d81e63b524b5c0f312a120de41b865c92ab26142f58968929f03c407989549287253c2f48942929f253c77849679d4a17ac767495f9d32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31f2483c90700d625ea4e9c0f11d3d23ee08a88fb080a3b8c47d8a830be2274c2fc8ebb00da3b4408a8b131dbd2a0e47d89d300da001c7688a4d00d238e24e9c83911f7045406a800b0bea179433188fb00da10140038ecf139329340348e3691f7035400585f50bca198c47d8114920f14b41dbc41f076d1f4e1058a108f1b1f4c0f6471d822a0ae424ec0070d190ede6018007093904be4e986ca822f1b8c06d8629053a27e208ac71d025e0edc25c806d022a045c2fa85f90bbe29fc541878d0972001c4668437091a123c7eb806907b23d3c2698523062a394c1e8845701ad1e3621b8f308e3b04541db81170be217d42fc85df025e3ab4754865100da3a947508fd715ee0c5418e82ad1d5e1e342478523201e241c38e478d81aa12b425b8eab0d3e1a8436b871f0c0e0e9c31b452799ea26ec70b442598a226ec6e84115876e045c2fc812f01aa109408a84b900ca21a424785230762106c20b89c9029e3f5a08ac00301aa109457883b7022e01b42fc8eb3022e0edc2fc80d5022a2c72212c3b7022e17d409783b30f1a12e443488cd091a123c27f85870a46149c26f83b10f8a106c212841719ee33cc3da478d822e17d41db806d1da201a43c68e38950710dc7a643b7825e0edc25c81170be217d400388cd10d2123424783d909fe134c2c3852307620f4420d8425084e10ec20b8a0716461944323873b01e22a0a503c0f11e310ede47f81170bf20edc08b85f5107303c474e43b781aa000c578892a86c312cc25781f4822f04bc41c812f022e0d841db80d502ba281c7568ab71d5e2c962988570940f0354005901b0cc63abc75585311fc10ede097883911fe0d860978839025e045c1db8007149a281c1b08b1d80d238b253ac4291b89288638f86a086c320e406a8007000605745108989155e17545e88360944304f406a815d0006001c5238a21089629d4132843b149a40dc566c0691c6929d61a78251049a21f41c385cb06520f1c3898416944329d42ea87ca940f20e45038007149a03546178e2d1376018c6e24a079072281a1b0c98904460e3c1b081de940f03540038003140e262411183990baa0e3c0ef865f06c20572503c003000e035452387c7140e1ee208bc3b7025e28845668b25163a21a406a800700062c9c3dc8989044617542e186ad0406117408b9050964f000c00380d5148e281c3e3c0f11a911b7e3e386de964b04bc1db8a21159a2c74434892a963b04bc1db8a2100da2b36566883916392c8e0788f14963b000c00380d5148e35445038ecd18722622573c47510f216f422e4acd81aa03c4563cefb00ca272255fc0671bad281e06a800700060fa43ce8a06948f1b04523495180d6019c6d849298cc61dfa1dbc12f12a224a41db497b81e23932494c007149a20e44bd80d501e2309c71489bb00c624a24bdc0d502ba20e40038a4d01aa002c001897b085201a41d8837f15e2198c71c497b92f63efc10381df0bfe0ab45788dd10962406c6e9497b97ee26ec6d5477f8dc61a7a1dbc951025e001c3bf883902b2107c078897b076e3a7a4bdc0f10016103c25b87ed1d351dfe4a8812f000e25ec06a8839157e002c7698531063a3f5c768848f096e1dfc7674abf90720354005800320362bc476843b78a5a0eda543c25f03c125464a88a8711fd2ade06a800b000e17943328eab096e1234563848e952b216c8284a87944225440038ab6944325440978ea5083e23fc0038a94942b1b8c365497b883e2a524a8c12f107312e450a412f825e03cc41c85f90bea17c47a88f731f5203540018af0907303cc09780d5107225445108007000625ec4b64a21907223ba4c2c06d08e525ee4cb8c411311254641c847312a220e407988ef03c62afa4a8c951107211ca4a8c83900da2402489c117040520e64c2883901e604bc06a8007000625ec51089511225288606a80070006288452680691cc630444c44a21800e29340348e80930b0354079883912f626140038a4d150e09a40f48063040e17fc0788ddc930b03cc41c897b01aa001c510497b800e25745268a0a907320e4079812f01aa001c001898515ce25ec036895181e22c7241cc0f3025e26144bd80d5000e20e420f806d0fde0eb425f83d912a20f5456680f109a63c8c27c8f21163f0b643e8483999c220e403289bb1c2125ee4bd806d122526164ae806d1309063e34f818f0d352c7663689891df92c6e34f869b0e5a132258ac3ef0cbd2c1e02987c1160b0c8c1254ae79f2a33844c48f6895cb0c7c130824a959b002c4ee4ab780d229347154a4792fe291c11089570406077c146836b15ce014a52dc4d30fa127ce15d89da93132abc11181df131207724e4cca9137637e22d7c6d10d962724828412f825e03cc2d78a5b0bf203544f98207044224846a94a5b88e62adc52d8abf81aa001c75a8a2182ba29345104ab78bea03540018eb515e23b6252dc06d1d9518261b487308b5f04bc477416f8b0210e2097c16f025e03cc2d780d5000e18242fc89f3800e000c50346098bf227ca2d7c5f9000e2c1a0b7c16f01e616bc2fa895d0c1203c477e460981aa18222d7c12f02de03cc4ae80d5000e057452685af195e398c4dd80631bf516be06a8a5b0c1104be0b780f30b5e177c097895c955726ec12f8830950f03c472245af82de03cc2d78a8701aa001c0018aa9140e) (q (ReplayFast.packedGroup 6 0x1ef4066d00f00e61c3c06647bd8876113422a83bb07fa03441ef81b517c60cdc5da47a780de199432b477f8f5201bc06a800b0efe3b8c3c88edd07ba082c4f24797821e17ea3bfc00b1d7229b47714331821e2d3c08787a70efe3b1c06a810f0f2e10a4751806f0016000c21b84b71d8a0eb457890411d6217cc7618bb707d2094c1988d4e8f4f043c5a7800b01aa01bc08787a91d8a410433287a71d6217cc76186510cae10dc38f85d3142206ec31c47a780160354037810f0f523b1482086650efe078c2fd8657086e01a439785d3095a0ab434f86f118663b1c7178fd70f820ad23bfc77f021e2d3a3cbcea3186626ec6e3477f821e002c06a806f14da3ac43cb810f0016035403787911d86000c3288ea3186626ec6e384290c76094c4d287bd0efd1e5e087800b01aa01bc3c88ec3086e12dc3e98ec480f725fc360822112ae096403d475584760c4a3a9cfe71d991c2e6238ea913763732066c7c104a101be066806f13a612e421b840f01e23c6a374c20b03d51b761118a5c80df1b74374806f0972033406a80f10fde267463389bb127a376a374c78700dd1b7621a806e89af03c4783427785ca09dc10244d5885237f219ac4291bed0afe3a987550e1101be15f80cd01aa001c001833511fe01bc41c84db09ae21d457887c712561b04110897f067624c403dc35900a501be06680d5001601bc495807b09ad01be35280cd057e002c3c982d309ae19c44c687b91fce28f449184d5083e0f74513865100de1b7430344d7819a23dc3d4897a866b0afc06680d5130a174c15683351072136c3e8873b2032123415187090dae12b45014335801601ec4c6892b0c3a1ee215fc10f019a066e0788e92819b066c066813d00da01a426b8335057d135e73f84351c750cd600388328337066c066806d057f019406a82bf086a3d3c67d89bb1c310afe7578c551376374a0cdc0cd03361e1c75e419b819a002c3c985d30c3a1e1c16c82b91dc23b9c4c68ee4819b2d240cd80cd01aa0afa0cdcb490a623f840cd80cc857f14c418e80cf091e0aac25689fb00d20b442ef8663042e38e20cdc531063a033c77185f7055601a416882171c6d033606686e9063a14c45a480d5019e2d5c75d40cd8a6219dc0668b530dd219c418e8531091e0aac034806509660b4c16a82a915c61c2c3e784d7066a054415f819b0f2e1e9a066c9c916a614c418e8ff10dd204f406a848f00d201b403284ad13f60aa43858663055a1c7c7688e390d3a187476f86ef18a2374446180cd1ab12d66331815c8dd31ba42988fe10a6219dc06a8eab189a01944dd8dce8dd3131c4e4831d16a614c409e8eb91fe20aac034806d1dc601946268e3705a23b3c3868dcf15c61ce4269861d0d9e3b7437488c3019a355a461c00701ba230c294845503460312066c3df11be106c06649898be626225abc66316a2123a5aac6630dc61a625a9c10f169214c406a831d164a3f842478ec71d8a12b433189fa96a312b44fdc9fb05512d3e0368ebe9697081c0fe49fb93f61c2a03dc66300f520ce234827310fa0934194825310660d625a4c4b914fd2d162208ff8967717cc1168242966b14c47c34b2d89b62b8a2ebc5d715092cae39d870693db14b433b493f85b220a23a0c4bf127d1cfe1038b688cb317c47ce437586ea1cc22c6c2d90b1a3f5a32bc0d5086e174c25689ec83eb195c32c87410e7e07d2594c64f0c952c9e0059040963b114c2364b198a4619da589c2d91fb92ade0788efa822b198c08a4aa980da01a473b4a959e2e01ac7244a8380ce01ac6d5460d855a183434f4a1b896e28c22d7c5f50b5d1f0e3e184de930b26140ac88f70a5a3f824e4c2b7096126163d488f692f705642d388f692db15fc2644503870e172c1c783290a050cbe2fa800701e20cba483c52f1ee123ee15d84b08eff27040ee47458bea002c80d471d87d226f2329cfc904950456371877f0d3615f4264410f822a1e1c087436185723b5a087c10f022a0d842fc85f50be2265c1db865512d90d860878473000e0d844808a4d00d203cc71943b781e63b621b0c985021f0edc47d811506c2177c2f8840500da194c16c871d1fae01a421b82a7062a0ab40878edd15ae093a087c4ad022a03543e986a11c6a1c7c1278a7704a6043a38ececd0cab082c7eb831514360702329c115076e0d8403684050be217e447d8eb31d6e2c9446884371d72284475e80070006081c10a8c2f1b8a35344f383f5026a01721b0c3b7027a23ec243811501aa002c036836105b2101485c85e50f96194c332871d08a601a471d4653800e27221b0c3b700da04f447d8487022a03540058405164a17943e58437120e199438e8c550876114c75e8115164a12741a782b3055e0994325864d0eb2194c32a87430e8a0d840348c20920f001c06a8115076e01b447d8405164a002c2f287cb149a2c6421b47cb9d9e1994769471d800e2a521dbc115076e17e42f88405125623dc3dc87d30fde10dc0ac43b791f61c7416c8007076e05645268fdd01e238a21dbc11501aa107c1db87ef09120eb435983d903d61b5c103820b0c521ee238ec7cb12561c7447b47cb81aa002c2f2866511f604544958aa9120e056421b849d05660abc4bd87cb01e2309a3e5c7cb0f1e0d3a4bdcc550f960d3c21d82650c9a192c3a987430e8a194c32a836101e2) (ReplayFast.packedGroup 6 0x23ac029836b04262d6c40048eb84b6039404c480190ee041c18188010bc6198c1288ac906d60baa400c1af03521a842c281f90032412400686a3148e2002474c1ab035e06a4451c8491016228a43bc1a7020e2d5c18181ab03520b1411780530fe60dac5ad8abd10ee23ac1d388e896b7097c1254abd83022af40b5422f84b208bc0ee4b578032041c0d581af03522d5c006880b011220025abc88d08652d560d781a9100200325a9c34b00a60a5414b8056969f17e447b48ab835a06a480f88aa914700ec00644c5898a0e2244fc1ad035606bc0d488930086212237fc1ad0356227c45186ff11491fce17f87f296970ba40128202965317c42f24b238412070a590cb211dee3bbc2968eec9643409c29985311e8d22e645c845e95eb009408f4af3885237e2483c9071eee3bf42998f68920f241c298852d1df5241e4838f048b9f1a4c2e7447788ee2f42559c5750826156a52eca5d02e12ac60078ac895231c847794a7594ea2bd475a4a75897e12e47ba4a5d8ab215d420a4a4d84f20a341274a47852e021c1314a11804207f2506c29f01d5274e59080388713199c25440b7812e11e405b8388937f177c20b84a9095615ec2e7c50f0b9d26ee18481248927124c44a46f38de61484092812106da0baa4cec52d0e0d262617f83050d3526161f78ab30c4525fe0b1859f02d125ee26986d48baf175c3f349578bea2832495c8550b0610e2484ce2f00c6371a3efc6e10a6a1efc3ef41178bde045a3aec5f70eb901ee00d807a917b22f444047378e6e24221afc00306bd0b5e01382d68ecb0e8c3b248ff8746406a47bc01b148d11be336846e86bb0e4c1ae451180321442461c5e716a922ce1d287648d2f17d434b48618be226fa3fbc01b0fed0cde00b83368d4f17c435343918be20e4230ac5f50c291e8e00780dd002e016a107c3a31f850836107820d0f45213e4308549109d079e10482ab062a094413281e690c3213c29f8860911b0e8c006483987423f0a419c4b91c6120c62108e0e903f38ac0088d348fa72b7c69e47cb89720adc7ef47c780262aaa356c48115e509de2f9824300421ab413b822b103d16de01085b68f7b12e4759407f80fe0eb23d3c5e70e051e5e2f489888e0717cc381477f80522a423b0c3a311191d5e2f9822d0ead184601085f30c211d4e0328e0c8e5b08dc357c01103bd149e01486ba89af0adc76743fb897212dc7674331874226320cdc3a3218d06562298194819b008c526406f87f612e4037819b0662033443486b9140d0fee037819b066203340ac8b45107101be0668331033601bc1fd8869019a0cc40cd806f07f6235c59143fb82b228dc3dc40d79652035a0cdc10f019a066c198886909ad01be03780d500161e42198c435019a043c0cd806f01aa002c3d488f720820cc44958a6d0be620e43d387b886630cc42c688388663035400587910cf21ee2084c3fb007d03360848331019a1abc032806d097201bc06a800b0d72149c3c880d500062aac385c8d71c251abe0848331021e0354001806500da2aac702460f9e92394c59d8d72884b01b47a64331819a12e4198806d00de1ae406a800b021210947a6879111ae3d22212c0cd09720adc0a3433180da0424066810f0f0e3cea084c435019b10941988109019a183c5a284db01aa3acc3a98007000630e44c4460f86620424066842500da3acc75284db00de1bf406a800b0ff6123476787cb095a174c82082ad0be61a7c76686d707ba1abc303863f007910962c681098662109408480cd01aa01b4766806507ba279410385ff1b91109630780cd00de0354036800b0849183e066860f00da3a92307c109019a01b430e8ecc884b3b445368eb28213033400580d500de1e440368ed081af0eec39f81e8819b0cc406a80070006042426d8425019a035c307893100f61dfc43a8d548c1f035c00580d500de109482081090d4a1e5a06bc0cd0016035403784252082199419881090b1a136c35280030be601a471684910a46105c42a900f08aa035c18a832505521cc4156871503c21cb41e340cd80160354037842520820cc4084858d09b6033475085f30efe3aa2212c3310ec2042606a80cd0662183c08484251d59042606a806f0016000c3c88a6d1d6e3a841ee89e5040e04242ff8a748c1f0334198806f01aa183c385842580ca1092385c0d50016000c3c8870b07ba23b4084470b81aa0194385460f81aa002c75687911d5219441ee8fe713ca1e4c269860705a2079436b86490e721b3a066c33100de043c06a800b019a1a943de90410c1e01a42fd87c70f4e38d23e3c27308d2093418a8253000e195e15582d116960702307c00b01aa01bc3de90410cca0cc4066858d09b6001c00185f3086e195c03485d3095a1cb424888751c5a0ab4291869f082e2154807860f0dde10e422a80d1106222cc5d247bd866203343b0c58d0f5201bc75c87611dba1e9e26d877f956228f23b0c0070be601a471b86118d5a09cc2348243049a0c941158760819b0cc43d380cd0cf23b7a066c7a7066210dc256800b01aa01bc3bf90410cca01a432b80651c72174c397872d055a1a7c37886110c1e1bbc066843b089a11541dd80d107be06d45de8c2d17d91e9e1988437095a002c06a806f0efe199408780070f221e9c397872d0cf201a40328e350ba60ab434f86e70dca))) (q (ReplayFast.packedGroup 6 0x9320a1c1b703660e3c2ea85cb07320e1c217809704c6269a043c5d50ba20ce41d9842307fa12d409f8395036e06c41cc81b5023e0ba404385dd0bd6029e11f805f016600340db81b500be029c07cc0710029021e0d881b5096a04fc08f81210d9223fc0d881b5096a04fc08f81210d8e1b2417485d50ba20ce41d9842307fa19942e181b30b96155c8208715000a2a2c0bb80b3010e20844078823028603e2211c4b5027e06c40da8443023e0ba425a813f088617bc2f3866506720ecc2e885d507320574820800502ee0ffc32f80da82ef06d40d8812109a6047c16884b50cca126c0bb84230921110e2f785e7096a0024820413f86720ecc082813f088614cc2f78b268a6717442e1839503620e1c0da84fb05d6048a221c00b0be6410209fc5d10672041433283b30b860e540d881b5027e13ec37c812314aa2c6a09fc06f027d0ce619c806f088514560398164888714cc6198339088612e428a4443836206cc00f8c0500e601a422145858ba2170c1ca81b1070e06d427d82eb004a048229ac06b180914ce0d881b5004e047c58085028a5f06c40d98b9e8a2b06c40da90b30241140e039802c867306c40da8ccd0672140c168810f15e9140e620810f098a0ce42fc83a1036206cc15382ab056e0c5464981630fda12d2262cd051236310225ac5c30a050ce60878338893700642e8839503620e3c0da811b02420b4417486bd195e05dc0088c93058a1ba458d85e719fd05de0db81b51fd6015a09fc0f118da002c003810514da06dc0d88caf00d2304409f80c3087609940bb4495833213d466b44458db2126a20ec449083a331a0bbc1b1036a0efc0f684d302ed110e0b28c608153283c43180a912a5108e6548caf0a5e317220ec441088a3012205c44307750f362e181b10366172c0b28163064e1552109c0250ba2170c0d881b50742002c1d28af502420ba427d409188360244037821301e62ec4037810f0f15084e0038003042502461e3807301210f1e2ea85cb085d02462ea85c30746403c1e38091001a007c013845e878f17542e583c7071e0e6413142f98b8617541e6845e8497170c2ea85f108bd01860db81b100c102ce57e8bb507be3342030d03300c22194059885080c306dc0d88060842706dc0da88dc835b009c4bc41ab8bd21cb20d4ca0100bd069e101828f0409061e20c8a41098a12820c1c5150a36129a0c0c29b01dd05862f4849482ab0db4092411b8032047a083c1071e0e2cd47bf4107820e3e3c2998f08820f14bc2968f1081d7102c2b280b98f661efc29a40898f421fa2043c813001900ee01d81ad035606bc0438089107a058407580dd017103ae0b08155035606b40d7803b011220f440180870236227400c835b001a00440238897030203ac23f84791132105444d83d1020d06060d581ad035e20f40af831f0b920604500824c830306ac0d68897113a226c80783d1076a10cc5e98cc5084622620b0c113010d03ae075879f0522092a0aac1ab035a06bc01d8089107a200c0438161022605520b0c0dd01ca05820aac087035606b40d7803b011220f41b680b91496069424288a50b52228431f889a817306ac0d681af107a200c05c88c90969041e1da8bd308463312044c08706da060c0aa8089020e06a40c080b906820942083c1550306021c01d81a701122c2c0834089810e05540c1836d007606b406e80e5011206940b0859f0b520e8c4028809100e102c604806918c905560c180870076069c0aa81871146041e1b68251052202e43cd801900ba0c040834187810e060c0d3836d02aa094405c8291001e03ac2e3841d0716041a0c1c0870306061c109800f125d084e01d81ad035e021c3ff8019022600320d4c1a50b761eba0c3c155049d060e043836d0076069c0c1800f030d060e043836d0076069c0c181878032015c1808b52830706b40d7834b0022107413182f90b0a0a6442188470c5e21120b0c36d034a006408985bf149e0032043c1ad007606ac0d4889303060d04043858503f20c9c8244087835a00ec0d581a91126060c1a088b7010e05844d688b082c300ec0c181a9035a22dc04381ab11260d040d7883f034e061c4548297148e084c3f98011060a22ac0b0842917cd061e01d81a9035a18d445b4087835a06ac0d48893035e20fc0448087116218d44544183807606a40d681ab1126060c0fc8751035e20fc0d3824f020e094c1a58087148e0c1417f8301002222d44d088ab114e42a42f48be71a1a10a4300863a830700ec3a881af035206b441f81ab1126069c12781070696021c523830505fe0c0400889a12152060c2ed81ad035206ac44988ab0e362f9c0c380670e6e33b20c1c5850e65041e128824f05220d2c029403b82160c0c0d581a90076006408386b716aa060c405800c890b121450641838afe20040c1818906821faa35bc89f011a15fc486841c807706bc0d4803b0096010c42881af0352215c44f86b70fca107235bc1af0352160c1d38852807706bc0d486b710ae205401d480181ca021c109824e8d6f1adc42483a51001228e043824e90ef0e9407a8fe29093212461f84bf1a05212625b84b918951ade35b85dd1003041c7f146b7835606bc0d488011092202c01dc03b0d6d20063f2810710ee200447481890b0a1a8400c902e9003041c0d581af0352228c18181a716ae) (q (ReplayFast.packedGroup 6 0x11041dd46c988520eb2363c4e907ea133a03fc07f07751b062a989c28d270f7434946bd9e7a0ae47c546b7947a0eb4349c3e91b1919ee2ed854f0cf612aa059c5db09ea02cc26c464989e61922347c26d00a5034e06984aa8cf7176c2a7802d0951198610a86328c93176c255802701a5190e00c863f81e22232166c01b059918d62e6851305b6117a315c59b08b9187e19483650499170e2e184188c3701b44c146178bb612a22cec3a5074616742aa46018012002c2d485a10241175618780528ba30cfc2e7c32500a5172e14e861f0cc10bde17b86e086af0ffc22b83568b870d344a645a58b3e06922c4c4890b0e1e0a2c2c84d0f61155e2bd847b01a1022e23f808a84ff1d6413f44ed89da03cc3b5859f024114ee19e836500a506c612c81b103b114d63f38553064e01e2299c33b00a60c8c109418188f20602297c065125914a60d0819d0182094443e83288a2b0df442a84f3004e114c22884a50d260ce2287cea104223aa2281c20b1a99132e47a8d70898b169427d415582aa069225ac8711ea612fc753449b856e3a6a24ac2b705723b7222dc3f70c2903ae2c4846101d5110e1b580308863166c1ab44238bf20bd423a859b01a1029e09081290a36029a20ec01f033a0482057c01f015d0f36013886c878f04142f242058be2009c3bb81cf09e60584353859b073211d429d80d0809b0ba427c85f507420bd416d8029040a0ea4006804d078e21e4310807305fa1b3a1e3c5bd0a3a01cc39286ce845319443244225844a08a4029439f873e35e415d8d4a873f0ae415b8d568733129c44584aa872b0fdc00e805a871f143c27d438787ba0eaa016c02d0b9d0df601689be869f00b43f94339805a22e217cc02d109d0b5e0168796859f00b458342cd805a1d72165c02d15d10ac601689e684ab00b445e40b1805a02c2125c02d0a51071e01681c6847b00b45504213805a288a0dbc02d0f8106d60168a1e836700b43ba41b1805a27020ccc02d13d105de016834e806300b40184161805a0b5a0a6c02d0599050e01682ca824700b4158411d805a0952068c02d01a1014e016805281a700b42ec90510b3611d4253814d0c3503262ec87210cf6278c38340b38bb2009417482030da2185c187868f0a321bea045c08b10b902be0ce8ac501530484053c3030275025e1b580c8812319b4251408780220582039c6690da1018621d88da805b00b4030819901e606c40da807315ea0ba4043806918c2027c66b84870b8606dc0d885d5070e029c167855108b6336c315841d0e7622245564087836e06c43918c0480e7021c00f8061033200b465180730122025c6028ca30b8606dc0d885d507320e1c13c845f04d202a204bc02d00c206640438ca300e603cc2438395070e047417588810cd6336c25590b9059d021e03080f3072a06c41c381b5010e0482048c061033200b429a8cc680e700b403081b1036a0b4416c8495024500b6039806101e60e940db81b3071e0e1c0168143065219b451484a909ea05dc05780d3012202cc125900f078e025c21840b38ba2172c05940d380c203cc33684a9074a17442e585f30167277426840af80c203cc1c781990ba206dc0d885d5073206d41fe80b3023602bc02f86c101a607bc3ed417780c203cc1ca81b703620e1c0da801f0e4629a2059c061033202cc0798387071e00b40a183291452134c1de414380c203cc053c1b103660592048c06101e60e540d88387036a00043ca8087962e047a030c0a700c234142e88395036e06cc1c785cb07320e1c26582c918820aec043809118da1d2c3a08b08812306c40d98176810f029c19c8087012232bc2e580610ba2132c1c783950592310468282bb0286006464981b7036206d4805820700ae000c08f82d10989050e6498143176102461be80910969050e1ca81b3073206d40f18209047a0e7a053c0a7062a140a09fc4b70abd029e0a1813f00320094053806106720ecc2e885cb09963f3c1098fd11855084e5ce8387071e0e641ca90130ba217542f483fd0166091462384b7042226da0a1c13f0032007c0128007010e01840d881b30a2a0024000821305f2050c039900e8287084c1cc83950bde09141c782c903be050a09fc06f027d084e80d84b4827f021c0d881b5023e04fc25a81210d8e296403085cb00e6291209fc1b1036a04fa053c1b10366029c0bbc0f10a2902be1ca81b7073206d405740a780c231d40538061086a3132057c019015d029e0368cee812306c40da821305d22bd40828a6c810f0ce41d98533010e0ecc2e181b703621754391845e810f0ce41d981b5036217442e184fb02460b440438fcb0059021e19c83b3036a06c42e885c309f6048c2c280f105a2172c2ab841505560c54048824e80c30ce41d985d10b8606c40da806101e2021c03080f1036206cc0b18327036206cc03080f1014e059400f837d0672170c2e581770aa9029e030837d0cc603c419c83b3036206d408f81210d92029c0ae83cc814f03c42e88395036e17541cc81b50bba17ac2f383fd014d04fe09084d30a5d018625a8339076617442e181b1036a04fc03080878b0a1d9a030c339076617442e183950baa0e641c3842307fa021c012801f003202cc122903d08be09e40308c01172e305410889bd1326190c4da41778766170c2ea8399070e117c13c84150122) (ReplayFast.packedGroup 6 0x1bca4fdcad302d5138627082ca93f30adc71749e98cd612a4016883c93cf1174315847c935f1b2c4d786d493c713cc079802701510d361a68a41082d27866c18d9f041635d24e5c4f90251270e1c682789383055409048998a4627ea226c44d113126fe180812489df03cc277801f0346029a4dec0f31191034e06a80d2879f16fc1e749b781e64012054c0a9025126d62ef84ce935b03cc00f80a68617177c1a486f907160c2c51243498bbe18141a48698837b007c0de49a78aea15ec25249a580460f423e0c01d07a11d6e28b84c88cbb194474045cb9d920c7474943498692128223ec4ab094a199c3ad429f88fa0a7c3e0436981e6129207dc38106d203ea14ec29d0b9627e4532865c9343004c446492581ea24924cdc9f9140a105224fc0d5093d264e06a800c93071c6c2b6871492ff03cc058497990f609424a9c2572005253e2f889dc929b10543fc84169277105420b844b10b924d653b85750ed9050e33680d1028613bc255492d839e13cc2ef9058884717e4253842309550c162f88475060a0f52494c5f7005e13c421184a6924b153c1be49138a7e403a486c57b09910f3e2de8599080e0f3a42ec54110b923e603180691b811f0623e8935071a2242182c3f301a1087610e821f00a50a1e14383050f820f523ecc7d9109123de332872f0d35175614a85d491eb012c28f84068f4b230457f8f8a806309bc13a80310f4923b60348db091d701b40358dac91d3007445448e58b420312211c0290845237643e805291b70a441d748d989a6133a45ec0d50bb61cde39b83bc917303542ee88b780222b22454c0d5115122d61ec861491630e944c648ab89a62b12454c4f101a5229e06a885e80c3106c256841500c2129a452c00f1119228e47683aa9143007c065450b8a1604b2027c04f0235227e1a6887a82770c2409d489d9b1a3cf447285eb1f162bfc56f489b8bd62a7a36cc6d90d61226622a80d08adf01bc2b785ef0be622640798f54913301bc079858d1e65225e26184e3094515be03780f31ea112ee2ed85d9057612ec48d856f13c1224e71f888b80da3982444c30d15d5184e3098a1d07a51e9629d824e81db1e942e380ec90db000c47c486587260e2c13188638c3e093a42ec53701a1215e20f87ef075a12b4429c3d901b50dbe5a382d9040e1ac436b862c82831b8c3d786d106de05023ddc2b90eb91d3e2bc87ba8aaf09442ae81b686af155c3a7802306ad18d6174893a884715cc53e84228753088c1d4438787ba0e1c5a183bc8303007c0c043578b7e0d5a2b1c4fd0ac514560798514822b179c08a451d8a3a18d205ac013016906c61c981b0815f03c4057420581e60812026c32f0099108e014842289db009c27646f18bce1bc2039c32f00e504162ee810489cb0064272408d800602323d7c6630f5d1efe2f387be90a300445a7441d81e210721e3c00b078d213e2cd8ab2845f0044117484d802223da424c5e71251058607981608fd719ac3f5467b81ea19ea324c0f30c91155e28b85568faf17cc3eb43758b560dd234bc01d0d2d0836104820c908f199458d48458dc6198c2f38699069224a22d1c6d10b461b32378c5f304561bc4312480b803a004444645898082162234fc2c50d3d1f0e25c86b88b130904189413185b204c22b1c5630b11118e2c784628edf1dbc15b82b91d891dbe4a78ea288c713fc1da84630f861dba2b6c5a30c11143e2a3900e8a07140c405850e898315b426047f98b3614f422580d081b7230c3fc80da85cb009c23a40738c2a13e42f8802705d2051446c81290c420dc403942df85ca0b7c0294843801e20e23ffc7ff05760ae46e1483f8ca218da41ec66b095520d621089fe90470f744f24821874200a4087800c902b0e2c130868e902700a42fc8200901f0a6405f407387d613e42fa8073106a1b3a405c209042a3ada404c2bb1ea5201e005897e8a0735542818d4a900b01bc6cf48038a420c4437c4801967a076a1b0c3611d4d1ffe4928df08efb048c2a3877c8ebf0f743af47478002166c2cf80ca85371c7c3a3428581da0a1414d886a8fe709a481b433989f217d4335833909b1034e2ed80d28e8f1f6435046058bb2177c34f4509889a105219cc02714fa21e423a877701e608140e781950f6e14dc19c44e581e6139409a812483131614597834103110416082800c85ef009c2fc891305b50a461ec90b3099d0a1623c87468113181428482f701120a1205ac25f155609342ee80d5001a1a8c2ae8891016a0a4442580ed0b8e41223f8ca8d13962b123f6c59f17751fae00180010fd317d427884ab0fcb129c3edd05108ea166c2b98a7d01a11cae01281fc89831cac3f884c0869f0cf41a747c18a3a1bda1e0c5f10c522c54312412f851e0e4c1c281b2822f1b8c2f386630bde04bc1e081168f7f1b8c33189290afa1a6a3d9c3a116511ebe2f78a148f430aec57b479f82d605941a089ac8f3710a446f4747817a1d1a221c2ff04a2110c12747978bf20ea23cac5dd049e09340f089a5051e14ea3c5c2d914711dd656b86a28ecf126443c41818ee60604065448389060f74561448393363c2a1fec4770c59017602e805709060ff2222c3e908891d7610a81c28e97094c0bd473789a61cb65a083ae823304640b5408d96fa15443518327011a05a2347c24f049a0c8c18f868e8dc3)))) (q (q (ReplayFast.packedGroup 6 0x208c7dc8d631e2a2cec72140eb81a604fc2fc8e950972236a01ec1ad1ac6034c6328c69041a0b2478384db05f63c542ca83dd147a12bc01e80eb09210bee06984db0ce204fc2fe875705a21ae424886b50d6612bc259874305f61f7a164c1ad1ac6083478d866501a601bc09f83a10bf2291478a8a550bc906b61038671027e085478a89610be6034c0d68f1b0cca05544a48f068533204c3cb826505a22ab43e8843b110d0836069813f0e76083478a82991e0e252c2ca4299840e204c3cb826505a2100a106c13f01a61d5c16887d109a6136c1c88f06835b034c09f81ad09a6136c783886b0f1e41620d6c13f0fa221d416887971e0d04fe069813f065606b474a820d1e0e0a6478b82c90ebe3c52164c01900de021c0d583450ff60b2426982ff13750a661068f0701a612e455085eb0cc6004404381ab046e17bc3718aa3068a02fc314829907b2014c1de84d305ce1b420d6ceed035a3c1c52580d30cc63a5415b84b9054e16541688f150bde1b8c85986d0835b034c0378e95056e12e441482d111ce06b2195cf1901a604fc24f820d1e0e252c35c420d8022034c03783a11f75052e36b814a827f034c6b1820d116a0cac78b84b7027e19ce56f8f14827f034c6b18673027e3c1a339c5ef0bd21f1c6ed86730046018c72146739436034a195c8b5041a358c3398f1506562b7a339c32b0ce617ac33187b2916b034c1068d6314123c5c25b813f075e22d47834a099dda3bec1068d6314123c541f4820913c914862fa84f9004e06b443c85210da128266b1820903d61b8c2f7866305a21b4426984f910ea3c1a396c4ad10910cae4a580d2841b358c77d80d31e32083478b8445096e055478a8f070be21cb2106cefb05b2358c1068a0914723c52106ca691dda19c40698c6518d2199478d8a471bb60b6449e82a7055612e4195831b041a2d1a504ca09148a3c1a504c15501a5252e25c8e948e5b236c069415587be2b02069c72d02aa034a059c5f70cd60e9405985e481a7034c6b140f78cd6252a069cf1301ee136425680d30ce7157c783415580223c4c1d2815481ef3c4c1d2872d01ee00440aac0f31fc503de33981551e2a358c74a80f715da3c5a07bcd630ce6055478980f31e2a03dc3338a8a82ab358c0698f071e263a540aa8667119e3c5a0aac21b004a3c4c07980f7094e12ac05388670b3e05543088bee8ce7358c0698f07141219cc78b4a099e323bec5048207168d282678c8efb0e5a0b646b180d31e0e2824009879b1bb528263968a092151252e2f4894a8e5b3c4c079872c953f17dc1e3472d9e261cb433580f701a63c1c25384ad153e2a862ca8f14953f3a54789872d11623c5c4568eec9517129c51dc4ad15bd275625384ad0abd24a61038b4a8e5b034c78389291e2a0f743968f170ebe3a52396c0f71e26199c079872c92533bb451d849e8cc3199c1d289d4893f3c6477689291df503de33080f709a6034c783849f058629667f38f14893f034c78384d3093d198677686611dda03dc51dc5f31e261384525489b908a0b1442446619e2603cc0698f0709a63c543308d6307ba034c7838f13074a1b247dc889a893f21d46b140f781ee3c540698fed1e0d03de77d80d31e0e134c78980f7093e2962339c3df15160eba24fc2d9093d052e1de814b03d503de77d8eed01ee17bc51d40f79e2603dc24fc4f51e3103de7768efb01ee3c5c2698f1305b219cc1d2849e8ce7079c6b18f13074a3f7472180ad1bb610a412b863d076219cc3594a8b897e3a5207bc0f70bde3c640698f0709a628ec77682d914b321d46b18a09035528ee78c8929927e3a5207bc5e701ee3c4a44dce43015a376a270c5e701ef199c51d40d381ee3c4c27089290bf200a444d82db01a6214443c85c50b7a145c08787cc9253138407b8f131df6226c49485f51e323c5416c83a501e6009c51c8a511ac524a63c48f1701e6009c5458f1909b21f6c017489b89e63c4a3c4c3a51135138607b8f151dda1e242fc84e08f1303dc7898f151dda13cc52c8f170572138417a843b005203cc49484230f123c6252cc4e10052034c333818c89c33bec1058a5887a713841e94a5591a2217c6ed40f794aa3bb478985f109e6009c102816120b219ac78d843b1e322a7c77d80f7155d2a7e10286671e2e19ac78c8a8b85b2246c74a4a559e2613cc789839114aa0ce478c4a559e26295415c8af71df600a406982f5087617c43d987898cda3c6c3c48aac94d3082452cc9171d2929567898f170cce17f44b087b2949f17a43d94a4b9e2e22b474a4a478bd61f1a494c66b125129162f387b2944712b42918368943f0e840878fba941f0fa4305420184022f4405f494385d21d5a0b6ca0f1dda05b477586710cf2250a507c671128605b4500ca371dd505b6338894301aa17645078e3d1402287c776885f0ca235741f4816d13ca3ba410380290e7a275c1004a1f941e28560358e3c941f19c44a185d9019a3bb45078aa51ab9283e2ec80cd1dda0354506c843140b019c6ea4a019baa10a433889430bb22edc129899f00d63574776801d0332275c12648e981aa176c45488e91252008c6ae8ee91c7a09541088fbe84ab22a40118e3d04aa01ac7764255928603542ed84f1094e12b4017852304aa032477b416f882e21540b746f38a36145c02c436989e60da2289c5130dca) (q (ReplayFast.packedGroup 6 0x954778841f0b4e3bcc0b68a3d1dd505b61d0816c84ab00f42d388571de5083612a820d07573bbc30e8f1c841b00f407e82550756183445980d5074a18a4106865f841614040358a0f0fc918a606a83a51e1611045168d6700d6019c494460d81fa19a414343ab9de20e9433485e511d2280212ac60d04aa18cc77742558c1a03f401e825502c222cc01e83ab01aa0e94348803d00ce2a546f08441015a28b46b443ab81aa3c3415c80671646221a12ac5fd1166035412a83aa8c1b03f401e86e30bce1ad4777901b073b1434129824d04ca0e740f48207017e18a4240865e8a1b298c3ec41318a1a04c2267c3d90e95126e15b8e92827f1cec2208b2b0c8e18bc20840fd807a03f409f849a83d714b420f89d9075a0ed4533413f827e03f424381eb120e19dc74841eb827e03f401e81eb086614b433b8b451d2507ae0f5813f01fa00f430684cf0a5a19dc0758d49003a21963fe874b8e960f52267c03d1e52107c468899f099d1836306803d0a5a19dc3d186311a911e8e1c8874b89a6299a306c03d086721a474f41eb827e03f42438b210cee3a3a07ec03d01fa3bd479081eb1e1e107c79088df00d635ac725840b084303cc790440b874a019c0568de283d73c0c0f58f27058f082c48b8e9c83d73c0c01e81eb021e107c3f784ad095201ac291885f1c9507ae3338f2b05722c8c3a58d6a81fb00f407e8ee91dfa0e940f58eff058e3be41ee8a3d0816108471f8dd701e602b46af8e91042a274a163cee9054b23445528dd71176357a0f5c0fd1dfa0e9409f803d03d603cc1528ef9083e237c0358d5f1c7e02b43a8886505d50a9677482d1054a3c120f5c0fd1dfa00f420f81eb1df2237c0358d5f1c7e0e94079860c83d704fc0f542a5807a107c3f784ad058e199c78082b9054a05ea163c10f14b6129a0f5cee9021e00f420f8f05040a1ddc4db84f3004e199c2d48529034a3c04182838107061c8415c89a7030e0b1c53040fd807a03f416884331dde079c6b281eb040e107c03583ad1c8a0f643d189489253377c45ec0ad1c8d10ce01e88bd0865221e1d2806b0fc9217e6018886899f35b445d8de4886703cc26783ab80d6217a07ec0fd08660eac7774433807a22f42194613856e3a62219c03d1de2280416c8ef1007a2a946ae841f074a043c589801d1de238f405686510866184c54740fd827e03f4494894b85b220a474b494980ce3772494c0fd007a22f607980eb074a019c16c88bd00320a9c15b800d001e3702493c3df0fc1247e6b488ad1a912366267803c917b0a9c15b8d48899f13cc3fe84ce9177003c50f474b89e60e4207ec03d1dde3bdc07e841f00d60b640f682651176199c126874b1de522ee7758eef078e217e1d2885f140903f601e82d9142a043c20f80231d1e246c3f783ad1de60a9c25683d9071203f41e98a65109e15e448f48b592ba217a443c02316c9217e7758e3d083e02b446f8d5c8feb0ebc25683688fcb39046b080ad1bb11f7e51b8ef88e871fbc43484b71d351b5e78088ad1d2118ce4938f1e87a7008c1e983d4827f00f409f86331e1e1b5c51b8f268daf126c7908ef50d6a3cac4568e9c8d6b179c4594633827e00f42c686331df11a1625f8e908c6718cc339cb451df918ce1d2866d083e237c0358d5f078e38fc306c0ad157d0a464348e92841b0f7445e413f807a04fc1068291093721a474e4291807a0a44201c8691d210a4601e82910caa0b6424d8665083e3f5c18a83ad08061f5224dc6891e490a461d082911de605b60b6904085231e84747420d841a3c843368287804e13cc0e780f30fc9083609f803d050e083477f8efd021e23446eb88b3154a217c6af420d874200f4344820d052241021d5c6551e390a461d082d90dd203540f5806b00ce08247238ddf015a359a143ceef116605b42f6420d87423c7c33686490bc904fe01e813f041a0a1c2d38f2a850f083409f803d05221fbc25b82871e010a46779841f096e0a441d5440387b22362143c49b15ed083609f803d041a1fbc2568403050e058477e4403883e043c178843b00ce104450f8523001e377433684a8850f1fbc25682871e3e35941d4c2b916450a1e20f83ad07b2043c33684a90a4601ac4ec86311a6e10ec0118a64841b0584777413f87422772075c209168d034e08f89df024900f609f820d0bee00f406980eb1e2e12dc5a58221044619cc6b140eb807a08340758f07050e3c5409f85f70bd621346b183df01a601bc7f384d316960094174832b824a081c3424287827e17dc1118b4a841b034c78c820d1e2e12dc14386b91e0d0a1e069820d1e2e12dc037803d027e0e841438f1515be22dc6b14287805217e41d4828714e60f6418b420d81a63c6401e820d1e0e136c52c813f01a60b0c0aa8d62841b00f42f580d3027e21446b1820d1e2a0fa44a583ae841b04fc01e802901a60b5c0098e951bb606b625c893c807b3bb409f80d3007a17dc1068f17096e06b478385951e2a2d2c116855f1ac50836201860d1e0e08343198f14841b100c09f820d0655183620183311e2a04fc4f288d107d2376c6b1800f1041127e2fb82df00a61fd445d4403827e17dc494432b827e0bee2fb8b4a85930ebc256860d038508361168d6307be0ebc25681c3055a21220d6c13f0bee149a01eceed14963c6401e80d3027e03ac78384db02aa) (ReplayFast.packedGroup 6 0x197c20a83c30562173432f8a7703c6196c24982410c12082c034865d0e3a350232fc41b09261824319c20b133e188e48b8d528c133ea40758d9e8927043c32940d992fe184c06c86bd0c4623f47c440d992fe1824309897f0926078c20a86231f12082c319860d048210043498a1d01b118ce10584150c660702311c5ef0b1a3e32249c4930c13019470344938c12106c2a3824b0c463e2410585d90a8e092c29e85df03c617ec37281c104a61574034824f049a39bc388870f036e1a644c484930d9d188e2f786ef1f1a0b641d882a7095a0ab43024609882e188c703860912a63e22311c3a3085a403c3118f89200618cc0348e6f015a283c6c64633827a094c034824f049a39bc05e886c8c47177c2f78f8d05b201a41558e6f01420c5422a8a52823b177c2ec84c30dde128c34c8605023a1cbc1628393060e1a1a304c8550bbe17bc0b784390e361c542dd86088c270e8c30989dd093a188c47f86331f161a247c64633819a0e8c47f89dd0c65194e00e88a48c6701a474186891d09188e24e83a30c26035431180691cde18cc70380ad0c623632319c613093a188c1d189dd04ae1af40e246238c4618ae35382b08c470e8c4ee80cd00d23a0c6db82b90ef5184e24e86130c3a3e22309c0cd0c26188c740820b122e38ca311c8ff04d240745898fa88c27033403480651b6e229c6a08b23056e38ca306c019114912763b280d501610b2677585f51de90b1e16382c900de188a210c7870f710b1e01e82c708421834210816d1231108601e816d1de22804163c02f093a0b1c2fc8420858f127401785f5058e127401785f502da3c9c16c8613054d127601785f90bea00f4148816d0bc23bbc7788ee91dea1e2c6ae8b131c7a02b46ea8e8f081712e47ed44038bbe1f52163c655058d0b26205816d005e0b2401e4291807a00bc0b684030816127414846238f0e11ca30bc3e10dc10a46148860d946e13863c38e92852317e41488d5f003a03cc2f0806715c2375a24ec40b007a00bc0b6861d0805102e01e802f02da2464201cef1059328042fa85f91dea3ba416c8ef10f163f746ae8e3d021e28320a1c0f302850a462ef85d90f760fa410a82c91e0105b6017803d0be617bc2f8829102da3c0c3398ef882db00f401785ef0be20a440b685ef08061e1c74e44038bde17c4201803d139a136c4a5440388063c3a148c02f0be600f4148840b08431e1c748440b805e163401e85f10bde3c3c2208487084228b46b5840b09c1100e49f8e92852317842f88eeb0882121c516895d1aba00640338ae11ba905b677a8eeb168a3bba07ec889048d02ce0a282e9004a0cbc1f589cb0b522f82017c03d005e02cc0b688f301f90836256884482db02cc0b6803d052200bc106849d146e100c793449d89c200f2106c4db0d7212e41064291805e00f45a28a371e4e1844270416d816605b4148803c893712e456f429d96ba0c543294255845a1f5c38183f705e2179c23b862682db02cc017803d0efe03f603588691c5102ce07e80b3005e00f4479829c816703f4059802e827f0adc34640fd805e00f407e813f1e3a05b451b8f0882db1dfc14e413f807a03f4017816d11b204fc07988d1154a28dc443413f9e1604fc319416d874a3bc40b68eeb00d6248c45a8dd482db1dfc50a413f92be0adc24e40fd805e00f412a816d01fa3c847848f23083e237c035849b1ac903f60b6825501fa00bc01e813f1e1e100c270c06b1c95100e13987d7088228b46b5413f807a1384201841f11be01ac01e813f093708b43eb824304ca1cd4556413f81e61fbc256813f0a460e2448f440389360084201449b89361a32270cf11083e237c0358d6d167639320b6c255005e00f446c8f211e46107c1d6806b07b2391416d816d042d0f3e27982a58eee0f34172862b07b21fd212ac02f007a0a941e78254880701ac7204255805e00f430888b300ce09521e7c02f007a1ad4152c611053b01ac722425580d6095207ec02f007a3bd477780fd1dee0a9414e8eeb08822ab451682650fae357214ec03d01fa3bdc017810f083e2a4439380291dea0a643f0822b053a0f641d88b2b0dee188c25685230c2d05b6269816c854b1384777416d85a21f4207ec02f007a184450a402f807a05b41e78ee901fa100c01782a51df2197c2ca402f9dfa00f43ef85fd005d100e0b6803d0806183232fc4b91d2118360b68eff007a03f477e88b11e021a143f743cf82da3ba41e7803d0fbe0a9401e43cf82da3bfc07e8ee9007a18341e788570079183677e86b50dad0f3e2d38f0087572934128420d94ce3a7a0b6c0fd075605b41e7803d0c1a197c10681eb1e15197e29683eb0c5310ec4ec460d807a3ca410687fd0c2910ce25c8e8e879f05b41d580fd007a10cc1e7803d0a5a19dc30644338866165c53384ad09a6230c3d7871f0e722672306cfe11d350f3e2d38f2c87570f3c1d583cf007a05b407e860d005e03cc3148633883e0e940338a371bbe237c03588bd1acd18a61d2865f1e15183601e8ef1140200be087802e879f00f407e83cf1dde215c31943cf81fa00f43f7839d895a1362017c4f10cd600bc1cc84a70fb62fbc00e83ce841b28dc148416d873a083407e816d007a18744b287ee873b03f4106816d007a0e743a1803c873b27742f386e3073909560c888ea847708ec02b416d807a))) (q (ReplayFast.packedGroup 6 0x29dc78e85d90c12197a0b3c55313ea1f9c0b3814e841f25fc0a480d90916078c23783a30a6a3c240c986791aca3c7400780190c1a041410784728a6b0e8c08786531aca283c5918f1d0572253c78f448b829e03640a4897f1bba018c722420f8f2224fc7904149841e05244fa87e70aa6122c0b3c327150a1a8c060809302cd12ee3d8808f0b09122e0f1846f93ea10b42a98327150a02844478278886727d436080930d4505260a4846f1d1e052423784331dd6083c1d1848b00de02b40c28d5c89273bcc4c68ef08917052423784331dd6083c037860d1aba0f7c5158e3c88670524237820f056201bc3298d5d0d4e3bc42198ade88df0524107846f09160e8c03780ad0975122e107846f089a0524249824088df0524107848b08dd12ee1d181930cf21ea42c485351acd11be2378e4100de194c3188d3688df09a4037860d0f5207a4318820b09763582107c14f0292083c6ea846f0746163477a8429147a24f477884b7131a3bca237c14f0292083c2378eeb0a42163477a460b9c7a018c6ea45898b1a35aa107c14f041d14d64c68d68841f083c245c149091610d433c8e98891717f40a483a309161e4421a87a912c5122e21a858d1d39083e2378149041e2c74120420f88de0524749806f0916083a237c14f029211bc6d684e3886a23e2237c14f0292018c237414f81e2053a25dc3a31ace253c6b4446f886a38a2120c4351d25053e4fa85530f3e067c54286a3113e14d20a4c241029203640a7862b0cb611bc1d983a300fe0f7c2658d4b0f22263425d8d7888df35ec756818587be23320a7c0d90482052432d83a308de1a9429086691d4635c425c8adf091e3cfc0a781851f9e2552237c58d1e862c74756415787c2182a0a4c46f01b2138c0a480651b86235c6f74149827a24bc06c83a3131a010424384cd10e204f403286db0ffe37c448a815702923f3a271c62b0c2511be12084e301b21624237461380ca37ca2c4ca77083603ec06c80651bde267c69245218bea0332271c24109c629dc229876d0a46151c09185199fe62692091c3f50245138e06c846f80ca37a2120c46f0482036427180690cf2395a271c0d90c560e8c03486871cb511be06c824100de16340348e511cb60ac432986690d4e148421ec2d10f250a7e032829e84830364120829f80d236ba120c0d9027a14ba0c2c7b30f223d0a08ec4db0d0503ee2f880cc81bf15bc1e340d983c604f406c83b30c261a2422685cd030a153433680b107360f1c001800701f60a7c2fd84e3112e128c23785190a361c0c3628749048216242ae8053036e037c12d82a081f71534807866d0b9a171408e86f701f611ba0c2c6130d1219cc06c813d089a17140f1867903261aac6cf800f002e03740c2843d02711aae0c983a30d56354c49f86910d091c0e06e86f28def153480785bd0b9a17142f7811d0e6211ba355c109089b113420a900f0a8e092a226c455089a092c355468992fe19cc06c868900d21b8633c8e808d1319cc30983a300d238cc49f8e850d0f1e444c681908d0b36844c68da28ce703643098685074601bc33c81930f5210d431580ad0ce63552342c61301b201bc0c9843500d2183469a46739ab226346ab461381b20194309867312fe256a339c67307461a143c8898d01aa02c43488e1c8d0b25fc70f467385b219cc0588829128919ce4148dca8c27019406c890b074618ac309898d0f0e1ea46e7462b89b60b6455a82aa8c271e1c6e843c388921fca0c9c3df00fd03ae0328b1081b30f0c07582b10926064c06c80690c3a18c46a1419381d618ac1e140d981d60f0c06c806f0ca503ae1e180eb03260364037820e81d7184c1e1894d032619cc0348a350c2a03aa339c3c301b20e8c2f889dd00d201943d48dba8c270f0c353867281d7019468f80eb1b79064e1e1850f003a184c53b8453126a1db40c980d10efa11fc1e885ad018e04341328b6300bd122e3b6852314ee078c06685f1126a114c00e850f090e064c06884c90efa11fc1e885ad018e134c086826f0916017c103823f060e0c3c30285011265064e53b89350325184e1e1861301b104e602c805b027204bc11f46138c2619ce034867300ca1d346dc467380ca36aa309c3a30be227741c884d300d2121c238848c8927114c53b841b004613a484383d0807f0fd401f43c381b21a241e184930cb619cc30944938d121a1c06c43c38786036434286e1092619d606a86748dc30e8c82087a90dc11bbe00c888c8d130f0c06c86890f521bbc1d189dd0c62196c6c846ef8f520e8c4ee86e180d239ca344c3a30786277406c86890daf230449e46b5896e24f2344c7a91c150f0e1e180650f0e371a343c6871c121d346e346878f962344761468580ca01a46d943c387860362339c20b0c62245c6a743c387861874309c3a300d218c473886131b1d0f0e2f783c30cb618c46c982d9054e0adc6a7465b8746184e03780ac87870f0c249c0690c6234f21e1c06f0c190366309897f01b217c42ec83c3092629dc32d44938926196c32fc10f041f0054107465b80d2290a249c49300d21822287c4510a1d182600e820b0c12114c49a843908fe031c2e6826f126a10e423f85ad0eda151c229820b03c6048c4d2810d00be08fc183830f0716211c43d824f062a14047e88e1c8c1314046db449380ca386a1e1c5f10bea) (q (ReplayFast.packedGroup 6 0x40e01c8103028716347aa41038072051c0a18103107217d42fe803f00da13e430a82c705ca052a0a3c06b1ca9050e01c8a371e79040e081803f007201bc7a34039828e00e401f814306f23e540468589028600e401f8379028e3e5416380f31d9a0e9448b820900ca0a6a1fdc93f1d990f4e27a84d9024a12b4473437986f21acc046c0f501190de60a18147007200fc76a82b700da0d861bb82c68287050c1bc866d074a0d843a683d30b1200fc04682c70c3602b40e1c27d1aa1050e2c4801f06f219b41d283610e9a0f4c105803f1d7e02340e784f30fd214e42a190431da20b640e18a39057235440a18ece86f30d843a6837887e302b46a743d3828e00fc3a6836112010de60a3803f1d95050e261814305960fc41e8414786f200e401f8147058e2a14132901d0841051e036814686f3051c1bc8361807e0d821bcc589028e21a401c803f06f201b41638a8504ca26e42838d5486f316240a3886900723b0c0338dcd108618c46aa41478c3a00e401f86fd19d2339c76682b70972051c2a843758e9a37221b0c77504750a6e70980ad1b2d052e47a841c8173043c7604039807202e4081c03f00da03c416340b980720354005803f01721e4408180f31f31040e01c82d9007e02e407988291d9502e6037803880ef0dd438b403980ee00e45428265011a00fc08180b9029626e43488da082972a141328787081e26e425b8d568173023401f83d3150a099409e803f0dfa0fec4dc8bad175602e2081c6a304a602343328a45029501de01c86a304a61624193808d150a00fc08c829b008201dc081837906c20712081c589150a1e1c28385a71d8901de046829b099a1a8c12986fd00ee3b2c4568f9680ef04f42bf82b707f6216440b80ad01fe040c2a8807717b515fe4e28ece85370c9c54281190d46094c046814b8536052a283c9cd09a60532232c40f0882273424489d88537179c332841f0fde18f4256829a82971a8c129813d0dfa11940a583791d9502fe2d886ad017d052e3c385e70cca1a8c129813d0dfa30ec61b814b01721b8c256887f0389052e2f3814b1da111967bf8ebf199233142a8414d833a10744158133036d0466178884301820462084c5850afe062201cc039029a00fc163858900da19b413e81091aa20e9449f8d9b131a184a13ec65b10e904261d280ad00ca186c49f8e17131a22b470a4039807e0b1c2c48109029a1acc04f8ce319be197c6ca820907be21d40328a2d007200dc2af83ad08ca163c283856b218209f44dc465f80ca1824708414d807e0b1c036814d007e0424355816107a718c46ca414d8b12042401f82c70cbe0e842f882f107ee0e44421894f089e0104497814d1c223e5c2668ecb05721d020a6c66d07a613c40a685390afa260a32fcebf1efe0e942fe882905b2197c45689f08d830b6453c8253103a07041048d9882130424359c03f047701b41634109807e042436082a9056e18c46a84109807e0b1c2c48065021210143048e14821300fc1638589021201942f3823b062a093c304814b0bce385c4bc86e3068a23da11dc2a91fae0adc359800504763722360c315049e094412982650f191ace4c68ed0821300fc2c481090d56008c2f883cb07f628c2355c6311b1504262c48017007e0b1c30480650bfa04247028689896e17c45184609801e08ea084c1091c09155e11c880e8477157400f80dd1122096c2ab81330475155e2ae85cf0aad162601f8589058e03c4233440380c638120a5c4db05b23f5c35983150806052a286ce2f091634d2233c4670c12143401f8589058e1a24351808d04a6400c7404689807e16241638775117d14363048467007e162416386890d4602341298e3320aa24fc741850d1d091a2601f8589058e103c434837f0d46094c286858d1c711826233803f0b120b1c37e8c09181a023473b85511c61161e27a8ec688cf00fc2c482c708ce01ac2c38775011a3e522c3c6fd0eea339c67485511d99119e03584668acb18246a94467807e16241638467056e0dda2a8c4b90171119e01f8589058e119c0468eca88cf00fc2c482c70d46119c15c82ad0dfa30ec61b84d7017212b44248b131da1119e12981c481730ec41d7848d091e161c2b284ff08ce02e21bbc3770389046641589fa811b0e942a88b3f011a0c9c08c800c8d0f03543a246738f0e3b4232fc7911f09196e26989d48c672b8409c45a58cda009c0e784f30a86129c4e080a710ce0e0c2d2462b89a6029c2534613915a3662304cec10916372a2d8c5ef12211626034803f0a6b01b42d8445d85a20b841738a7904b6014a06bc44904d2035a1cac00f05e20e441ca85a101ce1172245c3a11ff911ce0f1820913c111be3a68e3086f709941bd444d87b200da1e5c3a1129d059e2fa8e16829321a4703413980da01a456c41098742384c4a78e14807f25fc01f40d98b420f2c22f403f81b205240f1816708de00fc79e81091ea204e40ab8d7482733d44226801701ba003c09c83d90a3e1e7402b4109889a04240c98d74807f052406c846f02ce113407d803f1ea2283c6ba446f829203640f1816708de083e5058eee82cf03640a4814f1dde01946f640d9841e059c4bf820f01b205242458f0901f629dc08784731e3a106c329863289170e8c33c8e971e3a24fc7908791115a251a239c20f013e03640a480fb019a) (ReplayFast.packedGroup 6 0x1442f886a70eee012c05d82f500a9014602a802301e60de4239804b00a2060c05d8301074226a41418055004603cc1bc847301763dac6c08f6f1ee20fa418e83af14462d72028c04b00a2015401180f306f211cc18080bb01963d347d084c70535032e36086bf1e9d0146025830108e602ec0b08f7106fa3cc2025c47300aa008c079837909e60e8402583f5019600f402a80f30742232402a802301e60de405d8051009611cc065884301de0a0e1f782d905063f5a028c0cb07420154279802301e60de402583f500a103be7b8831d05ca0aa2065c4f300aa008c229876d0a8229da04bc055004603cc1bc84f3074206743d8841d158a0c0c175838506d60d8c065877306be113c07740518176199c3b584a707322fbc1e881a309da26dc0998051012e0baa1fac19d0f621074562813300860bac1b5877285eb14a44f1404b89e60b6c17a80f300aa008c1d0800d13d6012c40980c102410c0605d80f309e6015401186670ed6129c2108bef033a029a0c1c4f300aa008c17a81830d4e2abc06089e28597107456281cf860606863a882ea830703cc2798055004617e417a82db10f2115c2e28a7d0a3e10743e641618efe015205dc055004603cc1bc84f3074219b40b081cf167e0b2c01e83010072068405d83f513521ca40c1812505a225dc51c8d9b1b321e846a843f59e9a3d247a584451ae502ee0d080ba86030b2c0e784f301e619b421181a102c23dac25384ad01761c42165c0f300aa008c279866d094e28a429181a10e52145c31483d08343015427980f30cda008c25384ad145214e426182cb07a20f641d740bb80aa03cc279866d0846008c1bc872909ca04d41fa812107a2068405d82eb0602017a233c7111ed50fbe0328e16817b08b43eb811101790f364d480d50f8d0dee0098a8686d3082c57d837b03810b962338f30850f004450f4283863a0fba114c25304ca194411489b10c71081636d82b70ded074e39d8f70839f015422987dc817b02f402f412b897e24f202ac1d3025613c4324802701e613cc0e785f1139e1a9c10282e5079a1edc42e89c106d221cc02a81de83a70a1c079802706f204ac0e784f3110213c42a8880b111a145414187b7040a074c29b89c10bbe200c253818321621342143c12b09e2192401380f309e6073c2fc82868aa3093412783651386187a2a0c3d10a82048a278c54f0a290a1e10282e50eee0f3442882d7080e114432f412b825611cc27882871cf913c60958473039e192427885f1079a0f643e386c91b6913c6239812b1cf211cc095857f1cc20b6401380f3039e0e8451c8a511a7d0ce6256893c85370ce47d2412b853604aa237c01304be26aa095c28708de04ac2398649039e3efc10385ff00c6385a237cb13025704ac239846f1ed63dbc278866b021e0de4253801d095a1c42237c473039e17f40148069007a018c2a88e1687df3e8c48d8ed282570fbc23981cf09e619242378f6b1ee21cec32c8f6d0db20b44079802709e6049409584731d6612fc46a465988e603cc27981cf0cce129c2568a470b4b2bcc1d8446f8bf2213401485f915ce0bd21f7c08d08e601a401e437d898e3db2152c44b07de18620e7c71d0fd6000c23981cf054a394c72d80b11cba0814492837d0e7238f2152c1cf0e3a000c152846f0fd6169410285f11d12082c48b8e388b4b000c2d282050be224941be852316ba0c74723874d1c51169600180b1040a17c4745874d1c7511be23787eb0b4a39a2237c46f00061694102892506fa1ce471f446f800602c42d28e6a854b11cc15285f10bf239e42378e608a370adc71842c9827e38c20e7c71d039e146c32c83b31626081449280690591196632c87eb0b4a3cda32cc65900061d04102892506fa1ce47744741800217e41e74659800602c42d28f388a371fac00184731e9a0a942fc8b131e61073e38e87eb0006073c28d82690fd63f740f482d9041601a410285f1124a3c9a28dc26908e63f740f482d90416196415241cf8e3a146c0e747398a4615c228dc0030162000427982050bbe24941be84a70a82270428d893b10ba213c23d83d08b4b17e410243cf82ee1e3c0cc42058006000427982e5079a1ddc22885150a9e197c42e41cf8e3a1fac00184730afe3dbc27982051ee20f3c2ef85f1039e129c7b58523095a2d741d78adf062a0f646c082510f1e1f02102c4f30e3a000c59f8205001e169239ac13f1da11c9e492867b02b91c7607983a120fd119e15b8eb2840b19b4102847308ce1c5e6fc88d11ed51c4656f8d808e07398401c8e528def0aec79a46db9d420ae475c46c593261f1a35fc31d1fad032629184ad01911ace0338dae8d570b6452d465f8a3e270232dc2b91301184e204808d047517f62fc866b074200a445485e48b13134c35f87e08aff17e41e7455180262cda2a1c08d11250a1e2fa866b050d11ce07984f3083e1fbc1d684ad07b226d425341418bde05021a6c1b908e50a0e141834c869317641a4428588f20a1228ac51512591476037895c8a0f17c44c243578a2e0d5a218c5bd0a3906c61c681b08843166421840b7800202da03dc8b900f50de633587e884ab17cc12a42f380ce23aa002c0050f2900e60dc80388193176c064413185e604c2152c4f320b20b944f3429b89e617c4152414b87421ec427c8615083a012c0a3c51f015d))))) (q (q (q (ReplayFast.packedGroup 6 0x20c2048f33047617e4105806b1caa09cc10b861105a23d5c1a68f5504ee2b940d4434d8b121f42105c0830812012c79985f9012e35d47a8806b1caa090c0c1c2071241020e0418631010601ac0258409012e35041058da30046060c4308409012e01b41a682c68417012c204809705b20a9c15b8d52810710240258083047601ac731820b03050d3627c80ae85372a5c75a420b8096043c204820b1d6a0adc15482a7062a0b445978ac5033a16642aa857902c5082e02586a30796094c4e28f748107102404b810f010608ea0c1c1830c62012c2048097069a188a0c1c409012e012c1058d8303063dca105c06b0812025c025877f1a823a0449c8e32830724e475a40bd856e3ad2041c06b017a020c0c0c0151041051e0ce81808107208401485f9027e00a42fc804b1c66090c139820711c22b944908ed5044e014c167808314f502f602580bd00ce34b205ec0290bf201c402583b3027e1592059c0510166025c14d803c80a3014404b801d017a051c752858d1e9a17d40814147812e014400e83a1021e2b840c181470ce61e1c22d8ecc828f082c48b8146830700e416c865507f60e4441484d30fa23b4a05ec04b1e8e3b2c49f8f990e9a116c7ca4051817a025c0f2801d0bf2060c028801d0742043c16d8ae1028e3b32172c2db1da1079679881198f0e3aca081c4b9146102f604b804b1ed23d1c025801d0742043c57080bd1c21025e087801d074229440f2811902060b9404b42f190d23aba172c01d0742043c57082e510d2019c6e687a31ba50b9617280671b8627b46fa42e580d6078c43488d11b56374c533814b09a60b2a0f2c01d0742043c528801d0742043c5708103012e0b9402581a90096019c70d8dcb1c420bc415b891708760aa415381e50c9a1c144ec42e5803a0e840878ae1012e012c03382e486032c7c7aa42e59bda1d346e5411981660a1c1634103821e00741d08a51012e040c05982e50602043c0358039150a0c9c00e83a115c21acc08c8def08163aa2180c10f003a0e84528801d0742012c0878ae1007206a2172c10f003a0e8416380110d8a23241794103821e00741d08a51012e00e4025810f003a0e8417281028537004400e83a120f905e60db8250812f043c04b801d07422b84006801100ce06546f34077864e2a14351887b10561cbc03b4097812e05e4026829a85eb12e4756429b853600741d08851021e0b96570806710d2370a16dc5f9027d0a6e00e83a1021e2b8414d80670bf200741d0813f1ba2374c14c89eb0e950a6e2fc8527003a0e840878ae100ce41043c38dce82f3012c04b8851003a0e840878ae102f206a60338dec82f300741d0804b021e2b842fc813f02c3019c6e5409782c205e42db81a9012e0a0e4348ea0835305e42db80d51086019c0cac7871b8905e606a801d074205e4570895082f300741d080d502c22b84015800d02f221a4035881e82f3176409f8a8282c3058406a8843009616dc0338dfa82c3012c00e83a101aa2b8405dc06b00ce36da059c06d01760584059817903520e842fa861507b217943318195012e01a45398e7a8353116c1d0801d021e2b8403283751c25033e09e8b211e9e033c7a6417980da02ec059817902c206a47a6809700d239f20d4c2d9003a0e840878ae10352232475281ad1bd506a60d4825580d2394a0d4c01115dd065608781951e9505e600e83a1021e2b8401c81790722134c0d48ae31f4906a601c82d915c620a4769417987de00e47eb8315063a0da47cf40b382c202ec036813d074205e42fa80b320363acc5a48f7082f301b40b080bb02f200741d0810f15c206a425b85a5003a17e450d41a980da02ec00e83a1021e2b840d481fb9bf21ef449e41a9809604f41d085f910a23d347a59041164215c47a7417982c201b405d83a103520ae425881d31ee207ec0bc8f6e83f7074c25b801d0cb61a247b541d38bf2149a0d4c06d027a06a4059801d0742043c5708df90c2a0f6436441a9835201b40e981fa819f0c7406741d3827a012c2fc81d31edd07ee0d4806d017609540fd8b251f45095600e87351edd07ee036813d009609540e9c1d3120e07ec7b8425580a2144436380bb00da007437c813f0d1a236c15684ad0d3a1c7c7698531165506a60b0801d0742043c570806d132200741d0810f15c241041e585f90e2d01562148bb680a301540284195803a0e845708deb0b6a3a920b0c5d90176007450d801d02c201b405d85d9146201a425c8ea50bd6025c73d416182c200e406a806d003a0e845708195057212c40328e18832b007406a83a100da02ec57085d9146212e449b806d028d05860368161032a3cc405d806d0bd63db425b801d0bb228c20cac8b9017601b400e85d9030728c425c8ea482c3035405d806d003a012c1d08ae102c237e44688f6b0722179c2698a7509190586036801d01aa0e8457085d901761e9c0b08e130a4e10a442c893682c3007406a83a115c21764036801d027e051e4688dc881df3f5c18e8f9a8197014c1388a6a817b012c12a88d11f2902ee036804b021e00741d08ae11315025e1d0810f119101561c883f705e202f43ab405187220fdc1788757045a1f5c08883950351012e07984f300aa008c025805108a6065453b83d10bbe0d5c2534051812e11cc028803c812f012c2798055083a025c0a382da80a3) (q (ReplayFast.packedGroup 6 0x28cc05480e19cae018c6f740a9804a22344a1801481370e8c21d8449082a403c20d8523147a3f8472b898d1cb1021602180850286066c22483b3004a05342f980cf04da14e4070860d04c2093c2278341050a026c215845f0b7a16842d480a88337397471e8b251cb502160428143828611240cd860d01c1066e0a187ab057e35ea0c5c417201e21544fe845e8287393c2c68e5a810b02140a1814d946604747ac4143810a033c1368539102a03867fc8e5b00c637ca067c21b0be629ac0d9886a810b10ec224900f1cb6148c7f84043819e010c0428f4704760c9c597852302a1021601f8f33033618447a888e304e621f412680210b92031a021c0cf00863d1c042823b0882067441589cd145a134c6ba8ac5029a0b841738773049a0a5c0294085819e010c7a3844107de0b1c04281431e6502160ce83b315261c8c23c84590b42166c5628b2f05c60b7418f805301c228b46ba40438766007c1958f3303160cbc021843b0f260b444ca83be80870e8c7db801f082a216c062847f02420214021835283170ecc195819d1056062c0e7843b00fe0f7c1df8d7509a607dc54041cf87463edc20a81bd095211fc042835283173ccc1d98f5505b2062c21d8455059e1d441758303149210720c5cfe51519054622089d8819f073c06781510316110403684f3058d062e1cf82c700ca37ac0c58a33145a3d243048d728317062c1da88cd1d49062e3fd848d077a0e3c7a584ad074e214a0a8c0cf039e054403682c7033a20ac4e684d303ee2b120a8c01f039e3d3c1cf82c716420c740328ae314fe12c47f086770556134c25982ed0f9e0b440c58150873f0674415839f036e094458087f0873f067400f82e1158a047c269813310ea35ca067c1cf019e0e7c15a844100da0b1c1d9819d064e2a144158b2f036e152c1df82cf09a60c0c20e42b5856a3d321cfc273150a0b1c308838f09b610921c7c9cd1fce3d22067c1cf019e0e3c7a68441077e134c165823a871f2d1415ac58d1e61033e1398469062a0aac16887f1058e01b406741cf871e073c01f840b1dd2019401f83a3013e0d346b783df02d9073e0e7801f056a04f4197839f063a2b8c2698aa702510e7e00f809f0a6e0e7c4ca82d114f201946fa826108b90e7e00f83a300ca37d457088751af90ad60e7801f07460ad4774839f1fce1fec24942b5833a20ac15a84d3158a1d441708053036e0fec12642b5833a20ac1d18fb7003e3f9c3fd81f7023e0ad41d18541131a21d46bb454190ea35e21fdc2970ee50ad60998043036e1dca0fbc2d105c20aac0db82b4839f047400f8f37039e07dc1cfc4d30f260b44094832f834614a452e900e83ef3bd41d1801f013e0efc032843b06ae113a0e7cf37003e06740fb84d30252073c20e41f7833a0e8c7db83b3077e21d421d8d7b114207dc197438f88d20ecc1958325062a2b44139887d049a23cc01082ab05520b441568a11036608942ea830d024a2bd40d1838f0c0a21c42af839e865709cc43e824d08d20cac3a882dd0652014c0ce82970e450cae56885f304e621f4126846911e6066c1fd8a1106520a541c183670656091a29cc21b0be6032a29bcf3911e6397228bc55110f6098c12883850651145613c837305ce25ec1df44f3950a067441581b7077e0b8445541a786a606f207ec5f705d2051417d8025034e03f406944f18c9a176c2b344ed826a13ac20e44a9a01e2a340de89130a92053407184eb01a111ce1c0838d04f221f222dc59b102215621d5c0010151057e0cf815f0755115e5fc8a2f02f5113e807885b14ba16f42cf80a8888b11044d944338732108e3598e52881710cc0a743fb9526115416743ef80da3d1a1f0ce5b168a394a1ccc06b072b018c6f5437d823a3bd21bcce4f00c6379a1bbc03f14da3cca1b4c3dd0e6d0d7e1af836886eb28cc72b4109874a0424254402d805a12aa1b4c54f033a1e7c55c4363895a148c1c4435f874a153c25d8ab886af37cc0568e5a869b393c0568de6865f0674195c01902362a0409a804311ca13ea16ac02505d20cac17d42cf803e06745658ac4857f0f7c515427b9caa34e40c28e2a84ef0b444554217842e35d47a988cf1d4d085e1df84d309b618d47568f5d119e35ea0f3c021166d06fe27a883c835f136c3e8416d919a3a820a3c3e1145504b62fa832f0c2a13e41748766812f051c01c81a90766163404b88691dce103c2578869041214b40f381e905aa0b4c59189d114ce0acc151827b0e1a0afc2c884df0f921e140df812d035e00d204bc409012e21a46ac4147804e051c10b82770be206a4204809700da28c40b684b900d617c475e8e2d14ce0b3c3a54277828e085c1e5820504ed0b3e26983f3015d09de204806d06ee05b20a3c21704ee06a40e9802905b617c4204809700da1a340b68a31055a12b403582cf028e00a42f880671b7a36ec1a68dbe859f17c41ab824304e6081c115822715ca070412982ce86af00a42f888651c750d3639d82990a5a1d2c3838621140509de0e9802905b60f2c308806b1c6d051e1218273028d085e105821703522a944348eb6842f102404b820b035221a46a6420b80520b6c3bf820b00d62a9471a420b80520b6c3bf8409012e01ac69a41a98352020c0258409012e35d41058ea710ae2a5c7a941a98096020c0a181a884172a947a841a98096) (ReplayFast.packedGroup 6 0x1a2c047808101fa04dc0d48597095a12d453384d3004603c4057841d0b8a144c28f834907a904de17881a881fb06a43bf806b0d15023e04080491d4621a479e4081827a012404780fd1e8e323c6458ea51e9e35cc08784b901023cc409b8071091a123c1d785250a560f8c1f385b90f6a1dc43e28b1309bd04de6f5801500c620e472940819d4a02047a340fd81fa062417c81371aea3ccc50786a71ea104de07e816503120be4353818d026e35dc21d8d6f0fe634e209bc0fd02ca062417c83a1004e03c435384e9031a10ec0cd81370c2a0f6424c843d02d904de07881e7082e057c0908129026e06820f3c41b0b2609341328aad05ea0ec20cdceaf09363d6a0c6c4e901e2009c80783d102be147c0904189802a009c31f416594ee03343b6852101f617642ef852313de05946ba8f331eaa1e2c7a84165891e12b425a80c905ea2ccc35040fd8bf200a440681810e7a05dc17e826d04e21dfc01485f905f220542e2843114fa014c23b84a10d3a03f4337818d0bda0fcc084c22b0c5903f616f84e70d9d023e0248ea31e7a3cec6b884b901fa023c56f8f3f163201247978f3d00de3a8c20b900f10aa117c2dd85bd0b5213240b2816b0f3e024c18a8323049a29e413c82d91f9e0e4c7a1889b1e81023e0248ea31e7a2c640248f3d00de105c807885508be16a40b2879f011e085a07ec0491d463cf425c83a30f6200540e583a30976105a064c4b91d41020625c848d10de0eba022c1e701020674391819b008a03242ef824281c70ecc06f404980860124309804301e6010c024808d01620b1c12a804301620e94046866d01c602b413e8d728093010c079804881c7261c163404981c6012402180fd00d611041d28641145a34e2071c04900860e9407181090c82010c1d98189084637ac798893d162612b426c8f4c82130124084418981be11cc28b40e38092010c1d280e3156204260c482470212394a123c0430766037c5168d3900d235720c4c43b0892111420a8d390836237a071c04901c5042615f8d7281c7010c1d980e30286037c6f540e380860ecc297806301be394a064ca93033a04242cd872301c61162024c1890192010c2208409074a007c0068247015a01b41488a33139a0eec26983d907ea107426c81bf09da01242b984d10b62019c6f74247888228b46a589d90fde2a5c29184ad071235e20c4c043074a00840068273019210241d98247015a01b41488a93033a232c391818901c61d1c22c42478812010c1d98015010208ea064c24b013e010c1d282470192098c13d866b09ea1ca421e84e484f709ec7528f4b0f423d32131c34d1e6a04ac75040c9848e0ecc142807f04c60f7c265866b09ea13640df8d7d1af217bc064815c850b3a947a588cf1ae5098e03f83df04c5091e12385df15a1092e125804284cf10ac284424b8cce091c1d2824b015a099c26c88b1095a0ebc1ee83b1085237ba133c667048e092c01586710e6e09ec7a78f311e9a022639d82d9168e0a9c0f686b104ce022213dc3a5013e0d7c13d858d06ae019477a427b9dd201941a6424b8cce0e9400f800d002a09ec26c81bf039e15cc27784c30ab60344125850884f709f4131cd6f0b1a35ea123c09f074a021413e8d730c1e02b44918dea842f009444641f7874a03cc7db41cf81ea0e9405684f509b206744d6419b87ae1c8c089c47906a502060ce83a50f620f5c3918479010211642a2858481fb01ac35940e181ea153c4f440df81ea153c420885508be168423e408b81ea0d7a042c02108d209cc568824d10fa24942f9832907060e141ac8367048e098c06e87228087010c03780851e8e01b428e40858086022c04240c78fae08b43fb8bd114dd022e03780d500160ddc7ab851d11de022c331867901bd022e40484b0810b01bc28e8a0b00de3d540428f570a3a0c747eb8f3315a215bc51e83c516b90216037851d141601bc042803f1e6618445198f50810b00fc79980070876112420a8e5508d209cc1eb8321064a093406381130e56089404540438086021472a80e100d63d1a070ce55089228b46ba860d0137018c6f640858086021404d80e101fa1114519806b1e92066c2f78f310732157422e814d0cd20c9c542888f04f23ee41b9897a83373d240a2821b04e209b4029855d072903f607080fd00d60ad207ec433088a28cc07e814d80d20b1a07ec55d064e223c29c806b1e9103861f086691ca61114070806d14660b1c72b8a850d4617bc146851481c311140a2826d0846157429c83748137102c1d180e101ae157404d8a6d01fa112451680690c1a357207ec1910c1a1d8407e40e18816035c070806906f90386306827a81af102c0a140a984ca033a042c043010a1114054843301c228cc0a6806b1e923cc451685ef01ae19d46b9414d946601ac7a48a2d128635ca070ce5303d63972054c3e100d63ee426d8f4c810b010c04280a908e6026e04d8a3301c218340a68a2d1aed053604d83a3131a073c2f78a2d077e35bc269845d0335038604d8a33029a03820e7c7a91cb105361d1898d0bde026c1bc83bf0f26134c168814d033709a427880d6829b36bc35a8e588153021402180a90bee0e8c012814505f60ba4446826d01a62224024809b048e26342278293042d050e14f860a81530514136809b146602a430688150a7209ec15f8d768153))) (q (ReplayFast.packedGroup 6 0xfdc17b811100be29bc306848480e701340968072806b00a42fc873b05321a3410382af056600d421d80a5089a186201ac64d0c8e028c135827f006a00dc3c0850a80e700a42fc80f9079e00a4087888d05b600540fe807300d23a7207cc0f900520b6c6e981fd00d23a7a07cc029021e03e444641fd82ee09b413885f90052066440a82f900a60fcc218822b07f90136096804c83eb00a42fc868d14620abc15984b3095e192c326875903e901362fc8029033210ec0bb8265206e0b6c77083cf009a3b7a0fbc3411095073e09f8e3283670b6c6a841658aa627d44958168829b00a42fc8164825b00fc09680f3039e06cc0fb800b01aa174c15b81fd0cca41042f9814d150a1a8c19382291d8506ce0e781b3011a174c4fc819b8ba60adc0cd41b3839e07dc00580d514da073c2e981fd0cca175c03781b283fb01bc35e41f780de39ba0f3c06300d237620e7c003104104b6096803e831b40dc740412d831a00a409685f9033205dc0fb865303ce05dc138850f0e62073a0fbc17704da09c4205850f177600a444685f9002a15743b1805283cf19a434b88ff059a1fe458683210e5e1c6a0e7c17704da09c42fc802903321b1c28887f900a605bc19087188397018c4ac412d831a01440e5812d1c62074c71b83cb041504b601481cf0796079c096809683cf17e42938e7a839f012c1058d3f1cee126c73c41cb831a072c15c81cf079601ac26b41cf80a20adc0d082b700d606fa0e5c06906c106fe0578ecc8343082c6a8418d831a02c420581a1086a39bc0d9c0691e1106862058e2f033701a4749418d8f0e3afc0358e2e825b01cc096418980da023472041818c9e189a0b6cbb71da9057e09f86bb1d9d04de26d87d482471e1c75f4109804200fc13980d784a2093418a82530cad010e0218f3c8193178456840c18b962d72057c2151241029e06e800f00ad023e18e82ab0ad21c32042c22d0b620fe4100408187ba0f7c6cb4047946628b46cf40458036229201fc0470096012409b8049008e012c02280851e5e00fc79d808d010102160428017008a11a4139831506420c941128aa703f902160248047009601140428e51009602340914085808e012c0248045011a3bac0428f2f007e1a02042c04b1ae2184479f83e912fe1f8479d4047808a011c04780b3007e0214087865301ad021622984971e6611b475040478182011c02280850352029c0d483cb096a103a053c06b02bd02160608047008a02bc053816d0192042404240c9814e05b408480270191042601f810f00d2102c77440af821206040578085810a35ca0c0c0290bf205dc39e82650876060481b8f50830340dc0818ea882bf057c69c41098212394c03482c700c60c9c3518deb111e098429c4109854a05dc39e827104da0604158855d07e610c40298bd1021105b6381803f1c9d05960bb89d70331057e715849b1cad03060238045018210240af823b0efe029c5428265050607a4434850282bf102411d83cb0efe029c19384b5138e123a060c77f014e008c0608d73010a03262f883cb14363d2a060c03f0eda03240e540a7815e00fc79940859d4a126c7a4404f81821e7a023c04500923cf402380491ca2048c037840b014d011e0248f3d008a011c797803f1e7621a475140479e7a35c4751861109363cfa022c047010a0114024804b1ca201240258122808b0124023804b1e8a02147758045009e3cbc079831d00960e940568de900963f5c7a1814386721362027c0170092012c7a2831d04e60aac16881fd118e06cc23483670e4603cc02740858092011c025815f008e03d4022804900963a8c1d280ad1bd202147978165009619ec07089251e86057416c86670285021602583a501ea02b46f4808502cb019c79d40458092011c0258045026d057e728809b014f01ac79d40458092011c02580451e5e3d140af8eeb0d020124023804b1e8a0114797815f1dd60c740b28fd71e86099c0258f4501e6007c26c84f5037e029c291885d0a52130c20a8f410836115a0b2c01503ed057e02483a502be03d40258ea3003e06740e78f4305b2246c7a086670c561f420afc0150f61050e48d8f40808b0124023804b008a04de728806b1e76026c091c0691dd5026e02580de808b0124023804b010a3cec022808180da3baa022c04b01ea0112023c08f013604dc0238081141600741d08b49021e2b8409140fd8bea2d62040c04701fa04da023c08f013602cc1d0808108a6403c42d8a5d134a167c2d68047021e3ed209bc08f013602047478137021e122c0a141379dde02cc229885b134a0f64466409b8136020409b82c700d201b4729413781360204107809b010204dc0af8b4915b5057e040808f013638f4747810f097205947748269004e113c446843b08a200540e5815e82cb3a3c01481770e7a2084132843b08a2005458c815f882e10b4413903709a60c1477841379dee03f60348e5c8137023c040809b16420b1c057806d0cee3a92057c1a91e8d026e01184530eda108452e40818102023c05780fd026e3954087848b013504de040808f015e03f405983a106b610d4091ce2b00c6370a07ec0b308a629dc24b876d0a42148c2a481230f82134c24883011e6502be040808f1eae3abc08784b9091624f46fa408f80923cf475183e500923cf421a8ea28103023c04081a900d6) (q (ReplayFast.packedGroup 6 0xc9c0b241058ba205e2071cd6500ca34b206fc25904622002051c1cb014500c6018824c81b30c8c0cf816a81af094412c832300a5031e0258586814f198c0a04017802e029a04bc1b9012d020e0dc8082816f0d7401940a580e63cca042c409016501de0dc803280e70424019405181e60f4a026c57b0871011e2ec830a808b0c7c3bc403b8b7e10e201ac15b016d00ce01a8049006a00cc01d8045008e014400d813f009a0b1c1f68e3100ce36aa026c01b027e01b47184047807600cc00d8045074a011c2fb866b006a0f1c57080cf027e02146d589231c69011e01a803b008e0114019801b009a17cc2e982b7115e01fa026c09b027e38a471d8e3909620c745ae817301e6148c0164047808a023401a804700760134028c5f30f0e0142026c035008e0b1c01980450cda0e9400d83c70c65011e01a80450a9a19b403a900f082e215420d80d91576128a022c03b006600d40268045008e39dc00d80730be6073a039ca371d01011e00d80470bee04fc4a180519c6a28dc71840478f0e38c45a28e38808b011c21a8e3b008a38d43ab894305a206bc71c404580de011421a88d11b550136028803b006a048c0268e77150a09c413286a3051a094c22080670c9636dc327855d038a197402982b90de23a0a026c06f006600ec02886a304a601cc33281c1040e013417d8076809b2a14351828d00362b842ae85e1009901ce35182530149014601d8033006a014403982c700da39fc4e48e3080e701cc7228e87063a0aac16887570dc101ce0378045086a36ac0328e2880a300ec019803500a20b1c5548073018e1d5c16885f30cca006c042806d055639f418a8136818f01b473c83dd10660eba039c06d080a39ea028c03b006600d437e80510d223a0c3b08e810cba0f742ca88230ba6181c15982b703761414260863880a301bc3d48435008a36ac71b88d10ec238d201dc03b00660144034806b00c60b1c1f687871b91014601d803500660ecc06f807300a100ee01d8033006a035c00d806b00c638442248a2b001e28cc1ec8105018e3e5206bc03b006600d403580d70bee1e1c3d58ed081af01ac00d813f02be1eac5138ed1010a3b3201dc033006a038c00d802b03c6112406b81450be61d5c3eb82d10076099434682ab0c960abc15983150eb21934127835504a6070414482188247048c050414580c604f41d1801b01ae1e1c3dc8ae11b99035e224801b206e099406b40e3806600d4071801b00d2072c00784491456041451983d9018e3c72071c01b01c601bc44640e3801e0142054c51b055102960b981c4808f1e1c7194033808e00cc05280350152249c0468d47172a2e640f18d35056e0f2448b82a7038a0c6c18c828105de28dc10c40a9924e35044348d34808f038c0238667014a03d40198035015209f469f41238cca048a023c033006a011c69f8e77030a38c2023c787032634d2019c06b01c6011c05280350066051207fc6e30cce1a644228186806711240f1866701ea3ee426984ab094e0eec2a784ad03860adc07f83c9122e0714153810106a20c6414082ef00662eb45198218828b023405482bf1b3902a63338726808f01ac01a80e30336011c0a782bf08923ee426984db1b36051417485f70cc60d1a023c0e3006a064c1d186710342369422480470d0a02a455641a1874606844c68787023a35620d0c7870cf235520cdc03501c602940cd86a3150a06842f989dd001204fc76585f313ba00243518253064e19943c381c1040e02fc10182d1026e3b420d0c26504a6068441d87871d9906866cb8449206d066e0718665006a0294091c40b153e175a071c12301c600d40d086910335068673d88ad1c61048e035869101c6048c6cc419b924e35120a7c2bf1b29045e1ef8d2a81c7029401a80e3022d04b621a8e36822f1a4401a8193022d048e15f8034822f368421a8d568143053c4fa842d0fce154c2ae832701421ccc03c40f9800e02c2067c1730ba5032e1ef8d9c814b00d43c380a51c520afc6a440a580d201b469a81931c61028e5218e4480eb19b41e380b080a31e1c47c4035807e00d402887871c5d0146035803500a2048a02fc06b0805014602f8051006a028c03a402d8cce00b41c440a381460fb40cd40a38cc2037c0528069014502960348d6080eb014403a80450f0e01bc05c4075806a0144034878700e9028e0578f0a80eb01d440a8d4f015e3b0c29c826d019d01d61208f0880bf00d402f806901be1382039c0f30089017e096803500be00d409685c300e63e2c35e87211f163b0402084cd097e29c2039c0350f5210d4762405f8d223e4a028c0350f0e2422026c511019500d60968035009a014401485f900be179c03983330cc61b8c08b85070c3208041ec8227075e083424f407380520b6c04b8e3080bf074c01482db1c6d014601485f904160b22026c051005217e41d082db03a601341e7805f131a38da02fc02905b638e2028c0290bf2012c0bb819904ca10ec0c685f90052066421d817704ca013401482db1c6a2fd40fa404d80520b6c71d403787d200dc03a899e806b01ac096804d00be014403981d300520b6c1d08035131a3b3a01ac02905b630dc01a82e480e701ac01482db1da50146028806b005206ca02fc04d00a2017c105802905b606fa02fc02905b60682026c04d00e60e443d3822d0eae) (ReplayFast.packedGroup 6 0x20604083ad0852384c0ab8d2a814f03cc05341019c2e1e6c6cd408b8022022a05cc8690171037e16086e7031d02e603380b900a228dc2c68e1b10ae387a05cc0510bd6199c05c8a37124e01b46ef8d230022215c5788de28173107c07a8441082202460e689cc806300c412c812f03b9022e1178075006300c412e8104806300c40f0407584662a72028c1e300ea0244028801304be1f1c1cb824d0bb2022a028c0b900ea0244028828701be10a435a893d00c60eb46ab837f07d203ec76e40df926610da05cc07500960ecc0288dcb017201d402580510122202c6a981e30852267c76a8027075a17a406f80fb0be222341ec899b020207243134091812201d406bc3a1004e0f32048c0510122035c0958ece81af019c2d38dce818f3724031861b1c62056441c409180ea012c02880d680eb075402880911d8a371c35a807500a202446e380d502123b0405880c6812301d4084809101aa0802048c075021201442f481a680eb014403a80910dae371a048c05100ea3b046e38109018e01361cd854d0cda22cc42a816f0e36013404887150d8615b2063c42900a23b147608ec9127a115c25680650b1a148c46280c7094901d6084805100ea373c0bc8ed700de07b4100c0110ddd07b63cd8d5682f301446e781090f36355c0b6c01101e61bba03ac1090f5201d209dc01100de1bba03ac10900a2078c09d820b04a607b40bc8075040205b20bcc3a300a228640bc81fd8b1a3b620b6c1090416094c028816c83db01440fe841b082a105c21d852303da10a46e941fd80a205ec76d81fd01ee08362c68ee6841708bc008824d049e268c29d81e083fb374c4918ee082770424028813b0836105420b843b0a4607b40fe839b040310a46e541ed8e422fe418a83bb077e094412784ff0e0e0994129859103da07a431c82d905a60a8c30184dd0dbe19f209dc051021204ec0d3805102f2064c6a9416d83c601d40b6413b80a2170c0fe872102f6115c1298523049a093c5c1900f10aa18dc1328315087210ec17e875903da07a438485610b8a160c1dd83bf05b2081c2c884ff08d6076c3c1813b0dfd07f60c98d5a821304240288dcf03eb019c767415b946e3732084c10900a2169c095c4b7127a3722084c109002201440958ecb1b920194031815a8257004402880671b960e94035812a8363249c690410980a206c40848dc90f363542084c927021106c675f816580ce371a095cdab128a3eda084c0671a41035e0b08eca8117033413c8b3d036101460ea80510116012c06b810901f604ac0d680631d0504ae21a8e1c8213035c028808b021210d4028804b1f4e043c214880b133e3682084c04b1c3a388c03784b915be202c69840d780a2170406b4101849a093c1b28279051e200206bc08b0096014406b82bb01f604040318a128203012c6db810f097e276c0e581091c41035e028808b0256012c70d810f097e2b7c4058d2c8117022c21a805080f30c9c3f38553150a05bc0c5827500f1022e080808b01ae05947c5416b861a076a0b2ce1d00a20e8c0c98da100c601944b588c91d05035e02880f70bd2037c0b2899b01ae01942c68f2a82cb163471340d78bd20e8c07a854f124a026c0278855119221f406b82350c4a189c37a83fe809f013c04d408b8202022c70e8f8b12463e9a045c05102ca382c03180651ce6022c786416582d6061c0328164830f022c04d416b8cf2388a0b2c6791e49013e2a78ab9009e2102080c165097e05ac080818682d712fc028817902020aec0b541c38022190a0bcc0f70cda15341cd885502de01344c1809082cb05e40b2812b1c35059602884bf02ca24f4704416583c601d425f82bb03863f7c0b286a91571070e4ed8e2482f305e425f875f030f24f4703417980a21d7c15d8167097e05ae49e816a82cf19b42a6839b10aa05bc0268091093a1c54361898280eb15341cd8855009a19b42a68075012205bc38a86c30bf501460ea805102f2059c7cb81ad1c29059e095805102f2040425f81871c0a009c2c681671461061e49e8e1082f32a5c028806710d23872042ce07010a34b2028c051038605e40258f830262004c1d2848712d2003413e80191b3105e64b980518386014470a804b1f0606cc3cd80631b3205e473d40518386061c046803d00ca023401e82bb123601a42c682d11b6a014470b418783860aec48d82d90256061c1ce8e16838707f40fa81c300260e94243806b00da25ac7db8e4883fb0aec4b781f583ea070c033806d1bc107d615d82a705a20b64080806b00ce012c70680511b65070e0e181d584be004c587896f05462d3444241c38096070c54b80671c15070e08081c283a7081c0e7c88303b5070e07a83a500d6019c6dd88c9124e34c2098c5db0f8d040615d84bf123619fc1d788cf07ba04c408041bf874a03cc00fc01f135106f61478278837735940c98f0883670194033803c834f19e40c98d548343067c4fd419b8972165c41883b0830f276c70c417980222b3a0b5c9db1c1d05964ed8f2882bf1f4c738415b807a2b3c71840bf846e02fc043414f8e163722028c01f00a1029e27a80a6806f084401b40a78cce029c2554145834e11fc0de40f7874a03da0a0c2ad03aa162a09fcd2d0326381a09cc13905e600f209bc1b701ad044e45081130ee5035e06b824c824701ac0338db88213)))) (q (q (ReplayFast.packedGroup 6 0x1cc3c380cb0ba6043c1568027111a00546a6848b1b8a234421482570a0203dc75b863b040e177c2ed83f7030100560dc802b015e005475b80fb0d4e38b417c80691d2103f607d845314ee1db451a85230a3102060dc807301be06e403985d3055a0adc1028eb10326353408e8eb50cce03dc0408dc481ef24f4468842904ae12b475b863d0bce288205ec0bd0ba5038e6fd80631cc5037e3c38eba81b71e1c75840cb8f523ae205fc0bf1c7e018c6eb40bf80ca23b205dc3f11c5d028e4998b3081170d0448240898072014601f803780a2291c01b408181e61832026c3dd1fce28cc51e83af0b1e13f423084270f0500de01b8287009a00dc02880810746255c04483cb0b1a3b7c5078d588113013401b805101020e8c4ab8089010b16346e880631c7100de0268037010a16340454085810a070c040408b9ba2019474e4085809a00dc042858d1d8d0216040858d0326356201bc04d010201442f58037017e082c129808501162edc20d8429082a238c6e3408b82763b52042c04d010201442f58037017e082c12980e1019602146e380551d8502160428acd1d31021649183c31b5500de026808100a20e8c4c68081034e371c6a780371d8501360408085009a012c028810f1016022c05186650796175c2c681ad01c600dc7d440a381160134040808500960144044893d0b1a018c25c8e8481170134025808501b60202044c04b019a03ec53b8935032e10e42e68046810b020405d804d8112021404080510bd601e402680f7086a381a044c089035a022c044c0890102021402885eb009a036a044c089035a0224045c085010201442f58079009a037c04580a281bf01940dd4089810a020402885eb009a10d404083a31432256a042c0df011202142c687531e1d037e2c6808900a2020407580df010a06b47c640eb924a1e2206fc089010a16347064089810a022406f80eb0b1a24f403284b91e4103ae2c680df011202140408193127a12e40e18da281730674415811313f604dc12480b881bf0224042858d010201443c4892501be01940318e4a81bf02040288789124a1e6c03280cb1ad5022604080850112036e2c684351c3d02260428081032616340b68d32810b020402880db010a037c075808901ef019449e84b91e1103ae49e8063097239ba06dc08501020e8c028898d01be036c0758089127a12e40328f1c81d724f425c894081bf050c042c081074601444c680851c1210d470380e11bb201a46d980cb09b228ec6944085810201441d1898d010a036c21a8e1a81b7020406d841b11c6105206dcbb704a609341278265062a0402042c081074601444c685eb03c6038406f80db04a6082c042855081bf020407080510746263420d8415087628cc0c980df018d036e1d1898d01c22edc06d819301bf032c69740db976e031e0758dde817701442f580fc811717ac04540898cc60224126824f04ea09bc18f805305821b9c8588a4102dd022633185eb04ba037c09b4085849a218c1378108810301445238081010a031c02880890be20e842f58dc90852410476980bb127a000425683ad07b20f5406d84d3163e3b42063c051148e02040428ebf1b921e6c06380111aa1031e0428081011201442f5879b1aa22bc405f8ed08113075404080851d9a372404480b3006e354205dc081018d022604080851d9a37244918ebe810b075404280b30102022403385f100a217ac1d090410096372c6e987e100d60f646d580230e9502260338dcd154a3482042c08102ca0204033808500a217ac0d8801115e202fc6e8408580ce056a040c58d00a2291c04280810096022470b81ad1f3102e62f582c1046a076a042c051148e020404285f1074201442f5904110d2019c2f8804b01763884011841f0fc20ec41ec84ad01b60f543558e1e810b075404083b30096019c0428aa510d2386a042c8690109022604083a112ae0142040c1d50102022405c8e0501ee0e9408b8a190b1a3e1208bcf8700a2199c7028429127a12b41d683d901b63e1416c90b90fa200f426980f5094d02e605c8081025502e608b8081011a019c05c41178102045c095c0670291045e040808900a2019c3338e0f0fde01b42568dd910ae03d470686ab094d03de0d68f7e811302240408f811c0a10a449e899f0972018c6c58f7f1cda032e1d289bc81130224040806710d2381c04680b980da3762044c08100ce38240cd8e0700d60e946d9806d1bb203d44648aa51a51020602885eb0172022404080f70196004403a80bf0062018c2c68e7c8197019401e808d019503de028858d01ee385c46680bf022d03de70880f71c2d02060288089017217ac040801100ea00c409c808d020904261c5824502e9040602885eb03a607a2044c0b900a20424044803d00ca386418e90b91fae0b4470b82a90cc617bc37182ad0da221243df84f51129022602880b9021204f42f58089002208bc03a8087017e2bc412e8a0700a6067c19189fa811302e4084813d02560224065c79b127a12e46ca408980a219c40dc866701ea03dc39b827d02020224065412b97ae2f6c69583df11be0afc43a8a2d075e11842b587710b1e12f42dc4109821200f40328bd717b63864709831d07ba28f45198fe7087e111c0a78fd7075e15ac25e8782821302040088877020b041449e892309723e52082c14f1c21) (q (ReplayFast.packedGroup 6 0x14c11f834b067e058c40381690aaa171437d805d0216043436840598012178c1d085e1001e0b8409981430da213ac02e8207038200fa02bc0450012178c1d085e1001e098402982e10266050c36884eb00ae0172022c089074a00242f185dd001e0e341c980e5008a01642ab829500b62a6c162875b1449016602280e507260e3402c80090bc6177400786f30dca1a7a02cc00f01ca02540228393071a02241d285e30bba0b144b681f90d41011607280890012178c1d185e1001e011414a8239013202542c1842f0b7e173423d864500b21b4c36681110d950116007804101ca002402d825b07460a8404c8095090207ca020c0090746003c02080e5051a0a3c02d8099012a160c23d842e8083010401f83a30bc2014c0228779005e0c5405e80d19fa201a409640bd874a03ac0298261001e1de41a0809d067a0d0c004800b0bc6177405e86a10a26243205ec0530ef20d0c19e869a80af0e4c1d285e30bba0c1c11e869b0afa2252020c5e10bc6003c0a182e10da213ac044800b026602f42d182650bba015c09485770ae6010202bc13304ca002400780d116c6015a068c13304ca002c2f185dd001e039c068817f02d2092404e857b0b0201063d6804116c60c4a0a5c6e90929050e00483a1061e0c4437686eb00b904de26d82d9103104a61d285e3074617842aa859d0b321b5208fc825105e18bc416408b801e06dc130808b049d030e004836b06da030a075c5dd0bc2213403940a19242391a019c029006603542ee800d03a2075c56e87968123024408f87c7007e1e1c7164091823e02442f385e9032102460758e611cca024451b8e5e812303ac7308091016617ac69d80a1007d047e6d880eb00ce3982048c12d0122169c73140eb8122398c71684b901221a52067c8b70065021601b803f00de033c1d18691086a1834096861d010a263471a40cf806e00fc3c3861d0ba616347188e35055a05cc71c872d081d02c6075811e815302c403680a88163033c096813d023e00cc048803f0162174c2c6861d056e38e40538e34819f04a401f8671019d04a605881291c763f3c18a8a5700ca36fa094c03701221c8409b831d1f9e2fe471a8523107e054c0944137844617a42588137055a28fa094c3b902f502a609e80b11cfe0c74054812d1f9e38c2054c11f015200fa08fc0f30cce012c08f8e4102520da47234129806e1984048411f806e024433080b1006e0244333804b0bd6047c73a831d09620ab43cc815f095a22641c4411f8cce09f433380b1023e0da4745411f806e02442f5831d0252220c08f41298cce350c380812906c60eba09bc31d154e1b72096c1371ce6012c741812d026e39cc0258e8310d238da09bc1431d06052c09b8e67029e00cc11082fa829f01bc6a283df077a134c16a4137806e04da0a5ce8d02863a0c23886b88293093c196834f03b5050e07983a5026e00dc733802514a235141ef8a2d075a10340c98e7a826f033c01f412d825a39ea048c1430096397c0798149007e024409b8e670cce09f41008d3a826f02c47358e3f063a04da0a4c0b11cd6050c71f89c91c59050e04d8090826f3f3c716412f8d2200fa048ce6112a2012c72f80911cce222c71f83a506b634ec4678e2c8123199c4458e3f01ea39840258e5f0122398402581511cbd04a61ee8b51075d02c6058804b12fe062473640b1816200cc09485f30bd222ca094c129088227342698b3f146601b4723412992fe02c4019866d025239e41618d3f025703cc13e41298cda03cc1b440b181e602240588542823f0884357411986ca06f208bcf69006e00e47a341138f8e01ca076c11f02522d84184816a80ef10e403b40b78026097c52b884b01da224203dc221117201ec00881df016e0bfc1398a108213025c01f40f9802a3ce2065c33b0195034e1d180f9079a059a065c2130642173a05ec01905c2034a057c015007d02860578e6480ef105c52f8414802b005404b88f300ed025e04b80150372028405e80cb0fde046207bc06d01b7052c16340cb809612b453a884911361b8c2f3830707260f0205ec097014202cc0dc80bd019612e4434846681973adc0578d4c817b012c0d48f688143005404b85f50742033405e898d01421e1c06540a1837201040258a75040a133406d80a10225036e7ba85c311a63dda05ec015012e02f4343850f0372102c2fa80cd004e0fac27c8615111a112c08440bd812e012c05e80150bea033423987a9022e04ac06d80f6825706e41028f790eba361a08bc10f0bea03340dc801d09161a5c0cc844b08a2034428b853f082e106c84386148227398c0348efc821323d44e040f78bea009c27c887881b717d4331815d0b7a139c50b891c812f025c08c80db0746005407b898d0212174a07bc5d3056e03da084c1b90409040607a83691ed503de33c8eb6812f005407b80970372184c7b080df90d23ac204bc4410fde276406f809681ef005404b86a508ca32946508f670a5a299c2cb841f09660eb423189d881bf12244e640978d4a107c3f783ad095a13647b08cad196205441ed856313990206132829c802b00540dc80730102025c08c4081837201cc06f81b900e6005406d8081023211040338a2d032a174c15b8eb5132e35341d2864081032d143e18eb2802b0054040402b9cd2018c7004015837201cc02580bd0372) (ReplayFast.packedGroup 6 0x1cc003800305ae02340498f891efe1a4c3f0409381e601cc046800300de001c16b8093100a249c7ca409381e601cc003800305ae01bc06a8a371d961f1c082408d81aa01ec11085fe80a31874028406980d2034c01987c709c6072a034c03300d2023410f821300661f1c03d809f007600a439e817708a2043c3b4824903de0694076408d813e00cc3e3833b00c2097404681df00020d64029809300760b743cb4093806601a63e3807b008a012c034408d808a00cc3e3807b067602343cb806980d2079c2418a2a811b0d3c22140618066263c4314045867600cc111899b029217cc1118625036a25d4109403b8316116c20a8a5d0aea00ea019c045117216dc2f480d50bb600cc0468061012602a4723409384fa01a46b3408d8bd2011401980d3106e17ac2e188b9009610042db808d012601a40968d3d1cea0fa456a87211605024e78684831e221c843288b02811b012c73880691e1500ce049808d008a16dc2f48095006639c204ac06901aa17a402285b7011a024c78580291342018c0634093811a011445c85b70bd617a40498da7057e04b2049c045011a1ea42db85e91d0201a478e408d8cf2023402285eb0b6e04b403180450bd603540a68e0b004a2682046c7a9008a22e40dc814d1139011601b808d008a024c04a8f61006e17ac01e84b701aa1ad456f8df70c1a35fa04ac093008a00dc2f583dd14ea228a049c045006e17ac01e85e90f523dca022c08d006e17a406a85db008a3d8c13e82011b090116049808d006e17ac01e8061008a3ac2030c0d50bb60f741c380611145024e069808d006e17ac01e85e91ece3dec3af8ebc811b024c06a880b0bb2033405a808c812700dc2ec80cd017d023612f855081173ac404581ad1bed022e0098eb110b2106c12f841714ae1d3c04e4089809601641d080371d6a01bc01189a900ce3712043c9750c4901d63e38dfa80bb1ea401e405b93fe00f2024c06b005d00f6024802f007a0166035809080130024320403d807a37fc024805780ce00ba01ec03d009200bc02b806d1e01015e02b8f6504be012401786a31efa07ac0df8f7480af008c1d080151e6a015c78083cd00b9015e00a8f35009200bc3f180671bfd012602d8f7500b23cd40248f6500de202c6c380751bfe004c0988a4f00ad01d60248f6500b63dd475c8b1d00c60242024c05b00923dd202dc0591e6a016c06a80f50f8e3c0402ec0651bfd016e0258f6500b23cd40c982011b0d012602481931b0d01663c38eb880af3de404b8f350f8e097c0a0818303b1012609d803d812e3cd2017c0491ed200bc3338f6d0cda015c7b8402f80923da40258f5f002a3cc402c803d005e040202cc1e500b237e40248f69037e01a40484059827a06ca024c049005e0792024cf6b1d6612e424d804900ba3602024c5951ed500be0178f6900b207ea017c02f00923db202cc02f148e3db2024c04b1ebe012404380588093097c0258f5f0bd237e402c8011010e06ac03a822f068a0ab40298065055200f455b8315034100be0178f690bd23acc0248f71011a2b1a017ceb300de02247af802f035a006402d40898be23acc25f88da80bb02cc7af405980b200bc7b44059802a3604798805900ba3dc47b686670bd609f407a803d036612c42378df8805f00bc6c040599e62360405a805880bb36044678eb280b7003c6fc40598f3637e202bceb30093012c7af84bf00920ab415e8f31119e0ebc6c083dd03563daa024c4bf13b5011625f89f280830024056402f830a3aca007c00f001a00262ee87c7001203ac1d08017802a012479740098082002404480dd0bc61784007801701160b84099814300ae1c94366401781ba3f3429487728013010406e83a501d60e841d18017026604d402c8009033a1314022802f0072045c79d81371e9900be1d283a30bc200bc02d80ef1f31016e1d185e1005e016c7688fa513923d3202dc3a3074a05c41d082d91032206c26d8106808b06741d185e100da00ba004c3a50012002c1d080c51502168427d401781ba03ac004800b002e0cdc02b8a99024a011402cc0c305d5015e00481a30c020312020c04100ae163401f878700d638e202bc03f0746163433940458012002c09989be808301041c08383058a010417383830bc61784022805713ee240a02bc3a501d60104044803f0012002c2f185dd074617841cb818f0a260164350896d00ad0166044803f074617840fc805780b600bc1d180690a69011602083970082022401f83a507461784022805700b2016e005819f0646058a02cc02f02e2016c1b88365015601a40b94057811201041738045007e0e8c2f0809300ae171c0bf802f00b2016e128831501a101661c08419074a133400585dd0bc209941b88bd11502047c269805903d21cfc1de4059874a0e843d2405785ce0e04005812901b24122022c5e30bba1b8c0c74041801e0104022805700b6016446e405b8082093412982ad038a00fa02cc2e10266050c3aa405780820934022800f00ae016402d84f709d6069402e813304c2014a02ec0eb0012002c1d0805d02360b8411f405b8012002c2f185e100b6270409085bd0b5626ba02dc3a301120e940b885e1005e00fc2f181330516014c80b86d106960cfc08582d1029602aa02cc05704a6011404483a501d6002400585e307420e8c2f0800f00b2))) (q (q (ReplayFast.packedGroup 6 0x6d400a805304e207fc1b68070802b17a402389750d5a0c5a008c00f0002088c19d8127065a0d3c1274001801e0cec00888f1002a000400d8017109605f400c821d03b20ab42c5401984e22c1200bc015001e006c014801111e2001c00b801900c6384c69581471c09006673c8db5124639b200bc01b0052019c03581231a3e185c6d94015801e004400a85d90d1e093c10f8315039d00560078011002a0e2c56e81c6802b003c3478011801e004413980c900ba07240304011801e097c03d8253000e004400a80631a560afc02f804b005217e470881031b91005673c80551b690046091841f176d003e0848007005e019c00a800f0026004400f400f800e00bc0358091002e17ac007801500562a8c01881eb003100ae003802f00ce005c00a8a47146e37f200fc9271a4d003e0078007005e019c0358dfb012200d46c18015000e249c0174017801e005c003802f053600f200bc03d002e27fa00ac0af002a06e4024800f01ae00ac6fd4015801e3d8400380df005d003e003802f00b20054025800f074a3cbc003802f00ce007c6fb4017800e107c017400f8096003c00b402b800e015a007c3a5000e00bc0338059000e00bc2208041145a007c693400b939a0544269852315f1001e015800b000e012c00b800f000e0e8c020809b0056002c007800700661f1c1d18041017d003e003800f015e1f1c019c67b0065003e015800b000e012c03b800f0056002c003897f003201e401e8ab9083605ec129804f049901e603b802b0016001c0258667005a153c77c812b1abd01de015800b00ee00f403c80651b8901e6015800b000e25fc47d801880ef001c025802b0016199c0328df70256349a007cef90326357a003c02b00163ad40038dfb002a02945238a5712e200f2001c003001d01ce00180ba809f000c027401f8006007a038c00313f500b6001802c80d3000c07f405d8006431a02dc0030e6d0136001850c808b000c4f440418006232201ac003008100960018a80801b000c0064007800600ac00580651dfa005405280710746009400381931b0623240714025800601c41d1897d00c6024453b84530289002e01280730676266c01a8045008e002a01ac03500e60094089807b0676016c02e804d02ce266c074809b0162170c09680691b662b5473a87210c7201f431b4069815236b43cd8d3680bb01cc04f809b00d1016e01a8073004a044c03d805b1f12367c3cd8e1a80b701cc01a8025022601ec09f84290d6d0136001807306760e8c02e403580e6012c24b873d02ee013421d826500d201140c64025804a01ca015c035005500962ec80250065008601088f1039209741ac8052804b00940054047843e17cc043403b84e60b74508403580e600ec00580470bb200961c580250069011e001803b090e01cc089805b00f202240c5853f00ee173426485230746033c005821f004a0bec16e821b0406011c21a848f0f5223040c98d56811301cc01d800b043e09cc030c4691602284201dc00300e60cec1d1803b00bb008486388f104e6072412e835914220b74029403b80ba094424380730066044c034805b0076062c065853d0e261c3c29180770b9a3f8426487ad02590176001848700e600cc089807b00d2016c1d1803b0316032c29e8a6d0a46151c3f680771fc2173409684fb075624c202dc00300e600a424b873d02ee268421d826500b604f40348045206e01946dc404d809a002a02dc00302ee09c424b8073074625f419d804d0196014c005825d00d201140308d37040e0282026c5f900520e2c01ac2dd038d00ae01a802b015e06e4024808a806b02bc0dc841b082a10ec024804d00b600d43e3405b89aa28cc19a404d815e17a43e3841b0372012420a843b066a3fe402d83a30852349c70083df131a29cc01e4035882e00d420a402b80b60174015804d0cf236143cd8dfc80b7000c10080ae80570244015805d0cf2016c1d1898d00c637f202ec0af0f8e291c2f4803d167212dc75b8adf1a9900ae057802b0f8e291c2f4803d1672069a015c11d0055013600180af0bd21f1c1d188c900ba263405c804d011201940aa8d5e81130554693404d9e06019470040358006104c30680af134200cc01a8a5680330234026802f003202240338e028113000c0468089074a2b82046c04d005e02240258f67124e3622044cf771d7a0134434802e809b0224026808d1c050136001804d0c1a3622026c04d03263d9a046c429075a0f7c6c480030746018c04888c901f102260268f6680eb084c039400980060022037c073059501360258f77002a0126024803f0006008c1d088c9135203f401787ef09720222024c03f009a097c04880490122018c21a8dc4809b00fc0488049049a093c08c831500ba17ac0e74043955a16cc5ae400b8a660c7c10940079e7a00dc7b04003800600dc03780f101e6001c74b87871ddd001e001803700de03cc005810f000e259c4778c3f188600e476d831d098e3f5c76b83b7009a263476a4007821e000c01b806f01e61e1c021400380de000c0798997000e1e1c052400781e601bc00180f11dfa035403280748007024c087806f01e601cc003800305ae035404a808d0226064c09f8923100902360468072812b01cc046810f012601bc0798073000e000c16b8f890d26035408986c9027d024e087806f01e6) (ReplayFast.packedGroup 5 0x1c4c6890e800f002c0fe80008007002c0028001006e00fc01c800d001e3b5476d8ed900063b0422080170775000e0038d53003a000c0b0400f800200140068037007e000401c800f1dce2d1476480071ab6007400180671ba5003e000806b00ce003c71c8dd1006a18c46ac400f8a5a019c0358b45001e00446e38dcd0f463482008c04d006a353c6aa841f10bd003e0008209010207a2006c00f001a07ac005800f088228b40338d531b9600d40358e32801f00040058037007e00440008037007e003c002806b0026005471788350752371c01a8d4e802b17bc0008037007e00343d183a91a6a29cc01184ce802700040358409006e3b0c07b8e34801f003c0058001006e00fc008c0831d81003e000800d000a00dc01f80390a5a01ac0078ec31dba38d42fa866300461d2c248806709a637342d78475006a1b94203400f800201ac01b803f00ce003c7178dc7006a18c46a7400f800201ac2048037066201b406d812c801b002c0028001006e00fc01c8ee11db6003476485a706623b92006c001006e00fc2208001007201ac0338e3b1ba600d45168d5a8017003c0088013009600140008037007e00e40058ec31d8a2a247638ebf14c601a2005c001001e0044009800d000a00540058d5900d6019c71c80351ba1002e00080050026004400780150cd6002a00ac037007e00e47668ecf014e3b42007c00f0022004c006800100960e9400280150036371c58980728037000400280130022003c00a801b0cce003402d801f0012005c6aa401f802e373200dc013001a355c0048dce802b005433381f4802b012c0338ecd1d7e005c02d400f802200340008037007e00e47698067001d00460008037007e00e40028013074a00447708ee5131a0832008c001006e00fc01c80050026005403f8011000a00346aa8009030e37340328e988023000401b803f007200140098015074a005c008866b131a01142f7852309ea023c0708e9a802300340088d59003300240328dd0802f0f6439d82d906de1f4432783b50c8d005602583a51d863b24762802d131a148c2a780c11d8d004e0008037025d00460c38e9c801f356c7698dd300d600d471d400d800200dc01f80078c620002002c051000302bc00780070676000400a80050b6e22e400880750272097c00981f710c50016007801704be004c2ff837b000a0ab400681f1210a2d6a00bc00f002e000419d800702720324010805c802f0054000800f000e0e0c1c58999065211a409c40158002003c00380cb043e00442ff803b02710046007838b00020cec00385b7117202dc09c4001801e0cec00085f3044617a42ff801104ba)) (q (ReplayFast.packedGroup 3 0x431880370d2210dc2e98d570012028c03280631d3604b407d876f001f1a0c13b8792801b001c0058001006e00fc0098001007218c400a800d001e356400c8e9c801f0054000800f0be203ec01381990876010c556853104d238a2007c00f002214c459680c0802b005400080371ab200246e880631c7203ec0378ec709a61a0a00ac58d0001004e0008037007e00e40028ee11dbe0b641558fdd0fa20c7471a84d300de3a62008ce9d1d26136c0d783bf05a210ec807885b14ba167c012400f9ab235245968d4e801b000401c8e9f000200e43188d5b001201946e940078006002c0028001006e00fc76a8ecb0746) (ReplayFast.packedGroup 2 0x200dc01f87870002000c0068007006e00fc00580050c62354400782c70012163476840099d9a00043188d51001237242e9869100c6021415684d709da0452007c06500123722006c001001a001c0058005006e00fc31880111aaa00246e6806500c63a6471a8521001e3b0a008c3a3131a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43393 : (runProg 6 (evenMask 217) (s43393,get4 s43393 0) p43393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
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
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h34 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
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
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u168 := (R Z3691 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u5 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s43393 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z985 u81 81),Z5501,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1867 u98 98),Z6118,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2646,Z6969,Z2646,Z2646⟩⟩,⟨⟨Z284,Z4877,Z284,Z284⟩,⟨(R u32 Z1212 32),Z5652,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2073 112),Z6348,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7152,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5083,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1444 96),Z5783,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),Z6632,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3109,Z7420,Z3109,Z3109⟩⟩,⟨⟨(R Z718 u74 74),Z5291,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1643 96),Z5872,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),Z6810,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3434,Z7770,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4556,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,Z5555,Z1018,Z1018⟩,⟨(R u34 Z1931 34),Z6165,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2674,Z7021,Z2674,Z2674⟩⟩,⟨⟨(R u5 Z302 5),Z4917,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1250,Z5698,Z1250,Z1250⟩,⟨Z2128,Z6413,Z2128,Z2128⟩,⟨Z2997,(R Z7202 u74 74),Z2997,Z2997⟩⟩,⟨⟨(R u75 Z560 75),Z5137,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u85 Z1501 85),Z5809,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2287 112),(R Z6714 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u54 Z3163 54),Z7472,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u75 Z767 75),Z5353,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5970,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2432 112),Z6866,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3515,Z7815,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z177,Z4741,Z177,Z177⟩,⟨Z1038,Z5582,Z1038,Z1038⟩,⟨(R u55 Z1989 55),(R Z6206 u74 74),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 Z2796 55),Z7073,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z346,Z4969,Z346,Z346⟩,⟨Z1348,Z5729,Z1348,Z1348⟩,⟨Z2159,Z6446,Z2159,Z2159⟩,⟨Z3041,(R Z7258 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z621,Z5184,Z621,Z621⟩,⟨(R u96 Z1548 96),Z5831,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2332,Z6741,Z2332,Z2332⟩,⟨(R u55 Z3226 55),Z7536,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5386,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1796,Z6026,Z1796,Z1796⟩,⟨(R u112 Z2475 112),(R Z6902 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3710⟩⟩,⟨⟨⟨Z193,Z4792,Z193,Z193⟩,⟨(R u85 Z1129 85),Z5623,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2032 48),Z6314,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2892 u118 118),Z7099,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z385,Z5060,Z385,Z385⟩,⟨(R u75 Z1396 75),Z5749,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2217,Z6602,Z2217,Z2217⟩,⟨Z3078,(R Z7282 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z663,Z5237,Z663,Z663⟩,⟨(R u32 Z1582 32),Z5855,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2348,Z6784,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7598,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z934 u81 81),Z5414,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1828,Z6076,Z1828,Z1828⟩,⟨(R u113 Z2513 113),Z6943,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z5508,Z992,Z992⟩,⟨Z1871,Z6137,Z1871,Z1871⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7003,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z288,Z4882,Z288,Z288⟩,⟨(R u32 Z1219 32),Z5668,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,Z6368,Z2084,Z2084⟩,⟨Z2983,Z7161,Z2983,Z2983⟩⟩,⟨⟨(R u75 Z542 75),Z5104,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1451 96),Z5788,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),Z6648,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7454,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z723 u74 74),Z5307,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1647 96),Z5922,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2403 48),Z6817,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3452,Z7776,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,Z5560,Z1023,Z1023⟩,⟨(R u54 (R u34 Z1943 34) 54),(R Z6176 u74 74),(R u54 (R u34 Z1943 34) 54),(R u54 (R u34 Z1943 34) 54)⟩,⟨Z2678,(R Z7038 u74 74),Z2678,Z2678⟩⟩,⟨⟨Z309,Z4922,Z309,Z309⟩,⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),Z5703,(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨Z2134,Z6418,Z2134,Z2134⟩,⟨Z3006,(R Z7209 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u75 Z564 75),Z5143,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R Z1515 u89 89),Z5813,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2303,Z6722,Z2303,Z2303⟩,⟨(R u54 Z3176 54),Z7478,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5362,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),Z5996,(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2436 112),Z6882,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3572,Z7821,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z181,Z4751,Z181,Z181⟩,⟨(R u85 Z1070 85),Z5586,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u55 Z1996 55),(R Z6212 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z7079,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R Z350 u69 69),Z5001,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5734,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6571,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3045,(R Z7264 u74 74),Z3045,Z3045⟩⟩,⟨⟨Z628,Z5188,Z628,Z628⟩,⟨(R u96 Z1558 96),Z5835,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2336,(R Z6749 u74 74),Z2336,Z2336⟩,⟨Z3250,Z7540,Z3250,Z3250⟩⟩,⟨⟨Z921,Z5392,Z921,Z921⟩,⟨Z1801,(R Z6036 u74 74),Z1801,Z1801⟩,⟨(R u112 Z2479 112),(R Z6909 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3724⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4822,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u55 Z1167 55),Z5629,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2044 48),Z6319,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),Z7105,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z400,Z5064,Z400,Z400⟩,⟨(R u75 Z1406 75),Z5758,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2224 75),Z6607,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3086,Z7398,Z3086,Z3086⟩⟩,⟨⟨(R Z669 u69 69),Z5264,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1602 96),Z5859,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),Z6790,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3337,Z7605,Z3337,Z3337⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5436,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u34 Z1834 34),Z6090,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2552 113),Z6950,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4172,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5526,Z999,Z999⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6142,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2663,Z7009,Z2663,Z2663⟩⟩,⟨⟨Z292,Z4903,Z292,Z292⟩,⟨(R u96 Z1235 96),Z5679,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6372,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2988,(R Z7189 u74 74),Z2988,Z2988⟩⟩,⟨⟨(R u75 Z548 75),Z5117,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1458 96),Z5794,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z6668,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3147,Z7460,Z3147,Z3147⟩⟩,⟨⟨Z740,Z5312,Z740,Z740⟩,⟨(R u96 Z1651 96),Z5954,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2407 48),Z6853,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3460,Z7784,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z4696,Z160,Z160⟩,⟨Z1028,Z5564,Z1028,Z1028⟩,⟨(R Z1972 u98 98),(R Z6184 u74 74),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u54 Z2749 54),(R Z7045 u74 74),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨(R u5 Z316 5),Z4928,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u25 Z1311 25),Z5712,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨Z2139,Z6423,Z2139,Z2139⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7218 u74 74),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z591,Z5147,Z591,Z591⟩,⟨(R u32 Z1523 32),Z5823,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2314,Z6728,Z2314,Z2314⟩,⟨(R Z3206 u118 118),Z7493,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5369,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),Z6002,(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u48 Z2462 48),Z6888,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3615⟩⟩,⟨⟨⟨Z185,Z4774,Z185,Z185⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5597,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2014,(R Z6226 u74 74),Z2014,Z2014⟩,⟨(R u55 (R u54 Z2841 54) 55),Z7086,(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩⟩,⟨⟨Z356,Z5016,Z356,Z356⟩,⟨Z1360,Z5741,Z1360,Z1360⟩,⟨(R (R Z2188 u74 74) u98 98),Z6578,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3049,(R Z7270 u74 74),Z3049,Z3049⟩⟩,⟨⟨(R (R Z641 u9 9) u141 141),Z5198,(R (R Z641 u9 9) u141 141),(R (R Z641 u9 9) u141 141)⟩,⟨(R u32 Z1573 32),Z5845,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2340,(R Z6756 u74 74),Z2340,Z2340⟩,⟨Z3264,Z7546,Z3264,Z3264⟩⟩,⟨⟨Z925,Z5396,Z925,Z925⟩,⟨Z1813,Z6052,Z1813,Z1813⟩,⟨(R u112 Z2483 112),(R Z6915 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3760⟩⟩,⟨⟨⟨Z247,Z4858,Z247,Z247⟩,⟨(R u85 Z1185 85),Z5636,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2053 u168 168),Z6326,(R Z2053 u168 168),(R Z2053 u168 168)⟩,⟨Z2946,Z7139,Z2946,Z2946⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z5069,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u32 Z1419 32),Z5765,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,Z6620,Z2229,Z2229⟩,⟨Z3093,Z7405,Z3093,Z3093⟩⟩,⟨⟨Z677,Z5269,Z677,Z677⟩,⟨(R u96 Z1606 96),Z5864,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z6797,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3370,Z7611,Z3370,Z3370⟩⟩,⟨⟨Z968,Z5476,Z968,Z968⟩,⟨Z1851,Z6098,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z6956,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4492,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1014,Z5541,Z1014,Z1014⟩,⟨(R (R Z1923 u69 69) u117 117),Z6158,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2670,Z7015,Z2670,Z2670⟩⟩,⟨⟨(R Z296 u69 69),Z4912,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1242 96),Z5684,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2116,Z6392,Z2116,Z2116⟩,⟨Z2993,(R Z7196 u74 74),Z2993,Z2993⟩⟩,⟨⟨(R u75 Z556 75),Z5125,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u25 Z1473 25),Z5801,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u112 Z2280 112),Z6704,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3155 u117 117),Z7466,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z748,Z5336,Z748,Z748⟩,⟨(R u96 Z1655 96),Z5959,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z6860,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3467,Z7801,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4720,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1034,Z5574,Z1034,Z1034⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6202 u74 74),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7051 u74 74),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z334,Z4938,Z334,Z334⟩,⟨(R u25 Z1316 25),Z5721,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u34 Z2145 34),Z6438,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3031,(R Z7224 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z611,Z5161,Z611,Z611⟩,⟨(R u32 Z1534 32),Z5827,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,Z6734,Z2327,Z2327⟩,⟨Z3211,Z7500,Z3211,Z3211⟩⟩,⟨⟨Z883,Z5376,Z883,Z883⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6018,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2471 48),Z6895,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3620⟩⟩,⟨⟨⟨Z189,Z4778,Z189,Z189⟩,⟨(R u85 Z1122 85),Z5613,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2024 u119 119),Z6294,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u55 Z2847 55),Z7092,(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨Z378,Z5040,Z378,Z378⟩,⟨(R u25 Z1375 25),Z5745,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2201,Z6596,Z2201,Z2201⟩,⟨Z3054,(R Z7276 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z651,Z5228,Z651,Z651⟩,⟨(R u32 Z1578 32),Z5850,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2344,(R Z6762 u74 74),Z2344,Z2344⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7555,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z930 u81 81),Z5408,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1818,Z6070,Z1818,Z1818⟩,⟨(R u113 Z2506 113),Z6937,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3764⟩⟩,⟨⟨⟨Z261,Z4863,Z261,Z261⟩,⟨(R Z1199 u119 119),Z5648,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2065 112),Z6342,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,Z7146,Z2965,Z2965⟩⟩,⟨⟨Z472,Z5075,Z472,Z472⟩,⟨(R u32 Z1430 32),Z5776,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2235 75),Z6624,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3103,Z7414,Z3103,Z3103⟩⟩,⟨⟨Z695,Z5283,Z695,Z695⟩,⟨(R u32 Z1628 32),Z5868,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),Z6803,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,Z7620,Z3395,Z3395⟩⟩,⟨⟨Z980,Z5482,Z980,Z980⟩,⟨Z1863,(R Z6104 u74 74),Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z6963,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z986 u81 81),Z5503,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1868 u98 98),Z6120,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2647,Z6970,Z2647,Z2647⟩⟩,⟨⟨Z285,Z4878,Z285,Z285⟩,⟨(R u32 Z1215 32),Z5658,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),Z6350,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2976,Z7155,Z2976,Z2976⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5084,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1445 96),Z5784,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),Z6641,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,Z7421,Z3115,Z3115⟩⟩,⟨⟨(R Z719 u74 74),Z5303,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1644 96),Z5882,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),Z6811,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3437,Z7773,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,Z5556,Z1019,Z1019⟩,⟨(R u54 Z1934 54),Z6166,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2675,Z7024,Z2675,Z2675⟩⟩,⟨⟨(R u5 Z303 5),Z4919,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R u25 Z1255 25),Z5699,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2130,Z6414,Z2130,Z2130⟩,⟨Z2998,(R Z7206 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R u75 Z561 75),Z5138,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u85 Z1506 85),Z5810,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2295,Z6716,Z2295,Z2295⟩,⟨(R u54 Z3166 54),Z7473,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u75 Z768 75),Z5358,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5974,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2433 112),Z6867,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3564,Z7816,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z178,Z4742,Z178,Z178⟩,⟨Z1039,Z5583,Z1039,Z1039⟩,⟨Z1990,(R Z6207 u74 74),Z1990,Z1990⟩,⟨(R u55 Z2797 55),Z7074,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R Z347 u69 69),Z4972,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1351,Z5730,Z1351,Z1351⟩,⟨Z2165,Z6448,Z2165,Z2165⟩,⟨Z3042,(R Z7259 u74 74),Z3042,Z3042⟩⟩,⟨⟨Z622,Z5185,Z622,Z622⟩,⟨(R u96 Z1549 96),Z5832,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2333,Z6742,Z2333,Z2333⟩,⟨(R u55 Z3228 55),Z7537,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5388,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1797,Z6028,Z1797,Z1797⟩,⟨(R u112 Z2476 112),(R Z6903 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3716⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4814,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R Z1147 u118 118),Z5624,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2035 48),Z6316,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2921 113),Z7100,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z386,Z5061,Z386,Z386⟩,⟨(R u75 Z1403 75),Z5751,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2218,Z6603,Z2218,Z2218⟩,⟨Z3080,(R Z7290 u74 74),Z3080,Z3080⟩⟩,⟨⟨(R Z665 u69 69),Z5242,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1599 96),Z5856,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),Z6785,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3331,Z7599,Z3331,Z3331⟩⟩,⟨⟨Z936,Z5415,Z936,Z936⟩,⟨(R u34 Z1831 34),Z6078,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2518 113),Z6944,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4124,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,Z5511,Z993,Z993⟩,⟨Z1873,Z6138,Z1873,Z1873⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7006,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z289,Z4897,Z289,Z289⟩,⟨(R u32 Z1221 32),Z5669,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6369,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2984,Z7162,Z2984,Z2984⟩⟩,⟨⟨(R u75 Z544 75),Z5105,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1452 96),Z5789,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),Z6652,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7455,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z724,Z5308,Z724,Z724⟩,⟨(R u96 Z1648 96),Z5930,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2404 48),Z6848,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3454,Z7779,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z4648,Z141,Z141⟩,⟨Z1024,Z5561,Z1024,Z1024⟩,⟨Z1954,(R Z6178 u74 74),Z1954,Z1954⟩,⟨Z2679,(R Z7039 u74 74),Z2679,Z2679⟩⟩,⟨⟨Z310,Z4924,Z310,Z310⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),Z5704,(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨Z2135,Z6420,Z2135,Z2135⟩,⟨Z3009,(R Z7212 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z565,Z5144,Z565,Z565⟩,⟨(R u32 Z1520 32),Z5814,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2307,Z6723,Z2307,Z2307⟩,⟨Z3181,Z7486,Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5363,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162),Z5997,(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162)⟩,⟨(R u112 Z2437 112),(R Z6884 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3575⟩⟩,⟨⟨⟨Z182,Z4757,Z182,Z182⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5589,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2004,(R Z6221 u74 74),Z2004,Z2004⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z7080,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R Z352 u69 69),Z5007,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5737,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2185 u74 74),Z6572,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3046,(R Z7265 u74 74),Z3046,Z3046⟩⟩,⟨⟨(R u5 Z632 5),Z5189,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1559 96),Z5836,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2337,(R Z6750 u74 74),Z2337,Z2337⟩,⟨Z3260,Z7543,Z3260,Z3260⟩⟩,⟨⟨Z922,Z5393,Z922,Z922⟩,⟨Z1808,Z6042,Z1808,Z1808⟩,⟨(R u112 Z2480 112),(R Z6910 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3735⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4825,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u55 Z1168 55),Z5630,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u48 Z2047 48),Z6320,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2933 113),Z7106,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z403,Z5066,Z403,Z403⟩,⟨(R Z1408 u89 89),Z5759,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u75 Z2225 75),Z6608,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3087,Z7402,Z3087,Z3087⟩⟩,⟨⟨(R Z670 u69 69),Z5265,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1603 96),Z5861,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),Z6791,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3339,Z7606,Z3339,Z3339⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5453,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1837,Z6092,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6951,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4216,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,Z5529,Z1002,Z1002⟩,⟨Z1899,Z6144,Z1899,Z1899⟩,⟨Z2664,Z7010,Z2664,Z2664⟩⟩,⟨⟨Z293,Z4904,Z293,Z293⟩,⟨(R u96 Z1236 96),Z5681,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2110,Z6374,Z2110,Z2110⟩,⟨Z2989,(R Z7193 u74 74),Z2989,Z2989⟩⟩,⟨⟨(R u75 Z550 75),Z5118,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨Z1463,Z5798,Z1463,Z1463⟩,⟨(R u112 Z2274 112),Z6670,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3150,Z7461,Z3150,Z3150⟩⟩,⟨⟨(R Z745 u11 11),Z5330,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1652 96),Z5956,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),Z6854,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3462,Z7795,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z161,Z4708,Z161,Z161⟩,⟨Z1029,Z5565,Z1029,Z1029⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6198 u74 74),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u54 Z2750 54),(R Z7046 u74 74),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z320,Z4932,Z320,Z320⟩,⟨(R u25 Z1312 25),Z5713,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u34 Z2141 34),Z6424,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7219 u74 74),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 Z599 75),Z5148,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1531 32),Z5824,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,Z6729,Z2315,Z2315⟩,⟨Z3207,Z7494,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5370,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,Z6004,Z1765,Z1765⟩,⟨(R u48 Z2465 48),Z6892,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3616⟩⟩,⟨⟨⟨Z186,Z4775,Z186,Z186⟩,⟨Z1095,Z5601,Z1095,Z1095⟩,⟨Z2016,(R Z6228 u74 74),Z2016,Z2016⟩,⟨(R u55 (R u54 Z2843 54) 55),Z7087,(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩⟩,⟨⟨Z357,Z5019,Z357,Z357⟩,⟨(R u25 Z1362 25),Z5742,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2189,Z6580,Z2189,Z2189⟩,⟨Z3050,(R Z7271 u74 74),Z3050,Z3050⟩⟩,⟨⟨Z645,Z5223,Z645,Z645⟩,⟨(R u32 Z1575 32),Z5847,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2341,(R Z6757 u74 74),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7549,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z926,Z5404,Z926,Z926⟩,⟨Z1814,Z6065,Z1814,Z1814⟩,⟨(R u112 Z2484 112),(R Z6916 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3761⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4859,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u85 Z1186 85),Z5643,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2058 112),Z6328,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,Z7142,Z2958,Z2958⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5070,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u32 Z1420 32),Z5766,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2230 75),Z6621,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3094,Z7408,Z3094,Z3094⟩⟩,⟨⟨Z678,Z5272,Z678,Z678⟩,⟨(R u96 Z1607 96),Z5865,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),Z6798,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3392,Z7612,Z3392,Z3392⟩⟩,⟨⟨Z969,Z5478,Z969,Z969⟩,⟨Z1852,Z6100,Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z6957,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1015,Z5543,Z1015,Z1015⟩,⟨Z1924,Z6160,Z1924,Z1924⟩,⟨Z2671,Z7016,Z2671,Z2671⟩⟩,⟨⟨(R Z297 u69 69),Z4913,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1244 96),Z5692,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2121,Z6396,Z2121,Z2121⟩,⟨Z2994,(R Z7199 u74 74),Z2994,Z2994⟩⟩,⟨⟨(R u75 Z557 75),Z5126,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u25 Z1479 25),Z5803,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u112 Z2281 112),Z6708,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3156 u117 117),Z7467,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z749 u11 11),Z5339,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1656 96),Z5960,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),Z6861,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3510,Z7802,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z172,Z4732,Z172,Z172⟩,⟨Z1035,Z5576,Z1035,Z1035⟩,⟨Z1977,(R Z6203 u74 74),Z1977,Z1977⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7052 u74 74),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z335,Z4939,Z335,Z335⟩,⟨(R u25 Z1317 25),Z5724,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2146,Z6440,Z2146,Z2146⟩,⟨Z3032,(R Z7225 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R Z617 u74 74),Z5164,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1535 32),Z5828,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,Z6735,Z2328,Z2328⟩,⟨(R u55 Z3222 55),Z7531,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z894,Z5377,Z894,Z894⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6020,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2472 112),Z6898,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3656⟩⟩,⟨⟨⟨Z190,Z4780,Z190,Z190⟩,⟨(R u85 Z1124 85),Z5618,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2025,Z6296,Z2025,Z2025⟩,⟨(R (R Z2887 u118 118) u119 119),Z7093,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z379,Z5052,Z379,Z379⟩,⟨(R Z1385 u11 11),Z5746,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2203,Z6598,Z2203,Z2203⟩,⟨Z3055,(R Z7277 u74 74),Z3055,Z3055⟩⟩,⟨⟨Z654,Z5231,Z654,Z654⟩,⟨(R u32 Z1579 32),Z5851,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2345,(R Z6763 u74 74),Z2345,Z2345⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7556,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z931 u81 81),Z5409,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u34 Z1819 34),Z6071,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2508 113),Z6938,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3830⟩⟩,⟨⟨⟨Z262,Z4867,Z262,Z262⟩,⟨(R u32 Z1203 32),Z5649,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),Z6344,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7149,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z475,Z5077,Z475,Z475⟩,⟨(R u32 Z1431 32),Z5778,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2236,Z6626,Z2236,Z2236⟩,⟨Z3104,Z7415,Z3104,Z3104⟩⟩,⟨⟨Z697,Z5286,Z697,Z697⟩,⟨(R u32 Z1629 32),Z5869,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),Z6804,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,Z7622,Z3397,Z3397⟩⟩,⟨⟨Z981,Z5490,Z981,Z981⟩,⟨Z1864,Z6110,Z1864,Z1864⟩,⟨(R Z2626 u119 119),Z6964,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z988 u81 81),Z5505,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1869,Z6134,Z1869,Z1869⟩,⟨Z2648,Z7001,Z2648,Z2648⟩⟩,⟨⟨Z286,Z4879,Z286,Z286⟩,⟨(R u32 Z1216 32),Z5661,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2076 112),Z6352,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2978,Z7156,Z2978,Z2978⟩⟩,⟨⟨(R u75 Z539 75),Z5091,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1446 96),Z5785,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),Z6642,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,Z7422,Z3121,Z3121⟩⟩,⟨⟨(R Z720 u74 74),Z5305,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1645 96),(R Z5887 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),Z6812,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3439,Z7774,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4596,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1021,Z5557,Z1021,Z1021⟩,⟨(R u54 (R u34 Z1936 34) 54),Z6168,(R u54 (R u34 Z1936 34) 54),(R u54 (R u34 Z1936 34) 54)⟩,⟨Z2676,Z7026,Z2676,Z2676⟩⟩,⟨⟨(R u5 Z304 5),Z4920,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153),Z5700,(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153),(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153)⟩,⟨Z2131,Z6415,Z2131,Z2131⟩,⟨Z2999,(R Z7207 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z562 75),Z5139,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u85 Z1507 85),Z5811,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2301,Z6717,Z2301,Z2301⟩,⟨(R u54 Z3167 54),Z7476,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z774,Z5359,Z774,Z774⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5978,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2434 112),Z6868,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3566,Z7817,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z179,Z4747,Z179,Z179⟩,⟨Z1040,Z5584,Z1040,Z1040⟩,⟨(R u55 Z1993 55),(R Z6208 u74 74),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2807 55),Z7075,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R Z348 u69 69),Z4981,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5731,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2168,Z6569,Z2168,Z2168⟩,⟨Z3043,(R Z7262 u74 74),Z3043,Z3043⟩⟩,⟨⟨(R u5 Z626 5),Z5186,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1556 96),Z5833,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2334,Z6745,Z2334,Z2334⟩,⟨(R u55 Z3229 55),Z7538,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5389,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1798,Z6030,Z1798,Z1798⟩,⟨(R u112 Z2477 112),(R Z6904 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3719⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4816,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1148,Z5625,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z6317,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2924 113),Z7101,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z391,Z5062,Z391,Z391⟩,⟨Z1404,Z5752,Z1404,Z1404⟩,⟨(R u75 Z2219 75),Z6604,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3081,(R Z7291 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R Z666 u69 69),Z5257,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1600 96),Z5857,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),Z6786,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3333,Z7602,Z3333,Z3333⟩⟩,⟨⟨Z941,Z5416,Z941,Z941⟩,⟨(R u34 Z1832 34),Z6080,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6945,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4148,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z995,Z5513,Z995,Z995⟩,⟨(R u5 Z1875 5),Z6139,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7007,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z290,Z4899,Z290,Z290⟩,⟨(R u96 Z1229 96),Z5671,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6370,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2985,Z7170,Z2985,Z2985⟩⟩,⟨⟨(R u75 Z545 75),Z5111,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1456 96),Z5792,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z6661,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7458,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z738,Z5309,Z738,Z738⟩,⟨(R u96 Z1649 96),Z5942,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),Z6849,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3455,Z7780,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z158,Z4660,Z158,Z158⟩,⟨Z1025,Z5562,Z1025,Z1025⟩,⟨Z1959,(R Z6180 u74 74),Z1959,Z1959⟩,⟨Z2680,(R Z7040 u74 74),Z2680,Z2680⟩⟩,⟨⟨(R u5 Z314 5),Z4926,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1307,Z5706,Z1307,Z1307⟩,⟨Z2136,Z6421,Z2136,Z2136⟩,⟨Z3018,(R Z7213 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R Z588 u11 11),Z5145,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1521 32),Z5815,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2312,Z6724,Z2312,Z2312⟩,⟨Z3190,Z7487,Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5365,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),Z5999,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u48 Z2457 48),Z6886,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3579⟩⟩,⟨⟨⟨Z183,Z4758,Z183,Z183⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5594,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2007,(R Z6222 u74 74),Z2007,Z2007⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z7081,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨Z353,Z5013,Z353,Z353⟩,⟨(R (R Z1358 u74 74) u89 89),Z5738,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R Z2186 u74 74) u98 98),Z6574,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3047,(R Z7266 u74 74),Z3047,Z3047⟩⟩,⟨⟨Z634,Z5190,Z634,Z634⟩,⟨(R u96 Z1560 96),Z5837,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2338,(R Z6751 u74 74),Z2338,Z2338⟩,⟨(R Z3261 u119 119),Z7544,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z923,Z5394,Z923,Z923⟩,⟨Z1810,Z6044,Z1810,Z1810⟩,⟨(R u112 Z2481 112),(R Z6911 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3758⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4848,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u85 Z1175 85),Z5634,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2048 48),Z6322,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),Z7137,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z404,Z5067,Z404,Z404⟩,⟨(R u32 Z1414 32),Z5760,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,Z6617,Z2226,Z2226⟩,⟨Z3088,Z7403,Z3088,Z3088⟩⟩,⟨⟨Z671,Z5266,Z671,Z671⟩,⟨(R u96 Z1604 96),Z5862,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),Z6792,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3341,Z7609,Z3341,Z3341⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5459,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1843,Z6094,Z1843,Z1843⟩,⟨(R (R Z2574 u98 98) u118 118),Z6952,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4228,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1005,Z5537,Z1005,Z1005⟩,⟨(R (R Z1920 u69 69) u117 117),Z6146,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2668,Z7013,Z2668,Z2668⟩⟩,⟨⟨(R Z294 u69 69),Z4910,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1238 96),Z5682,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2113,Z6376,Z2113,Z2113⟩,⟨Z2990,(R Z7194 u74 74),Z2990,Z2990⟩⟩,⟨⟨(R u75 Z551 75),Z5120,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨Z1466,Z5799,Z1466,Z1466⟩,⟨(R u112 Z2275 112),Z6672,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3152 u117 117),Z7462,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z746 u11 11),Z5332,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1653 96),Z5957,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2409 48),Z6856,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3463,Z7797,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4712,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1030,Z5570,Z1030,Z1030⟩,⟨(R Z1974 u118 118),(R Z6200 u74 74),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 Z2754 54),(R Z7047 u74 74),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z332,Z4934,Z332,Z332⟩,⟨(R u25 Z1314 25),Z5714,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨Z2142,Z6426,Z2142,Z2142⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7220 u74 74),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 Z600 75),Z5152,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1532 32),Z5825,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2319,(R Z6731 u74 74),Z2319,Z2319⟩,⟨(R Z3208 u118 118),Z7498,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5374,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,Z6006,Z1770,Z1770⟩,⟨(R u48 Z2466 48),Z6893,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3618⟩⟩,⟨⟨⟨Z187,Z4776,Z187,Z187⟩,⟨(R u54 Z1113 54),Z5603,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2018,(R Z6230 u74 74),Z2018,Z2018⟩,⟨(R u55 (R u54 Z2844 54) 55),Z7088,(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩⟩,⟨⟨Z359,Z5020,Z359,Z359⟩,⟨(R u25 Z1371 25),Z5743,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2191,Z6592,Z2191,Z2191⟩,⟨Z3051,(R Z7272 u74 74),Z3051,Z3051⟩⟩,⟨⟨Z647,Z5225,Z647,Z647⟩,⟨(R u32 Z1576 32),Z5848,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2342,(R Z6758 u74 74),Z2342,Z2342⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7550,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z927,Z5405,Z927,Z927⟩,⟨Z1815,Z6066,Z1815,Z1815⟩,⟨(R u112 Z2485 112),Z6932,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3762⟩⟩,⟨⟨⟨(R u5 Z251 5),Z4860,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u85 Z1188 85),Z5644,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2061 112),Z6338,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,Z7144,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z450 65),Z5071,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1425 32),Z5767,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2231 75),Z6622,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3098,Z7409,Z3098,Z3098⟩⟩,⟨⟨Z679,Z5280,Z679,Z679⟩,⟨(R u96 Z1608 96),Z5866,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z6799,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3393,Z7615,Z3393,Z3393⟩⟩,⟨⟨Z971,Z5479,Z971,Z971⟩,⟨Z1853,(R Z6101 u74 74),Z1853,Z1853⟩,⟨(R u113 Z2615 113),Z6958,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4512,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,Z5547,Z1016,Z1016⟩,⟨(R u54 Z1927 54),Z6162,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2672,Z7019,Z2672,Z2672⟩⟩,⟨⟨(R Z298 u69 69),Z4915,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1245 96),Z5694,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2122,Z6398,Z2122,Z2122⟩,⟨Z2995,(R Z7200 u74 74),Z2995,Z2995⟩⟩,⟨⟨(R u75 Z558 75),Z5127,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u25 Z1485 25),Z5805,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2285 112),Z6712,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3157 u117 117),Z7468,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u75 Z761 75),Z5342,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1657 96),(R Z5962 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),Z6862,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3512,Z7806,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z173,Z4733,Z173,Z173⟩,⟨Z1036,Z5580,Z1036,Z1036⟩,⟨(R u55 Z1980 55),(R Z6204 u74 74),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7068,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z336,Z4943,Z336,Z336⟩,⟨Z1327,Z5726,Z1327,Z1327⟩,⟨(R u34 Z2151 34),Z6442,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z3035,(R Z7226 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z618,Z5173,Z618,Z618⟩,⟨(R u96 Z1546 96),Z5829,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,Z6739,Z2329,Z2329⟩,⟨Z3224,Z7532,Z3224,Z3224⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5378,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6022,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2473 112),Z6899,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3658⟩⟩,⟨⟨⟨Z191,Z4785,Z191,Z191⟩,⟨(R u85 Z1126 85),Z5621,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2027 u119 119),Z6298,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z2888 u118 118) u119 119),Z7094,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z380,Z5053,Z380,Z380⟩,⟨(R u75 Z1394 75),Z5747,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2212 u11 11),Z6600,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3075,(R Z7280 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z656,Z5234,Z656,Z656⟩,⟨(R u32 Z1580 32),Z5852,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2346,Z6779,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7564,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z932 u81 81),Z5411,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u34 Z1821 34),Z6072,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2509 113),Z6939,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3858⟩⟩,⟨⟨⟨Z263,Z4874,Z263,Z263⟩,⟨(R u32 Z1209 32),Z5650,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),Z6345,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7150,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z478,Z5078,Z478,Z478⟩,⟨(R u32 Z1432 32),Z5779,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),Z6628,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3105,Z7416,Z3105,Z3105⟩⟩,⟨⟨Z705,Z5288,Z705,Z705⟩,⟨(R u32 Z1632 32),Z5870,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),Z6805,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,Z7631,Z3399,Z3399⟩⟩,⟨⟨(R Z983 u81 81),Z5492,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1865 u98 98),Z6112,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2628,Z6965,Z2628,Z2628⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5506,Z989,Z989⟩,⟨(R Z1870 u98 98),Z6136,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7002,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z287,Z4880,Z287,Z287⟩,⟨(R u32 Z1218 32),Z5667,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,⟨Z2982,Z7157,Z2982,Z2982⟩⟩,⟨⟨(R u75 Z541 75),Z5097,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1450 96),Z5787,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),Z6644,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7453,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z721,Z5306,Z721,Z721⟩,⟨(R u96 Z1646 96),Z5895,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),Z6815,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3451,Z7775,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4632,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1022,Z5558,Z1022,Z1022⟩,⟨(R u54 (R u34 Z1941 34) 54),(R Z6174 u74 74),(R u54 (R u34 Z1941 34) 54),(R u54 (R u34 Z1941 34) 54)⟩,⟨Z2677,Z7034,Z2677,Z2677⟩⟩,⟨⟨Z308,Z4921,Z308,Z308⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),Z5702,(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨Z2133,Z6416,Z2133,Z2133⟩,⟨Z3005,(R Z7208 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R u75 Z563 75),Z5141,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u85 Z1512 85),Z5812,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2302,Z6718,Z2302,Z2302⟩,⟨(R u54 Z3175 54),Z7477,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z777,Z5360,Z777,Z777⟩,⟨(R u34 Z1723 34),Z5994,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2435 112),Z6871,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3569,Z7820,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z180,Z4749,Z180,Z180⟩,⟨Z1041,Z5585,Z1041,Z1041⟩,⟨(R u55 Z1994 55),(R Z6210 u74 74),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),Z7076,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R Z349 u69 69),Z4989,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1355 u89 89),Z5733,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2183 u98 98),Z6570,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3044,(R Z7263 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R u5 Z627 5),Z5187,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1557 96),Z5834,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2335,Z6747,Z2335,Z2335⟩,⟨Z3234,Z7539,Z3234,Z3234⟩⟩,⟨⟨Z920,Z5391,Z920,Z920⟩,⟨Z1799,(R Z6034 u74 74),Z1799,Z1799⟩,⟨(R u112 Z2478 112),(R Z6908 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3722⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4819,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u55 Z1155 55),Z5628,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u48 Z2041 48),Z6318,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2927 113),Z7104,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z392,Z5063,Z392,Z392⟩,⟨(R u75 Z1405 75),Z5757,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2223,Z6605,Z2223,Z2223⟩,⟨Z3082,(R Z7292 u74 74),Z3082,Z3082⟩⟩,⟨⟨(R Z668 u69 69),Z5263,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1601 96),Z5858,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),Z6787,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3335,Z7604,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5417,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u34 Z1833 34),Z6089,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2550 113),Z6946,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4152,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,Z5524,Z997,Z997⟩,⟨(R u5 Z1880 5),Z6140,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z2662,Z7008,Z2662,Z2662⟩⟩,⟨⟨Z291,Z4900,Z291,Z291⟩,⟨(R u96 Z1232 96),Z5676,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6371,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2986,(R Z7188 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u75 Z547 75),Z5116,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1457 96),Z5793,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z6664,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3141,Z7459,Z3141,Z3141⟩⟩,⟨⟨Z739,Z5310,Z739,Z739⟩,⟨(R u96 Z1650 96),Z5950,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2406 48),Z6850,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3456,Z7781,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z159,Z4668,Z159,Z159⟩,⟨Z1027,Z5563,Z1027,Z1027⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6182 u74 74),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u54 Z2748 54),(R Z7044 u74 74),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨(R u5 Z315 5),Z4927,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u25 Z1309 25),Z5707,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u34 Z2138 34),Z6422,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7214 u74 74),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z590 u11 11),Z5146,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1522 32),Z5816,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2313,Z6725,Z2313,Z2313⟩,⟨Z3191,Z7492,Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5368,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),Z6000,(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u48 Z2461 48),Z6887,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3614⟩⟩,⟨⟨⟨Z184,Z4763,Z184,Z184⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5596,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2010,(R Z6224 u74 74),Z2010,Z2010⟩,⟨Z2840,Z7082,Z2840,Z2840⟩⟩,⟨⟨Z354,Z5014,Z354,Z354⟩,⟨(R Z1359 u74 74),Z5739,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2187 u74 74) u98 98),Z6576,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3048,(R Z7269 u74 74),Z3048,Z3048⟩⟩,⟨⟨(R u5 Z638 5),Z5192,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1561 96),Z5844,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2339,(R Z6755 u74 74),Z2339,Z2339⟩,⟨(R Z3262 u119 119),Z7545,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z924,Z5395,Z924,Z924⟩,⟨Z1812,Z6050,Z1812,Z1812⟩,⟨(R u112 Z2482 112),(R Z6914 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3759⟩⟩,⟨⟨⟨(R (R u5 Z218 5) u21 21),Z4854,(R (R u5 Z218 5) u21 21),(R (R u5 Z218 5) u21 21)⟩,⟨(R u85 Z1177 85),Z5635,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2050 48),Z6324,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2942 u89 89),Z7138,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z405,Z5068,Z405,Z405⟩,⟨(R u32 Z1418 32),Z5764,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2228 75),Z6618,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3092,Z7404,Z3092,Z3092⟩⟩,⟨⟨Z676,Z5267,Z676,Z676⟩,⟨(R u96 Z1605 96),Z5863,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),Z6793,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3361,Z7610,Z3361,Z3361⟩⟩,⟨⟨Z967,Z5473,Z967,Z967⟩,⟨Z1850,Z6096,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6953,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4444,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1008,Z5540,Z1008,Z1008⟩,⟨(R (R Z1922 u69 69) u117 117),Z6148,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2669,Z7014,Z2669,Z2669⟩⟩,⟨⟨(R Z295 u69 69),Z4911,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1241 96),Z5683,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2115,Z6380,Z2115,Z2115⟩,⟨Z2992,(R Z7195 u74 74),Z2992,Z2992⟩⟩,⟨⟨(R u75 Z554 75),Z5122,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u25 Z1472 25),Z5800,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u112 Z2279 112),Z6702,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3153 u117 117),Z7465,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z747 u11 11),Z5333,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1654 96),Z5958,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),Z6857,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3465,Z7800,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4716,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1031,Z5573,Z1031,Z1031⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z6201 u74 74),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7050 u74 74),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z333,Z4935,Z333,Z333⟩,⟨(R u25 Z1315 25),Z5720,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u34 Z2144 34),Z6428,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3028,(R Z7221 u74 74),Z3028,Z3028⟩⟩,⟨⟨(R u75 Z601 75),Z5160,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1533 32),Z5826,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,Z6733,Z2326,Z2326⟩,⟨(R Z3210 u118 118),Z7499,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5375,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6008,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2467 48),Z6894,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3619⟩⟩,⟨⟨⟨Z188,Z4777,Z188,Z188⟩,⟨(R u54 Z1114 54),Z5606,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2021,(R Z6232 u74 74),Z2021,Z2021⟩,⟨(R u55 Z2846 55),Z7089,(R u55 Z2846 55),(R u55 Z2846 55)⟩⟩,⟨⟨Z377,Z5028,Z377,Z377⟩,⟨(R u25 Z1373 25),Z5744,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2200,Z6594,Z2200,Z2200⟩,⟨Z3052,(R Z7275 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z650,Z5227,Z650,Z650⟩,⟨(R u32 Z1577 32),Z5849,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2343,(R Z6761 u74 74),Z2343,Z2343⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7551,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z928,Z5407,Z928,Z928⟩,⟨Z1817,Z6069,Z1817,Z1817⟩,⟨(R u112 Z2487 112),Z6933,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3763⟩⟩,⟨⟨⟨(R u5 Z256 5),Z4861,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨Z1191,Z5645,Z1191,Z1191⟩,⟨(R u112 Z2064 112),Z6340,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,Z7145,Z2962,Z2962⟩⟩,⟨⟨Z471,Z5072,Z471,Z471⟩,⟨(R u32 Z1426 32),Z5775,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2234 75),Z6623,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3101,Z7410,Z3101,Z3101⟩⟩,⟨⟨Z693,Z5281,Z693,Z693⟩,⟨(R u32 Z1627 32),Z5867,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),Z6800,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7617,Z3394,Z3394⟩⟩,⟨⟨Z972,Z5480,Z972,Z972⟩,⟨Z1854,(R Z6102 u74 74),Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z6962,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4536,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1017,Z5551,Z1017,Z1017⟩,⟨(R u54 (R u34 Z1930 34) 54),Z6164,(R u54 (R u34 Z1930 34) 54),(R u54 (R u34 Z1930 34) 54)⟩,⟨Z2673,Z7020,Z2673,Z2673⟩⟩,⟨⟨Z300,Z4916,Z300,Z300⟩,⟨(R u96 Z1247 96),Z5697,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2125,Z6400,Z2125,Z2125⟩,⟨Z2996,(R Z7201 u74 74),Z2996,Z2996⟩⟩,⟨⟨(R u75 Z559 75),Z5129,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u85 Z1500 85),Z5807,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2286 112),Z6713,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3158,Z7471,Z3158,Z3158⟩⟩,⟨⟨(R u75 Z762 75),Z5345,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1658 96),(R Z5964 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),Z6863,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3514,Z7807,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z174,Z4734,Z174,Z174⟩,⟨Z1037,Z5581,Z1037,Z1037⟩,⟨(R u55 Z1983 55),(R Z6205 u74 74),(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u55 Z2795 55),Z7069,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z345,Z4945,Z345,Z345⟩,⟨Z1333,Z5727,Z1333,Z1333⟩,⟨(R u34 Z2156 34),Z6444,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3037,(R Z7257 u74 74),Z3037,Z3037⟩⟩,⟨⟨(R u5 Z620 5),Z5183,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1547 96),Z5830,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2330,Z6740,Z2330,Z2330⟩,⟨(R u55 Z3225 55),Z7533,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5381,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6024,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2474 112),Z6900,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3660⟩⟩,⟨⟨⟨Z192,Z4790,Z192,Z192⟩,⟨(R u85 Z1127 85),Z5622,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2028 u119 119),Z6300,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2890 u118 118) u119 119),Z7098,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z382,Z5056,Z382,Z382⟩,⟨Z1395,Z5748,Z1395,Z1395⟩,⟨(R Z2214 u11 11),Z6601,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3077,(R Z7281 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z660,Z5236,Z660,Z660⟩,⟨(R u32 Z1581 32),Z5854,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2347,Z6780,Z2347,Z2347⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7597,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z933 u81 81),Z5413,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u34 Z1822 34),Z6074,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2512 113),Z6940,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3859⟩⟩,⟨⟨⟨Z267,Z4875,Z267,Z267⟩,⟨(R u32 Z1210 32),Z5651,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2071 112),Z6346,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7151,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5081,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1440 96),Z5780,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2247 48),Z6630,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3108,Z7417,Z3108,Z3108⟩⟩,⟨⟨Z706,Z5289,Z706,Z706⟩,⟨(R u32 Z1642 32),Z5871,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),Z6809,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3433,Z7769,Z3433,Z3433⟩⟩,⟨⟨(R Z984 u81 81),Z5499,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1866 u98 98),Z6114,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2645,Z6968,Z2645,Z2645⟩,Z3976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43393 ok43393)
