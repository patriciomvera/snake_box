import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s43916 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3309863) (lf 945838393039405078) (lf 548875)) (node (lf 98967322140804) (lf 1080981565829988419) (lf 98967322140804) (lf 98967322140804)) (node (lf 1630279) (lf 9298239969427482083368) (lf 1630279) (lf 1630279)) (node (lf 106390194915959185433296928) (lf 141297579343898) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 918820095555379332) (lf 3293529) (lf 9224263840848648126502) (lf 918820095555379332)) (node (lf 1417381) (lf 6641539518842936737816) (lf 1417381) (lf 1417381)) (node (lf 6375989319) (lf 7896134305132256542774) (lf 6375989319) (lf 6375989319)) (node (lf 8523751471) (lf 134151224066098) (lf 8523751471) (lf 8523751471))) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 6715425576528734748700) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771155) (lf 9372062995410194464846) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727732002875) (lf 137449758998646) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 981886983952621714) (lf 819741998096760862) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16980091067) (lf 9150404802561591132190) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905947) (lf 141296639819788) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 107761535320076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 3522871) (lf 115459056353306) (lf 40134926016521)) (node (lf 1384489) (lf 7895891089861657165840) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 7896026214343152943150) (lf 44535120453701) (lf 44535120453701)) (node (lf 876611) (lf 90170758414372) (lf 876611) (lf 876611))) (node (node (lf 9961448981879765196810) (lf 3228003) (lf 1044943972181000242) (lf 9961448981879765196810)) (node (lf 12819226767) (lf 6715425574329711493144) (lf 12819226767) (lf 12819226767)) (node (lf 7583965263) (lf 9372026953419035902006) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 1126007669787672644) (lf 16846315731) (lf 16846315731))) (node (node (lf 118208171532435) (lf 900799095143686160) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 7527109337371195686940) (lf 1515577) (lf 1515577)) (node (lf 52232641470487) (lf 9372063002007264231514) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144052860663513274) (lf 9002749773083725561864) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1302559) (lf 1144006672785104936) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 8855364983772758523934) (lf 12819325103) (lf 12819325103)) (node (lf 1126020867820241050) (lf 725162012908371982) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3244301) (lf 693632411296284686) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900803498022609028) (lf 3293509) (lf 945846087204618276) (lf 900803498022609028)) (node (lf 97318121824393) (lf 6715371526736136437776) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035271) (lf 8855401021365870575662) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361844068098120) (lf 1157562554194542628) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 44531361898509) (lf 3482023) (lf 891820486278299716) (lf 44531361898509)) (node (lf 11879686313) (lf 8043681219631762702360) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 8855419042361449857082) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982863540) (lf 14094180434) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 119309428007063) (lf 819738699561877528) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622837) (lf 9150566931048665137180) (lf 16711622837) (lf 16711622837)) (node (lf 8191327264458147414166) (lf 725162012505718792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549853) (lf 108860778528776) (lf 16980549853) (lf 16980549853))) (node (node (lf 122606218076303) (lf 963869282075697204) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564833) (lf 8855220874082240544808) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 1044923633766301710) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 108861181181966) (lf 3162391) (lf 3162391)))) (node (node (node (lf 42334217805837) (lf 3490125) (lf 9002956954059747770404) (lf 42334217805837)) (node (lf 8560118009301034107016) (lf 9150485859658302554128) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 8043708256622689763380) (lf 1679437) (lf 1679437)) (node (lf 1117020816129196200) (lf 1157559255793827878) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7674566190327676371080) (lf 3449251) (lf 134154512400466) (lf 7674566190327676371080)) (node (lf 7852171315) (lf 7895918118056491204636) (lf 7852171315) (lf 7852171315)) (node (lf 133605092909203) (lf 9298140907827865796680) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077753) (lf 17249026170) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 50031738707979) (lf 810733699330375708) (lf 50031738707979) (lf 50031738707979)) (node (lf 138001528610971) (lf 7379481342685233922078) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 1157552656710696968) (lf 14564384981) (lf 14564384981)) (node (lf 1056893) (lf 82472767504396) (lf 1056893) (lf 1056893))) (node (node (lf 1319057) (lf 963880277192015939) (lf 1319057) (lf 1319057)) (node (lf 680003) (lf 8855274917277769089064) (lf 680003) (lf 680003)) (node (lf 8523603999) (lf 10805755926) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 91269531746326) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597587) (lf 3522857) (lf 90170288537626) (lf 1597587)) (node (lf 10846928735012546469922) (lf 1117012562409111619) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1468220762355195970) (lf 9372080988917983051816) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2105567) (lf 10805788698) (lf 2105567) (lf 2105567))) (node (node (lf 7527046286980976582788) (lf 3473755) (lf 11141038118) (lf 7527046286980976582788)) (node (lf 11879686309) (lf 7822131139562495524888) (lf 11879686309) (lf 11879686309)) (node (lf 12322848423588720590862) (lf 7896161326730020814902) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 7181295663) (lf 141304022384690) (lf 7181295663) (lf 7181295663))) (node (node (lf 47832447049751) (lf 107212047671312) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 7822230220953321111580) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 9372062998708729348180) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827243499579) (lf 7748263089678137262088) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 6241361947) (lf 1080950779504255006) (lf 6241361947) (lf 6241361947)) (node (lf 12684992669) (lf 7822257243650597011486) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 9395511308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3449251) (lf 127552744914956) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989886728962057) (lf 3522875) (lf 137449289236506) (lf 1188989886728962057)) (node (lf 57727112241189) (lf 6862891436130552741904) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 9371765740242601426990) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892547) (lf 11007172644) (lf 1892547) (lf 1892547))) (node (node (lf 96217938927759) (lf 3178857) (lf 15570108466) (lf 96217938927759)) (node (lf 3288719377) (lf 7896017195049270280216) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 8855337977568157040698) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 13288611910) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 963857191877664914) (lf 963849490866397200) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8120639543) (lf 8855274910680699322396) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907479) (lf 9372081028500401651824) (lf 65427317907479) (lf 65427317907479)) (node (lf 2072701) (lf 91268592222216) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915343) (lf 819750794189783086) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819292319) (lf 9371900839435329765406) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 1157515273717448718) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 7748371179367729233934) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006739467) (lf 3227975) (lf 107763145932836) (lf 1006739467)) (node (lf 128104447402121) (lf 7379481334988652527632) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 9150666020136072118318) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 1157532867514368038) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 44533509398537) (lf 3277173) (lf 13154304068) (lf 44533509398537)) (node (lf 16174686377) (lf 8043744270026546003992) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 9150666026733141884986) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511255) (lf 15570575464) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7969822190145161576584) (lf 927825091357073432) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9150418326558640242840) (lf 9372062967922403770396) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 999917328870719638) (lf 747686057956655112) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8523833463) (lf 127552476479496) (lf 8523833463) (lf 8523833463))) (node (node (lf 8191075032088930599054) (lf 1144013269854871604) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548449) (lf 6715425583125804515368) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 88520216461326) (lf 16980353229) (lf 16980353229)) (node (lf 3326231) (lf 127552879132686) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9887797121271134789642) (lf 3490127) (lf 1044925281423130660) (lf 9887797121271134789642)) (node (lf 1425580) (lf 9371873810140984098832) (lf 1425580) (lf 1425580)) (node (lf 12249052440094493409292) (lf 8043744285419708792884) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980517037) (lf 107762944606258) (lf 16980517037) (lf 16980517037))) (node (node (lf 10403111059) (lf 3187075) (lf 15570223208) (lf 10403111059)) (node (lf 103366442524836) (lf 9297870667660967264284) (lf 103366442524836) (lf 103366442524836)) (node (lf 8929206032956583854226) (lf 9372062992111659581512) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641238745) (lf 1157559258746617938) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10404369013426501148682) (lf 900805692213190684) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094124077) (lf 6862999530218191224862) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 141296371941384) (lf 14564368585) (lf 14564368585)) (node (lf 2105597) (lf 7748371178268217606156) (lf 2105597) (lf 2105597))) (node (node (lf 1351717) (lf 1144024264971190339) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 7822320299542938452008) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 1044923634303172630) (lf 14967070879) (lf 14967070879)) (node (lf 3408159) (lf 1044917583901769750) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 13221568645) (lf 3162419) (lf 7305658335394219212826) (lf 13221568645)) (node (lf 100617059377319) (lf 1144046255204073539) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023060679) (lf 8043618180232095678508) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105565) (lf 1044923634571608090) (lf 2105565) (lf 2105565))) (node (node (lf 43431850270731) (lf 3408225) (lf 9224416963235979001894) (lf 43431850270731)) (node (lf 3288719399) (lf 6641584554839210524696) (lf 3288719399) (lf 3288719399)) (node (lf 999913480378695822) (lf 8855401025763917086774) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1974385) (lf 13154656324) (lf 1974385) (lf 1974385))) (node (node (lf 1252047979033116695) (lf 702640711203520528) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 101717107859607) (lf 6863008536317934354460) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854716114) (lf 9371927891819419615318) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13946306040904549089338) (lf 7748272096877392019464) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 85837127663781805736280076) (lf 810740296400142376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341815) (lf 9297996769550045495326) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139035) (lf 1157540562351046668) (lf 138003542139035) (lf 138003542139035)) (node (lf 3383707) (lf 8560235083095773691916) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92919001325701) (lf 3440961) (lf 91270471270436) (lf 92919001325701)) (node (lf 57727112224777) (lf 6715326490739862650896) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 9150485876150976970798) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 1157540563961659428) (lf 15638257831) (lf 15638257831))) (node (node (lf 95668115996815) (lf 3211631) (lf 1044950569250865202) (lf 95668115996815)) (node (lf 7583703085) (lf 7600878297068635340824) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 8043708259921224646714) (lf 14027448525) (lf 14027448525)) (node (lf 136905641320629) (lf 1044943976006484038) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1253401) (lf 1134986279256612880) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 8043681221830785957916) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 141300532297761) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227619388) (lf 882780298319118344) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 86440483642843358226989070) (lf 1080959575597277230) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 17114325151) (lf 9150566932148176764958) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 141296774037518) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 891790796242960398) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1155085) (lf 3375433) (lf 7748524313849688014884) (lf 1155085)) (node (lf 128105521160357) (lf 7379517363785671557136) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 7822239241346715402292) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608430249) (lf 11141390374) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 82209907429036952849072136) (lf 3211639) (lf 127556637229126) (lf 82209907429036952849072136)) (node (lf 1378131176279400482) (lf 6346391615862070296604) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1522266157846519874) (lf 8855365006862502707272) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1684415537923154006) (lf 17248977012) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 32437673631771) (lf 1080947480969371672) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576115739) (lf 7379454321087469649950) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901719) (lf 891801246032773128) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634616894) (lf 8560235080896750436360) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1318945) (lf 1080963973643788342) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 7600878305864728363048) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 738678859641421846) (lf 6376087639) (lf 6376087639)) (node (lf 3490073) (lf 8560235084195285319694) (lf 3490073) (lf 3490073)))) (node (node (node (lf 95118293082253) (lf 3277139) (lf 11140481062) (lf 95118293082253)) (node (lf 11068316686594672459788) (lf 5829873772398985314328) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832738501) (lf 9372080995515052818484) (lf 14832738501) (lf 14832738501)) (node (lf 16913399980) (lf 409633) (lf 16913399980) (lf 16913399980))) (node (node (lf 3557007385) (lf 3309947) (lf 16778215542) (lf 3557007385)) (node (lf 134153036538020) (lf 8043537106642709839900) (lf 134153036538020) (lf 134153036538020)) (node (lf 5704933445) (lf 8855401038958056620110) (lf 5704933445) (lf 5704933445)) (node (lf 1153058410180837560) (lf 1157562557281550418) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 120407060603027) (lf 963856087936163868) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094074909) (lf 7896017198347805163550) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 725162012774154252) (lf 14564270233) (lf 14564270233)) (node (lf 3187075) (lf 91268860657676) (lf 3187075) (lf 3187075))) (node (node (lf 1315079681179164706) (lf 1135019264605519939) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 117111747322053) (lf 8855364989270316662824) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 88520753332246) (lf 17114587343) (lf 17114587343)) (node (lf 3195173) (lf 882787998256103446) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 882795696314450053) (lf 3309875) (lf 945840589646479386) (lf 882795696314450053)) (node (lf 100067236446375) (lf 1144052856904466556) (lf 100067236446375) (lf 100067236446375)) (node (lf 1035941177416278210) (lf 9371756733043346669614) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1777825) (lf 88521021767706) (lf 1777825) (lf 1777825))) (node (node (lf 25840603750411) (lf 3514795) (lf 1044942872669356082) (lf 25840603750411)) (node (lf 11879702671) (lf 7379472332187444281368) (lf 11879702671) (lf 11879702671)) (node (lf 122059683840142) (lf 8855419040162426601526) (lf 122059683840142) (lf 122059683840142)) (node (lf 16174948529) (lf 1157552660737228868) (lf 16174948529) (lf 16174948529))) (node (node (lf 100615985504407) (lf 810727102260609040) (lf 100615985504407) (lf 100615985504407)) (node (lf 104465954168982) (lf 8855256896282189807644) (lf 104465954168982) (lf 104465954168982)) (node (lf 1761367) (lf 9372081014206750490710) (lf 1761367) (lf 1761367)) (node (lf 139105067229371) (lf 6125057697579801018376) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 990879889489084556) (lf 927833887450095656) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228309023) (lf 8043681222930297585694) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967399051474) (lf 88520082243596) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293449) (lf 82472901722126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110511187435657) (lf 3547567) (lf 9224119724561060380708) (lf 110511187435657)) (node (lf 97318121824421) (lf 7895918111459421437968) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614661) (lf 8855364992568851546158) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 1157559255659610148) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113261375897743) (lf 3342703) (lf 127551268519986) (lf 113261375897743)) (node (lf 11879702701) (lf 8043618169236979400728) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 8043735281518988918842) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 108862456643654) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5972893705) (lf 756688304778575896) (lf 5972893705) (lf 5972893705)) (node (lf 12416639129) (lf 9150539909450900865052) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 725156514947497992) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980599029) (lf 1044909887320375304) (lf 16980599029) (lf 16980599029))) (node (node (lf 86441664369572614550765582) (lf 918833285130903604) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 9372062969021915398174) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 1157533965415399438) (lf 8389369885) (lf 8389369885)) (node (lf 3195157) (lf 1098956382189010958) (lf 3195157) (lf 3195157)))) (node (node (node (lf 42333143932939) (lf 3539273) (lf 127554355527716) (lf 42333143932939)) (node (lf 8560118009301034123428) (lf 7600959357463881646096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560226109437932765320) (lf 8043618184630142189620) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835670185) (lf 1157540564095877158) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015049) (lf 3342711) (lf 8560235114981610897478) (lf 97316511015049)) (node (lf 33538661834789) (lf 7379409283991684235292) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410819158163) (lf 8855401035659521736776) (lf 120410819158163) (lf 120410819158163)) (node (lf 2039929) (lf 2105462) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 711654507528044572) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845873339) (lf 8043555122140730982430) (lf 16845873339) (lf 16845873339)) (node (lf 8120901705) (lf 9127862280) (lf 8120901705) (lf 8120901705)) (node (lf 1153061709118423230) (lf 639588116256112652) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 270353) (lf 918836583665786938) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 9371765736944066543656) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 88520752775190) (lf 6376054863) (lf 6376054863)) (node (lf 3277083) (lf 90170020102166) (lf 3277083) (lf 3277083)))) (node (node (node (lf 112710479093893) (lf 3424597) (lf 882796794349125670) (lf 112710479093893)) (node (lf 11879686285) (lf 7895909108658213191704) (lf 11879686285) (lf 11879686285)) (node (lf 990906280989720716) (lf 7896107283534492270646) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523751531) (lf 115459526115378) (lf 8523751531) (lf 8523751531))) (node (node (lf 151736094523416) (lf 3416479) (lf 151736094523416) (lf 151736094523416)) (node (lf 34638307680295) (lf 9297933718055750565916) (lf 34638307680295) (lf 34638307680295)) (node (lf 7852499029) (lf 9298140911126400680014) (lf 7852499029) (lf 7852499029)) (node (lf 69827377979499) (lf 141302814392424) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 837756402579759250) (lf 1116978477548462108) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8389107741) (lf 7379517371482252951582) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978131) (lf 1157515273583230988) (lf 67626206978131) (lf 67626206978131)) (node (lf 3252619) (lf 945832893065084940) (lf 3252619) (lf 3252619))) (node (node (lf 99517145063557) (lf 1144027563506122819) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284611965122) (lf 8855401018067335692328) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 778329) (lf 1157515274522755098) (lf 778329) (lf 778329)) (node (lf 3162407) (lf 127553416003606) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 141841429446666) (lf 3326247) (lf 9003056025554968707094) (lf 141841429446666)) (node (lf 98967590576260) (lf 1117010363385823299) (lf 98967590576260) (lf 98967590576260)) (node (lf 47834058006599) (lf 9372026945722454507560) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827037) (lf 882794047985975322) (lf 1827037) (lf 1827037))) (node (node (lf 918828891648401540) (lf 3359067) (lf 115459861659686) (lf 918828891648401540)) (node (lf 12684992653) (lf 6862900447727854010392) (lf 12684992653) (lf 12684992653)) (node (lf 52232104501263) (lf 8855364996966898057270) (lf 52232104501263) (lf 52232104501263)) (node (lf 7583948847) (lf 141303619682354) (lf 7583948847) (lf 7583948847))) (node (node (lf 30238650343447) (lf 3359103) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633258007) (lf 6862999529118679597084) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510330785989) (lf 9372081009808703979598) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727731871803) (lf 141304022384758) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1286173) (lf 918821190502998046) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 9371765731446508404766) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 882794047046451212) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326211) (lf 108861046964236) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926082057) (lf 3359035) (lf 127553684439066) (lf 40134926082057)) (node (lf 26940786663461) (lf 8043465042451602014224) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964805) (lf 8855256906177794457646) (lf 48933166964805) (lf 48933166964805)) (node (lf 876579) (lf 882795697723179044) (lf 876579) (lf 876579))) (node (node (lf 9961593097067841052682) (lf 3260771) (lf 1098987168514752562) (lf 9961593097067841052682)) (node (lf 855780697969049742) (lf 7379508360984463310872) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465169) (lf 9372062982216054931510) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 1157562556342026308) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 918813493921603600) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 7600896313666168111132) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 9372081016405773746266) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052860663316666) (lf 738665113598590984) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 17044242358287) (lf 918828887084392492) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 9150512888952648220702) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967331868826) (lf 1157507577135939598) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293453) (lf 84671925010446) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900812294115631236) (lf 3342661) (lf 1044925280483164196) (lf 900812294115631236)) (node (lf 128104984289447) (lf 9371702673355143708688) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614601) (lf 9150548926545760272430) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361844068098088) (lf 91270270042150) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 26939175854089) (lf 3506545) (lf 115461874925636) (lf 26939175854089)) (node (lf 11879686289) (lf 7896134288639582126104) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 9150566947541339553850) (lf 16174948497) (lf 16174948497)) (node (lf 1117027414004367540) (lf 14093918290) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 828750302635278472) (lf 837753098071392280) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416524441) (lf 9298140883638609985564) (lf 12416524441) (lf 12416524441)) (node (lf 999917878962176150) (lf 1157507576733286408) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16980549821) (lf 9002902895471056437256) (lf 16980549821) (lf 16980549821))) (node (node (lf 105014031999119) (lf 981883680853614644) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105535) (lf 9150368779262130241576) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 1157552657113350158) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 7748524301755060109326) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9887652997286160605194) (lf 3359055) (lf 945846089620799524) (lf 9887652997286160605194)) (node (lf 12550791341) (lf 9298059812248247402512) (lf 12550791341) (lf 12550791341)) (node (lf 1495245659191222340) (lf 9150512901047276126260) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 1117024664621220008) (lf 91270270599206) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7674638256168252850316) (lf 3473785) (lf 14093828178) (lf 7674638256168252850316)) (node (lf 7852171301) (lf 8043492070646436053020) (lf 7852171301) (lf 7852171301)) (node (lf 8929206034056162730178) (lf 9371927884122838220872) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955258445950812216) (lf 1044950573076250706) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10404224882845128286218) (lf 819740898585133084) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16845856923) (lf 7600842271570151194654) (lf 16845856923) (lf 16845856923)) (node (lf 14564384969) (lf 1098966828892192776) (lf 14564384969) (lf 14564384969)) (node (lf 1056889) (lf 6051225687487578062860) (lf 1056889) (lf 1056889))) (node (node (lf 303139) (lf 1080973869248479299) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 9150422822457658785832) (lf 1614019) (lf 1614019)) (node (lf 14967070935) (lf 17248206870) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 882787994900512790) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 13020315780) (lf 3391789) (lf 9002749782979330211866) (lf 13020315780)) (node (lf 1324083581899038754) (lf 1144034160575987779) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1468220762757849154) (lf 9371729710346070769708) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1826977) (lf 17248239642) (lf 1826977) (lf 1826977))) (node (node (lf 1171471) (lf 3539291) (lf 137450094542886) (lf 1171471)) (node (lf 12684992677) (lf 7895918115857467949080) (lf 12684992677) (lf 12684992677)) (node (lf 114912858267791) (lf 8855392018564662329398) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523472943) (lf 891820489163980868) (lf 8523472943) (lf 8523472943))) (node (node (lf 1252030385236410391) (lf 684626310546522128) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 93694038668630720082395158) (lf 8043591149838238384156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 9372081013107238862932) (lf 134705007206597) (lf 134705007206597)) (node (lf 67627146502203) (lf 6051171642093026263048) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 33537051025421) (lf 1116979577060089886) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091053) (lf 8043618172535514284062) (lf 16980091053) (lf 16980091053)) (node (lf 12765696389844770185242) (lf 10805673996) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3482023) (lf 134149814779916) (lf 3482023) (lf 3482023)))) (node (node (node (lf 84122371432581) (lf 3350935) (lf 747687701452734500) (lf 84122371432581)) (node (lf 57727112241161) (lf 7379400270195359711248) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 8043618181331607306286) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 11006910500) (lf 1990851) (lf 1990851))) (node (node (lf 113810124972175) (lf 3211625) (lf 16375513138) (lf 113810124972175)) (node (lf 7583703087) (lf 8043591147639215128600) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 9298059835337991585850) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768852) (lf 17248600134) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 963870386017198226) (lf 981863889644314640) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3825639449) (lf 9150422815860589019164) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 9372081032898448162936) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732084797) (lf 7748380183268449107976) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 52231030431771) (lf 900815587818102830) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325175) (lf 8043744273325080887326) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 747686058359308302) (lf 8389369947) (lf 8389369947)) (node (lf 3375377) (lf 9002749776382260445198) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1812045835) (lf 3260743) (lf 7748515306650433257508) (lf 1812045835)) (node (lf 97318121808009) (lf 7379508356586416799760) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 9372026949020989390894) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 891803996489564198) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 82208726765350394861289480) (lf 3309941) (lf 137452107808836) (lf 82208726765350394861289480)) (node (lf 16174686353) (lf 9372026936926361485336) (lf 16174686353) (lf 16174686353)) (node (lf 12470404365078758056002) (lf 9372026955618059157562) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 69827109511223) (lf 15570313320) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 972878685320454280) (lf 954846689523949592) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1531963) (lf 9372080982320913285148) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 88519813251080) (lf 1777753) (lf 1777753)) (node (lf 8523833439) (lf 134149546344456) (lf 8523833439) (lf 8523833439))) (node (node (lf 8191210140627843104918) (lf 963870381587218467) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105533) (lf 7379508369780556333096) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 141296774594574) (lf 14832738461) (lf 14832738461)) (node (lf 3408153) (lf 134149948997646) (lf 3408153) (lf 3408153)))) (node (node (node (lf 86321394720901) (lf 3162451) (lf 9224416962136467374116) (lf 86321394720901)) (node (lf 1523884) (lf 9372026932528314974224) (lf 1523884) (lf 1523884)) (node (lf 14027432133) (lf 9150666023434607001652) (lf 14027432133) (lf 14027432133)) (node (lf 16174915757) (lf 141300398063666) (lf 16174915757) (lf 16174915757))) (node (node (lf 14161207443) (lf 3219847) (lf 137454523727976) (lf 14161207443)) (node (lf 1098981675520925860) (lf 9371657643955939688476) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8929206034056095482002) (lf 9372081006510169096264) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641238713) (lf 115459526410322) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 87421711769747) (lf 900805692213452828) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124061) (lf 7379508364282998194206) (lf 4094124061) (lf 4094124061)) (node (lf 16711885013) (lf 1125988426656464904) (lf 16711885013) (lf 16711885013)) (node (lf 2105593) (lf 9002749775282748817420) (lf 2105593) (lf 2105593))) (node (node (lf 29140078370853) (lf 927853678659469347) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459208065542299714) (lf 7896107275837910876200) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14967038159) (lf 1157552657650221078) (lf 14967038159) (lf 14967038159)) (node (lf 3490079) (lf 82471291338774) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 11074117765) (lf 3195187) (lf 91269800181786) (lf 11074117765)) (node (lf 127005338443943) (lf 1144046259834699888) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 9372026947921477763116) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810593) (lf 1157552657918656538) (lf 1810593) (lf 1810593))) (node (node (lf 25840603766799) (lf 3440993) (lf 891820483057057842) (lf 25840603766799)) (node (lf 4228243495) (lf 6715371531134182948888) (lf 4228243495) (lf 4228243495)) (node (lf 114363102445710) (lf 9150548930943806783542) (lf 114363102445710) (lf 114363102445710)) (node (lf 13577380161131920359472) (lf 13154394180) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 87421443301523) (lf 756683904920084496) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015642742935) (lf 7379517370382741323804) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098997070630109380) (lf 9150666042126304673878) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204713140467) (lf 82472499068936) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 121506572230797) (lf 819747495654899752) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341791) (lf 9371783745845017919518) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356819) (lf 1044923633632083980) (lf 138003676356819) (lf 138003676356819)) (node (lf 3178761) (lf 945832895481266188) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187370117) (lf 3473729) (lf 7748380198661611896868) (lf 110511187370117)) (node (lf 57727649128457) (lf 6862900443329807499280) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135164195684672269221896) (lf 9371846805035894243374) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 1044925284308811812) (lf 15503777959) (lf 15503777959))) (node (node (lf 113260302041231) (lf 3244399) (lf 1098993765584617522) (lf 113260302041231)) (node (lf 3288670225) (lf 9150404799263056248856) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 9150512904345811009594) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576213) (lf 1157552660871446598) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677910025) (lf 1143993478645571600) (lf 1677910025) (lf 1677910025)) (node (lf 8120639513) (lf 8043699236229295472668) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748119) (lf 1319041) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672658288700) (lf 891787497708077064) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664234464075638292494) (lf 1116988373153112110) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516145) (lf 9298140884738121613342) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 882794047180668942) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 9529868302) (lf 3490065) (lf 3490065)))) (node (node (node (lf 24740152582155) (lf 3408201) (lf 9002902910864219226148) (lf 24740152582155)) (node (lf 128104447385737) (lf 9150404794865009737744) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 7896026217641687826484) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 11141128230) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849055752) (lf 3252619) (lf 134153707094086) (lf 82209907429036952849055752)) (node (lf 1378133375302656034) (lf 6641539521041959993372) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 120410953392339) (lf 9150512912042392404040) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537923153974) (lf 966689) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 50029859676187) (lf 1116976278525206552) (lf 50029859676187) (lf 50029859676187)) (node (lf 67623924949019) (lf 7895963155152276619294) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385289) (lf 1157533965012746248) (lf 5973385289) (lf 5973385289)) (node (lf 140204578693311) (lf 9003056017858387312648) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 270367) (lf 1116992771199623222) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 7896026211044618059816) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 1157515274254319638) (lf 6376087631) (lf 6376087631)) (node (lf 3522841) (lf 9002956941965119864846) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112710479126669) (lf 3293523) (lf 945847186716246054) (lf 112710479126669)) (node (lf 1351112876781576204) (lf 6715317487938654404632) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 121509793800333) (lf 7896044233139708969014) (lf 121509793800333) (lf 121509793800333)) (node (lf 16107798700) (lf 1318962) (lf 16107798700) (lf 16107798700))) (node (node (lf 5704491033) (lf 3342715) (lf 9003056058540317540434) (lf 5704491033)) (node (lf 1098981675520925860) (lf 9371702679952213475356) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7852433491) (lf 9150548944137946316878) (lf 7852433491) (lf 7852433491)) (node (lf 1153058409375531192) (lf 1099005863232700520) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 102815008776339) (lf 981870486714081308) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389107765) (lf 8043591150937750011934) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 1157507577001721868) (lf 16711884953) (lf 16711884953)) (node (lf 3195139) (lf 882782497342373900) (lf 3195139) (lf 3195139))) (node (node (lf 1315079681447600162) (lf 1144026463994478659) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 112713432342661) (lf 9150512894450206359592) (lf 112713432342661) (lf 112713432342661)) (node (lf 14966972575) (lf 141297311465494) (lf 14966972575) (lf 14966972575)) (node (lf 3260709) (lf 108861718052886) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1122313) (lf 3326259) (lf 107762474844186) (lf 1122313)) (node (lf 126455515512999) (lf 6198790635077291409424) (lf 126455515512999) (lf 126455515512999)) (node (lf 1035945575462789314) (lf 7379517380278345973806) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2105553) (lf 141297579900954) (lf 2105553) (lf 2105553))) (node (node (lf 43432789794827) (lf 3539297) (lf 107760058925106) (lf 43432789794827)) (node (lf 97318524477583) (lf 8043555118842196099096) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 9298140897932261146678) (lf 1712209) (lf 1712209)) (node (lf 1153054011328954544) (lf 1098986072023400516) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 118208171548823) (lf 819734301515366416) (lf 118208171548823) (lf 118208171548823)) (node (lf 101167352037526) (lf 9150404801462079504412) (lf 101167352037526) (lf 101167352037526)) (node (lf 48934106587207) (lf 9150666044325327929434) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067032763) (lf 738665109035188232) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 990895282853224602) (lf 1080956277062393896) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228243487) (lf 8043699237328807100446) (lf 4228243487) (lf 4228243487)) (node (lf 999920078253867162) (lf 141296640376844) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326217) (lf 7748308128972945932302) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110512261177481) (lf 3178821) (lf 882795691481907236) (lf 110512261177481)) (node (lf 101716168335525) (lf 8043492064049366286352) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125765) (lf 9150512897748741242926) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 90170758971428) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3408241) (lf 137447141720114) (lf 1187857)) (node (lf 11879702697) (lf 7527172385566955733016) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 8043744288718243676218) (lf 16174948557) (lf 16174948557)) (node (lf 136905641074869) (lf 141300532691014) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84628054252200188107210760) (lf 774702703288090648) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622839) (lf 8043744272225569259548) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 1157502079175065608) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245789) (lf 1098953083654127624) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 87421577519247) (lf 927840484519862324) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564861) (lf 9372080983420424912926) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 10805690382) (lf 14832853205) (lf 14832853205)) (node (lf 3277077) (lf 78073244827662) (lf 3277077) (lf 3277077)))) (node (node (node (lf 24740957921293) (lf 3375437) (lf 134151425392676) (lf 24740957921293)) (node (lf 8560081976655523119240) (lf 7822320286348798918672) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262138234951729288) (lf 7822320306140008218676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117024664621465800) (lf 1044926383820439590) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 114908697059465) (lf 3375481) (lf 9002956972751445442630) (lf 114908697059465)) (node (lf 4094074931) (lf 7526983236581629083676) (lf 4094074931) (lf 4094074931)) (node (lf 133604958691475) (lf 9150548940839411433544) (lf 133604958691475) (lf 133604958691475)) (node (lf 66528440393833) (lf 16778215457) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 32437673615371) (lf 756690503801831452) (lf 32437673615371) (lf 32437673615371)) (node (lf 138001394393243) (lf 9371720695450234617886) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973286937) (lf 945844441561317384) (lf 5973286937) (lf 5973286937)) (node (lf 140754602934462) (lf 78074720927756) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1319071) (lf 981891933633462330) (lf 1319071) (lf 1319071)) (node (lf 1597507) (lf 7379535391378320605224) (lf 1597507) (lf 1597507)) (node (lf 8523604055) (lf 141297310908438) (lf 8523604055) (lf 8523604055)) (node (lf 3293467) (lf 9002749780780306956310) (lf 3293467) (lf 3293467)))) (node (node (node (lf 112711552835717) (lf 3359063) (lf 108862791794726) (lf 112711552835717)) (node (lf 1450157) (lf 8043483061248158040088) (lf 1450157) (lf 1450157)) (node (lf 1695823) (lf 8855337975369133785142) (lf 1695823) (lf 1695823)) (node (lf 7584178255) (lf 141301337702450) (lf 7584178255) (lf 7584178255))) (node (node (lf 151738242007064) (lf 3441021) (lf 151738242007064) (lf 151738242007064)) (node (lf 34638307680279) (lf 6862972507520915324956) (lf 34638307680279) (lf 34638307680279)) (node (lf 7852433477) (lf 9371927887421373104206) (lf 7852433477) (lf 7852433477)) (node (lf 69827377979483) (lf 1157562558757945448) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981871590655615122) (lf 1144000075715338268) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685107381) (lf 7600878300367170224158) (lf 12685107381) (lf 12685107381)) (node (lf 51133398278171) (lf 747686058225090572) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260675) (lf 1044912086343630860) (lf 3260675) (lf 3260675))) (node (node (lf 99517413499013) (lf 1117009263874179139) (lf 99517413499013) (lf 99517413499013)) (node (lf 918844288368394372) (lf 9150548923247225389096) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 761945) (lf 747686059164614682) (lf 761945) (lf 761945)) (node (lf 3211559) (lf 134150485868566) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1204357) (lf 3424553) (lf 1098960780370280470) (lf 1204357)) (node (lf 1368103) (lf 1144031961552699459) (lf 1368103) (lf 1368103)) (node (lf 12027664488512367419458) (lf 9298275998224501112872) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1827033) (lf 1157532866709061658) (lf 1827033) (lf 1827033))) (node (node (lf 918828892453732493) (lf 3391835) (lf 127554489745446) (lf 918828892453732493)) (node (lf 1548461) (lf 7379409281792660979736) (lf 1548461) (lf 1548461)) (node (lf 5302181903) (lf 9150512902146787754038) (lf 5302181903) (lf 5302181903)) (node (lf 8523702351) (lf 10805493810) (lf 8523702351) (lf 8523702351))) (node (node (lf 47830836387863) (lf 3383707) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307581975) (lf 7379508363183486566428) (lf 34638307581975) (lf 34638307581975)) (node (lf 134705007206611) (lf 9371909876321398472788) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827243630683) (lf 630578717978099720) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1946378253) (lf 963857187447791646) (lf 1946378253) (lf 1946378253)) (node (lf 12685058205) (lf 7379535385880762466334) (lf 12685058205) (lf 12685058205)) (node (lf 12765696389844770185298) (lf 1157532865769537548) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3350935) (lf 9002902897670079692812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188972293469110281) (lf 3391803) (lf 134150754304026) (lf 1188972293469110281)) (node (lf 31338833174565) (lf 5829873768000938803216) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 9150404811357684154414) (lf 57729259987013) (lf 57729259987013)) (node (lf 194620672196642) (lf 1157532867380150308) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 9961593105863934074890) (lf 3309923) (lf 108859570569266) (lf 9961593105863934074890)) (node (lf 3288719405) (lf 7600869289869380583448) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 9372080996614564446262) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 13288128545) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782210711) (lf 954842291477176336) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655849) (lf 7822257242551085383708) (lf 3825655849) (lf 3825655849)) (node (lf 47834326425623) (lf 9298276037806919712880) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135045111048782010) (lf 9224110701968642834440) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 34636696870935) (lf 963864884029186092) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325179) (lf 9371873817837565493278) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 725164211931660302) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 738668407570071566) (lf 3211535) (lf 3211535)))) (node (node (node (lf 900812294652502148) (lf 3162439) (lf 1098968476816916516) (lf 900812294652502148)) (node (lf 101716168335497) (lf 9371720687753653223440) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906183) (lf 9371909855430677545006) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621357445551554600) (lf 141298384650278) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 44533509398543) (lf 3539313) (lf 127556503011396) (lf 44533509398543)) (node (lf 16174686381) (lf 8043708241229526974488) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 9298140900131284402234) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135041812513849524) (lf 17248698450) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 972865490711134344) (lf 900803493190197272) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16711622825) (lf 9371927859933582409756) (lf 16711622825) (lf 16711622825)) (node (lf 972895731106496662) (lf 725164211529007112) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445872513900345000124) (lf 891787500929466376) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606218043535) (lf 1080962874132160564) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548473) (lf 9297942731852075089960) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 1098966829294845966) (lf 16980353237) (lf 16980353237)) (node (lf 3277079) (lf 891790799464349710) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9887797112474236461066) (lf 3408207) (lf 9224317882944665042980) (lf 9887797112474236461066)) (node (lf 12483674284) (lf 8855364976076177129488) (lf 12483674284) (lf 12483674284)) (node (lf 12249052440094493409292) (lf 9298113875234985246772) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1007723) (lf 141298385207334) (lf 1007723) (lf 1007723))) (node (node (lf 7674638256168252850312) (lf 3506553) (lf 137453047332946) (lf 7674638256168252850312)) (node (lf 134702591025317) (lf 8855148809891132719132) (lf 134702591025317) (lf 134702591025317)) (node (lf 8043744303020015894674) (lf 9298239987019668127816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 113643749955258445145505848) (lf 1157552661676752978) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10404368998033204142090) (lf 837755297094647836) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1126004373065261210) (lf 7895990176750040891422) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 1157559253780561928) (lf 16711885015) (lf 16711885015)) (node (lf 1056881) (lf 84671790792716) (lf 1056881) (lf 1056881))) (node (node (lf 319523) (lf 1117002666804314147) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9371783751342576058408) (lf 1630403) (lf 1630403)) (node (lf 14967070927) (lf 945844442500841494) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 891795194289471510) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 9463472261) (lf 3440941) (lf 738675009203240986) (lf 9463472261)) (node (lf 1324087979945549858) (lf 1117024657037197379) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 118211393167559) (lf 7822230229749414133804) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 945844442769276954) (lf 1810649) (lf 1810649))) (node (node (lf 17043571204107) (lf 3318163) (lf 945847189132427302) (lf 17043571204107)) (node (lf 11611185293) (lf 8043492068447412797464) (lf 11611185293) (lf 11611185293)) (node (lf 122609439662223) (lf 9371900852629469298742) (lf 122609439662223) (lf 122609439662223)) (node (lf 1648386740367212590) (lf 1157533969039278148) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 1252047977422454807) (lf 684626312694005776) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 93696104730989123407855654) (lf 9150395794262824747036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 9150566962934502342742) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13946306041455445885018) (lf 639585917232857096) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 51129237069837) (lf 1144001175226966046) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091037) (lf 8855274911780210950174) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139091) (lf 9396297740) (lf 138003542139091) (lf 138003542139091)) (node (lf 3514795) (lf 9396207628) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92918464454789) (lf 3375425) (lf 7231871364596804927524) (lf 92918464454789)) (node (lf 26940786647049) (lf 8043483056850111528976) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166948361) (lf 7600959373956556062766) (lf 48933166948361) (lf 48933166948361)) (node (lf 16242229442) (lf 17248321572) (lf 16242229442) (lf 16242229442))) (node (node (lf 113811198713999) (lf 3309929) (lf 966706) (lf 113811198713999)) (node (lf 3288703017) (lf 9150395792063801491480) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 9371846811632964010042) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 945864784204152902) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 963870386419859607) (lf 1080943082922860560) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120639541) (lf 9297996768450533867548) (lf 8120639541) (lf 8120639541)) (node (lf 103366625961301253300994070) (lf 88519813898248) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329235005) (lf 9002758780282980319240) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 34636696838159) (lf 954858784151855150) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819226783) (lf 9371909846634584522782) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 1157516373229092878) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 9224110705267177717774) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1812062219) (lf 3293511) (lf 9002893903664964468772) (lf 1812062219)) (node (lf 128104984289445) (lf 7822230214356251344912) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 9372062977818008420398) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 1157533967026012198) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 82209907356971112272592904) (lf 3342709) (lf 1098986069137719364) (lf 82209907356971112272592904)) (node (lf 32439284441139) (lf 9372080980121890029592) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522263958689046594) (lf 9372062984415078187066) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 66528440148023) (lf 17248878696) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269787) (lf 963853888912908312) (lf 1269787) (lf 1269787)) (node (lf 33539064487963) (lf 6715371534432717832222) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401685) (lf 882794046778015752) (lf 5973401685) (lf 5973401685)) (node (lf 8523833407) (lf 9127772168) (lf 8523833407) (lf 8523833407))) (node (node (lf 8191210140627843104910) (lf 963870381587324982) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515697) (lf 9150395800859894513704) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 1157562552718147598) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 9530425358) (lf 3424537) (lf 3424537)))) (node (node (node (lf 95117487743109) (lf 3195219) (lf 9224471005331995918372) (lf 95117487743109)) (node (lf 1523886) (lf 9372062961325334003728) (lf 1523886) (lf 1523886)) (node (lf 114912724033677) (lf 9372026952319524274228) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980222125) (lf 108862456250418) (lf 16980222125) (lf 16980222125))) (node (node (lf 14161240211) (lf 3244411) (lf 16375529588) (lf 14161240211)) (node (lf 134153036562613) (lf 6862945485923151052828) (lf 134153036562613) (lf 134153036562613)) (node (lf 1744981) (lf 9372081008709192351820) (lf 1744981) (lf 1744981)) (node (lf 1153058410180968664) (lf 141301337997394) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 120407194837147) (lf 918820090991370268) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107771) (lf 7600869293167915466782) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 725157614727577612) (lf 14564368537) (lf 14564368537)) (node (lf 2105585) (lf 738667312621846540) (lf 2105585) (lf 2105585))) (node (node (lf 10773132750418941878306) (lf 981896874993221699) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1459212463588810818) (lf 9371846801737359360040) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 17114587351) (lf 1098966829831716886) (lf 17114587351) (lf 17114587351)) (node (lf 3522847) (lf 107762206408726) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 13221601413) (lf 3227955) (lf 891797393312727066) (lf 13221601413)) (node (lf 127005875314855) (lf 1144050653250650147) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489772093634) (lf 9372080991117006307372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1777873) (lf 1098966830100152346) (lf 1777873) (lf 1777873))) (node (node (lf 43432789811215) (lf 3473761) (lf 13153894450) (lf 43432789811215)) (node (lf 3154436111) (lf 7379454317788934766616) (lf 3154436111) (lf 3154436111)) (node (lf 122059751022734) (lf 9298122883533751631926) (lf 122059751022734) (lf 122059751022734)) (node (lf 16175145169) (lf 945863684692525124) (lf 16175145169) (lf 16175145169))) (node (node (lf 100615582834835) (lf 756683906732064784) (lf 100615582834835) (lf 100615582834835)) (node (lf 855785096552431766) (lf 7896026204447548293148) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1098999269653364932) (lf 9372026971011221946454) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204713140411) (lf 7305604282303086018568) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 121508719730843) (lf 900812289283219496) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341883) (lf 7600959365160463040542) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066907) (lf 1157552656979132428) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 6051207674188580175886) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261111941) (lf 3506497) (lf 9002758795676143108132) (lf 110512261111941)) (node (lf 89464347826477860678582280) (lf 7379409277394614468624) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485877768) (lf 7896134300734210031662) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 127558852591782) (lf 1157552658589745188) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 113261375783055) (lf 3285391) (lf 115456640434226) (lf 113261375783055)) (node (lf 7583703081) (lf 9371765728147973521432) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 9298086856935755857978) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576181) (lf 1098987171535028294) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825410071) (lf 702645109250031640) (lf 3825410071) (lf 3825410071)) (node (lf 12416639157) (lf 8043708243428550230044) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 134151224172660) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020102025499227422780) (lf 9127215112) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 86441664369572614550798358) (lf 819754092724666420) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499761) (lf 9371927861033094037534) (lf 499761) (lf 499761)) (node (lf 8389369933) (lf 1157532865903755278) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 945833992576712718) (lf 3522833) (lf 3522833)))) (node (node (node (lf 42332338626571) (lf 3424585) (lf 891802894092255268) (lf 42332338626571)) (node (lf 128105521160329) (lf 9371765723749927010320) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 9371765743541136310324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803241) (lf 17248337958) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 79724190736521) (lf 3277175) (lf 13288521798) (lf 79724190736521)) (node (lf 1378133375436873762) (lf 6715326497336932417564) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 133605092925651) (lf 9298086864632337252424) (lf 133605092925651) (lf 133605092925651)) (node (lf 1684412239320891446) (lf 1319030) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 32437539397643) (lf 1134990677303123992) (lf 32437539397643) (lf 32437539397643)) (node (lf 11585104751533025091610) (lf 8043537107742221467678) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901717) (lf 9127075848) (lf 8120901717) (lf 8120901717)) (node (lf 140754603163870) (lf 1044909888260341768) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 270365) (lf 1144014369366499382) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 8855256902879259574312) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 747686058896179222) (lf 8523604059) (lf 8523604059)) (node (lf 3162395) (lf 945833994992893966) (lf 3162395) (lf 3162395)))) (node (node (node (lf 112711552868493) (lf 3342675) (lf 1044926379994791974) (lf 112711552868493)) (node (lf 1351112876580175884) (lf 6862891440528599253016) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 13758931085) (lf 8043618185729653817398) (lf 13758931085) (lf 13758931085)) (node (lf 138554572898476) (lf 1056818) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 5704687641) (lf 3375485) (lf 1099005860347019368) (lf 5704687641)) (node (lf 1499191) (lf 6862963500321660567580) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 9298122896727891165262) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445854496202495295672) (lf 1157559260223012968) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120409073901723) (lf 981891931620196380) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094009373) (lf 9371756724247253647390) (lf 4094009373) (lf 4094009373)) (node (lf 9150562459341049888920) (lf 725164211797442572) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3219847) (lf 891789696731332620) (lf 3219847) (lf 3219847))) (node (node (lf 99517413531813) (lf 1117005965339246659) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111478853765) (lf 9298086847040151207976) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587295) (lf 1157562553255018518) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 891795197510860822) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 22541666230281) (lf 3359031) (lf 882790197279359002) (lf 22541666230281)) (node (lf 126456052383911) (lf 6420151563962208682000) (lf 126456052383911) (lf 126456052383911)) (node (lf 1035945575865442498) (lf 7600878309163263246382) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1712289) (lf 1157562553523453978) (lf 1712289) (lf 1712289))) (node (node (lf 43433863536651) (lf 3162467) (lf 13288128562) (lf 43433863536651)) (node (lf 12819226791) (lf 7379481339386699038744) (lf 12819226791) (lf 12819226791)) (node (lf 5436465229) (lf 9150666024534118629430) (lf 5436465229) (lf 5436465229)) (node (lf 16846332147) (lf 1157559257807093828) (lf 16846332147) (lf 16846332147))) (node (node (lf 118209782161559) (lf 837748700024881168) (lf 118209782161559) (lf 118209782161559)) (node (lf 855785096552431766) (lf 9371765730346996776988) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 48934106587159) (lf 9298239996915272777818) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204578660539) (lf 90169080578056) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8117414157133615939724) (lf 1116985074618007587) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341855) (lf 7896134291938117009438) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675162) (lf 1125988426924900364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522827) (lf 8559964868217642598414) (lf 3522827) (lf 3522827)))) (node (node (node (lf 110512261243017) (lf 3195205) (lf 891802890870865956) (lf 110512261243017)) (node (lf 92919941079177) (lf 9371657637358869921808) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 9298086850338686091310) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 141298250989604) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9346855575561) (lf 3441009) (lf 108864805060676) (lf 9346855575561)) (node (lf 11879702673) (lf 7822320290746845429784) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 9298122885732774887482) (lf 14027432081) (lf 14027432081)) (node (lf 139104664330421) (lf 1157562556476244038) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101715094462601) (lf 783709902542848024) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622761) (lf 9371909845535072895004) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 725157614459142152) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980599005) (lf 74774709944328) (lf 16980599005) (lf 16980599005))) (node (node (lf 122606218076311) (lf 954862082686738484) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564857) (lf 7379481348182792060968) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 17248141326) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 107761669537806) (lf 3293461) (lf 3293461)))) (node (node (node (lf 42333143965709) (lf 3391821) (lf 11006820388) (lf 42333143965709)) (node (lf 8560118005452542083208) (lf 7896107262643771342864) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443769480) (lf 9150485879449511854132) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621465768) (lf 1157552658723962918) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 114908697043081) (lf 3408249) (lf 1098987168649347142) (lf 114908697043081)) (node (lf 3557187621) (lf 7600770212876601507868) (lf 3557187621) (lf 3557187621)) (node (lf 133605361377491) (lf 9371909869724328706120) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393817) (lf 16778535034) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 50029859659787) (lf 774704902311346204) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325083) (lf 6641611579735509680158) (lf 12819325083) (lf 12819325083)) (node (lf 8120901657) (lf 1157540562082611208) (lf 8120901657) (lf 8120901657)) (node (lf 2105473) (lf 7748272099076415275020) (lf 2105473) (lf 2105473))) (node (node (lf 1319069) (lf 1116994970222878778) (lf 1319069) (lf 1319069)) (node (lf 565315) (lf 7600896320263237877800) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 882794047717539862) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 738672810179985430) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112711552966797) (lf 3424599) (lf 9002902911963730853926) (lf 112711552966797)) (node (lf 12684992677) (lf 6198817661073102192664) (lf 12684992677) (lf 12684992677)) (node (lf 5436465223) (lf 9150485880549023481910) (lf 5436465223) (lf 5436465223)) (node (lf 7584178223) (lf 127554154201138) (lf 7584178223) (lf 7584178223))) (node (node (lf 151738242203672) (lf 3473789) (lf 151738242203672) (lf 151738242203672)) (node (lf 65425170161715) (lf 7379481341585722294300) (lf 65425170161715) (lf 65425170161715)) (node (lf 102762974726248130400632900) (lf 9150666037728258162766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69827377979451) (lf 141303619698804) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981886983952629915) (lf 783713201077731358) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107373) (lf 7896026205547059920926) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978075) (lf 1157516373094875148) (lf 67626206978075) (lf 67626206978075)) (node (lf 3285391) (lf 1098955282677383180) (lf 3285391) (lf 3285391))) (node (node (lf 98967590600869) (lf 1144030862041055299) (lf 98967590600869) (lf 98967590600869)) (node (lf 954873085387358340) (lf 9150566937645734903848) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 761937) (lf 1157516374034399258) (lf 761937) (lf 761937)) (node (lf 3227943) (lf 10067296278) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 1597573) (lf 3457321) (lf 7305649328194964455450) (lf 1597573)) (node (lf 30239724216359) (lf 1144031966183538774) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468216364308684866) (lf 9372062974519473537064) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1827025) (lf 891801247240732698) (lf 1827025) (lf 1827025))) (node (node (lf 918828892453707908) (lf 3440987) (lf 134151559610406) (lf 918828892453707908)) (node (lf 1417357) (lf 7600770210677578252312) (lf 1417357) (lf 1417357)) (node (lf 6375989263) (lf 9371873831031705026614) (lf 6375989263) (lf 6375989263)) (node (lf 8523702319) (lf 17247944754) (lf 8523702319) (lf 8523702319))) (node (node (lf 47832447000599) (lf 3539327) (lf 47832447000599) (lf 47832447000599)) (node (lf 65425170161687) (lf 7600869292068403839004) (lf 65425170161687) (lf 65425170161687)) (node (lf 134704470319301) (lf 9372026969911710318676) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827243630651) (lf 76974940848136) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 4093878299) (lf 981871586225709086) (lf 4093878299) (lf 4093878299)) (node (lf 16980091061) (lf 7527109338470707314718) (lf 16980091061) (lf 16980091061)) (node (lf 12765570287955625000986) (lf 891801246301208588) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3416479) (lf 115458116829196) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989886728896521) (lf 3506491) (lf 10335731738) (lf 1188989886728896521)) (node (lf 22542605918217) (lf 6641530507245635469328) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 9297978763947629002798) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 11006148641) (lf 1990887) (lf 1990887))) (node (node (lf 9961593105864873598986) (lf 3342691) (lf 14093533234) (lf 9961593105864873598986)) (node (lf 3288719401) (lf 7822230218754297856024) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 8043681238323460374586) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867061) (lf 13288874054) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 819742003801809042) (lf 954842291477438480) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3825655833) (lf 8043618171436002656284) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 9372063014101892137072) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144052310303523002) (lf 747672308289945608) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 34636696870927) (lf 810743594935025710) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292335) (lf 8043735266125826129950) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 738678859104550926) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 90169483231246) (lf 3244303) (lf 3244303)))) (node (node (node (lf 900812294652559497) (lf 3211591) (lf 90167872733220) (lf 900812294652559497)) (node (lf 128105521160359) (lf 6715398548333900709904) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125705) (lf 8855419035764380090414) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361843598065704) (lf 882796797234806822) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 44531361882121) (lf 3178869) (lf 134153572876356) (lf 44531361882121)) (node (lf 11879653521) (lf 8043735262827291246616) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 9371927876426256826426) (lf 1728595) (lf 1728595)) (node (lf 1135043461982617780) (lf 15570108449) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 972878685320454294) (lf 918817891968114712) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16711622809) (lf 9372026939125384740892) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962077846) (lf 738678858701897736) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2089087) (lf 115457848393736) (lf 2089087) (lf 2089087))) (node (node (lf 7010483411371519295630) (lf 1116991671687995444) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548465) (lf 9371729708147047514152) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 1157559254183215118) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 115458251046926) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9887797121270329483274) (lf 3457359) (lf 9003056033251550101540) (lf 9887797121270329483274)) (node (lf 12483674284) (lf 9150512881256066826256) (lf 12483674284) (lf 12483674284)) (node (lf 1495245659191222284) (lf 9371900851529957670964) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16980517069) (lf 1157562554328760358) (lf 16980517069) (lf 16980517069))) (node (node (lf 7674638256168252833928) (lf 3539321) (lf 134155988795496) (lf 7674638256168252833928)) (node (lf 134702859460773) (lf 9150296715071022415900) (lf 134702859460773) (lf 134702859460773)) (node (lf 8929188018558074372242) (lf 9372026963314640552008) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 113643749955257345633878072) (lf 1098993768604794962) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10404369013426366930954) (lf 878304192388087836) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094124085) (lf 6715425577628246376478) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 88519813808136) (lf 14564384921) (lf 14564384921)) (node (lf 2105599) (lf 90169349013516) (lf 2105599) (lf 2105599))) (node (node (lf 417827) (lf 1117002666804314179) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 7600959370658021179432) (lf 1728707) (lf 1728707)) (node (lf 17114587355) (lf 1157540563022135318) (lf 17114587355) (lf 17114587355)) (node (lf 3359007) (lf 10066739222) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 11074084997) (lf 3457325) (lf 9224110711864247484442) (lf 11074084997)) (node (lf 1324087980348203042) (lf 1144046255204073507) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 127007486189767) (lf 9150404810258172526636) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810641) (lf 1157540563290570778) (lf 1810641) (lf 1810641))) (node (node (lf 25839664226315) (lf 3375457) (lf 9224317884044176670758) (lf 25839664226315)) (node (lf 1433647) (lf 6420223625954293252120) (lf 1433647) (lf 1433647)) (node (lf 122059751022790) (lf 8043744286519220420662) (lf 122059751022790) (lf 122059751022790)) (node (lf 1648386739964330030) (lf 13153894433) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 1252047979033067543) (lf 702640709056036880) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 93696104730989123407757334) (lf 9371756723147742019612) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990910679573217476) (lf 9298140915524447191126) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13946297033705294348346) (lf 78074452492296) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 6241624093) (lf 783718698635870248) (lf 6241624093) (lf 6241624093)) (node (lf 1564735) (lf 9150422816960100646942) (lf 1564735) (lf 1564735)) (node (lf 121510733439131) (lf 945844441829752844) (lf 121510733439131) (lf 121510733439131)) (node (lf 3547567) (lf 137448349712396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499205) (lf 3408193) (lf 7305658340891777351716) (lf 110510650499205)) (node (lf 31338833158153) (lf 6641539514444890226704) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 8855337970971087274030) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 945846092506480676) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198828687) (lf 3342697) (lf 16778215474) (lf 113811198828687)) (node (lf 3288702993) (lf 7379517368183718068248) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 8043699252721969889338) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955171892) (lf 1157540566243360838) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 963870386419851410) (lf 1116971880478695440) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3825541145) (lf 9371783744745506291740) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 88520082333708) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025499227619420) (lf 9224119709167897591816) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 52228882882575) (lf 963865983540813870) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 8855419026968287068190) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 88520215904270) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 91268994875406) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1197971795471335435) (lf 3342663) (lf 108862657576996) (lf 1197971795471335435)) (node (lf 101716168319113) (lf 9371756716550672252944) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 9372080992216517935150) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 11140382753) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 82209907429036952849072140) (lf 3162487) (lf 115462009143366) (lf 82209907429036952849072140)) (node (lf 11289668611578937106466) (lf 6198817663272125448220) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 1522266157712302146) (lf 9372080998813587701818) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69826975031351) (lf 16375881844) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 17044376608779) (lf 981868287690825752) (lf 17044376608779) (lf 17044376608779)) (node (lf 67624059232307) (lf 6862945487022662680606) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401673) (lf 1157532865501102088) (lf 5973401673) (lf 5973401673)) (node (lf 8523800671) (lf 137448081276936) (lf 8523800671) (lf 8523800671))) (node (node (lf 8191210140627843072142) (lf 963877534855512118) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515681) (lf 7379517376979811090472) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 725164212468531222) (lf 1826911) (lf 1826911)) (node (lf 3473689) (lf 137448483930126) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112709673787525) (lf 3227987) (lf 1125990074984349732) (lf 112709673787525)) (node (lf 1417261) (lf 9372080975723843518480) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 9372062981116543303732) (lf 14027432077) (lf 14027432077)) (node (lf 16913400012) (lf 141300532297778) (lf 16913400012) (lf 16913400012))) (node (node (lf 115459056910483) (lf 3277179) (lf 137455329034356) (lf 115459056910483)) (node (lf 134152768102564) (lf 7379454319987958022172) (lf 134152768102564) (lf 134152768102564)) (node (lf 64327135158341) (lf 8043744299713359953998) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410180968632) (lf 1126015366369067090) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 102814874558611) (lf 927827290380328988) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074925) (lf 7822230222052832739358) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 1157503178955145228) (lf 16711885001) (lf 16711885001)) (node (lf 3162371) (lf 9224110704167666089996) (lf 3162371) (lf 3162371))) (node (node (lf 1315075283132653602) (lf 1117004865827602499) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1459212463857246274) (lf 7896134297435675148328) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14967038111) (lf 1157559254720086038) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 8560172038198548529174) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 13221798021) (lf 3277107) (lf 10335174682) (lf 13221798021)) (node (lf 127005875364007) (lf 1144050653250650179) (lf 127005875364007) (lf 127005875364007)) (node (lf 963883583378350274) (lf 7379508373079091216430) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2105561) (lf 1157559254988521498) (lf 2105561) (lf 2105561))) (node (node (lf 43433863553039) (lf 3490145) (lf 945863679390810162) (lf 43433863553039)) (node (lf 11879702695) (lf 7895963151853741735960) (lf 11879702695) (lf 11879702695)) (node (lf 999913480378695822) (lf 9371909859828724056118) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16175145137) (lf 1044942876494856260) (lf 16175145137) (lf 16175145137))) (node (node (lf 118207768879251) (lf 774698305241579536) (lf 118207768879251) (lf 118207768879251)) (node (lf 104465954168998) (lf 8043600157037493141532) (lf 104465954168998) (lf 104465954168998)) (node (lf 1098999269854716100) (lf 9372062999808240975958) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139105067229403) (lf 84671522357256) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 846764701413228684) (lf 918826688061136936) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228309039) (lf 7896107270340352737310) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855771) (lf 1157559254048997388) (lf 138003407855771) (lf 138003407855771)) (node (lf 3227913) (lf 7231799294908138962958) (lf 3227913) (lf 3227913)))) (node (node (node (lf 92919001391241) (lf 3522881) (lf 747687706016137252) (lf 92919001391241)) (node (lf 89464347826477860678565896) (lf 7600770206279531741200) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485861384) (lf 8043708253324154880046) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 1098968479837356068) (lf 1908841) (lf 1908841))) (node (node (lf 927837191354318991) (lf 3309935) (lf 1099005860212703282) (lf 927837191354318991)) (node (lf 7583703057) (lf 7379535382582227583000) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 9371873833230728282170) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 1157559257941311558) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5972893719) (lf 711652308504789016) (lf 5972893719) (lf 5972893719)) (node (lf 12416639145) (lf 8043735265026314502172) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 137449759055994) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020102025498824769596) (lf 945830694041829384) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 86441664369572614550798350) (lf 900818886352986164) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466993) (lf 9372026940224896368670) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 891801246435426318) (lf 6241755165) (lf 6241755165)) (node (lf 3178773) (lf 1044913185855258638) (lf 3178773) (lf 3178773)))) (node (node (node (lf 24740957888523) (lf 3457353) (lf 115459727441956) (lf 24740957888523)) (node (lf 6789194545579406164104) (lf 8043618164838932889616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7969930299079227113608) (lf 7822257255745224917044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789159081) (lf 945847192018108454) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 97316511015053) (lf 3309943) (lf 137452242026566) (lf 97316511015053)) (node (lf 1482805) (lf 6862900449926877265948) (lf 1482805) (lf 1482805)) (node (lf 118211795902611) (lf 9371873840927309676616) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684415537855774774) (lf 1056886) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50029725442059) (lf 1143997876692082712) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685107355) (lf 6862963501421172195358) (lf 12685107355) (lf 12685107355)) (node (lf 5973385241) (lf 10805641224) (lf 5973385241) (lf 5973385241)) (node (lf 140754603163838) (lf 6051171644292049518604) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 270361) (lf 1144021519950659638) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 9150404808059149271080) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 1157516373765963798) (lf 6376087583) (lf 6376087583)) (node (lf 3244315) (lf 84672461881366) (lf 3244315) (lf 3244315)))) (node (node (node (lf 95118293049477) (lf 3391829) (lf 107763280150566) (lf 95118293049477)) (node (lf 11879686309) (lf 7379400274593406222360) (lf 11879686309) (lf 11879686309)) (node (lf 14832738445) (lf 9297996782744185028662) (lf 14832738445) (lf 14832738445)) (node (lf 16913105068) (lf 2105394) (lf 16913105068) (lf 16913105068))) (node (node (lf 5704687645) (lf 3391869) (lf 5704687645) (lf 5704687645)) (node (lf 65424767508503) (lf 8043555121041219354652) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241820741) (lf 9371909873022863589454) (lf 6241820741) (lf 6241820741)) (node (lf 2056315) (lf 127554154315880) (lf 2056315) (lf 2056315))) (node (node (lf 120409073868947) (lf 1080949679992627228) (lf 120409073868947) (lf 120409073868947)) (node (lf 8389107757) (lf 6863008537417445982238) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 738678858970333196) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 9395650572) (lf 3227907) (lf 3227907))) (node (node (lf 95119098552453) (lf 1144027563506122787) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 9371873823335123632168) (lf 117111747289221) (lf 117111747289221)) (node (lf 778333) (lf 738678859909857306) (lf 778333) (lf 778333)) (node (lf 3326245) (lf 115458787917846) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 40133852274697) (lf 3506487) (lf 108861986488346) (lf 40133852274697)) (node (lf 126456052433063) (lf 7379382255796850196496) (lf 126456052433063) (lf 126456052433063)) (node (lf 1646665) (lf 7822239238048180518958) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 747687708901818404) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863667727) (lf 3195235) (lf 945864778902454322) (lf 43433863667727)) (node (lf 11745419407) (lf 7895990173451506008088) (lf 11745419407) (lf 11745419407)) (node (lf 5436465225) (lf 9298239977124063477814) (lf 5436465225) (lf 5436465225)) (node (lf 16443662547) (lf 141300398473284) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488019) (lf 900799095143424016) (lf 100615985488019) (lf 100615985488019)) (node (lf 104465886920854) (lf 7379535384781250838556) (lf 104465886920854) (lf 104465886920854)) (node (lf 52232641470535) (lf 9372026973210245202010) (lf 52232641470535) (lf 52232641470535)) (node (lf 1144052860663513306) (lf 7748371176069194350600) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 990895282853224588) (lf 1116985074618228776) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325111) (lf 8043708244528061857822) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967399051418) (lf 1157562552583929868) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3195149) (lf 6051225688587089690638) (lf 3195149) (lf 3195149)))) (node (node (node (lf 756688309946753156) (lf 3260741) (lf 11006263332) (lf 756688309946753156)) (node (lf 128104447402149) (lf 6420223621556246741008) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 9371873826633658515502) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 1125990077601628196) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 26939175854093) (lf 3457393) (lf 7748524331441874059332) (lf 26939175854093)) (node (lf 16174686383) (lf 7896107267041817853976) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 9371909862027747311674) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982863572) (lf 14093533217) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 119307280507017) (lf 810731500307120152) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 8855419025868775440412) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962176198) (lf 1157503178686709768) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16980598973) (lf 107761266884616) (lf 16980598973) (lf 16980598973))) (node (node (lf 105014032031887) (lf 954870335466537012) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564849) (lf 8043564134837543878696) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 945844441963970574) (lf 16980353243) (lf 16980353243)) (node (lf 3326229) (lf 882783600209592334) (lf 3326229) (lf 3326229)))) (node (node (node (lf 42334217707533) (lf 3457357) (lf 137449960325156) (lf 42334217707533)) (node (lf 8560118009301034123400) (lf 8043681215233716191248) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443753096) (lf 7822347327737772490804) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110232232) (lf 1098969579348983846) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 6493974569610265067656) (lf 3424633) (lf 127557442535506) (lf 6493974569610265067656)) (node (lf 64324987412517) (lf 7822131141761518780444) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953375891) (lf 9150566955237920948296) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440295513) (lf 16778272890) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 50031738740763) (lf 783712101566103580) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845889723) (lf 6715398556030482104350) (lf 16845889723) (lf 16845889723)) (node (lf 103972048106303450790821912) (lf 1044923633363648520) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1056895) (lf 9002650696090946486284) (lf 1056895) (lf 1056895))) (node (node (lf 1319065) (lf 918844280247222339) (lf 1319065) (lf 1319065)) (node (lf 581699) (lf 8043618178033072422952) (lf 581699) (lf 581699)) (node (lf 6375989279) (lf 1157533965952270358) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 9224110709665224228886) (lf 3391773) (lf 3391773)))) (node (node (node (lf 774704907479523460) (lf 3211609) (lf 891803993603883046) (lf 774704907479523460)) (node (lf 11611185293) (lf 6420178589958019465240) (lf 11611185293) (lf 11611185293)) (node (lf 5436465167) (lf 9371846809433940754486) (lf 5436465167) (lf 5436465167)) (node (lf 8523751503) (lf 141302814277682) (lf 8523751503) (lf 8523751503))) (node (node (lf 151738242203676) (lf 3506557) (lf 151738242203676) (lf 151738242203676)) (node (lf 30239992635415) (lf 8043564128240474112028) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 9372026966613175435342) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727732002907) (lf 1157562559563251828) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 981886983818403986) (lf 810734798842003486) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685107357) (lf 8043600158137004769310) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195859) (lf 88520081686540) (lf 67626341195859) (lf 67626341195859)) (node (lf 3293443) (lf 76973733199884) (lf 3293443) (lf 3293443))) (node (node (lf 94569275629700) (lf 981902372551442499) (lf 94569275629700) (lf 94569275629700)) (node (lf 954875284410613892) (lf 9371927866530652176424) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1056849) (lf 88521021210650) (lf 1056849) (lf 1056849)) (node (lf 3260711) (lf 137449020801046) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p43916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbcc90b52199b2e1d9c90e92191639487630883d70796067a90dc19f1639486690c87670c2e0f5c1e883cb01d20bb40a38c5501e22ad290cc1851c2d485e62a82dd1d0548563b3861707ae0f448a4800f191a052c0798ab4a4270f2c1e1887306c948461148c0290e313443bdc00310e222d43bd520f837605ea906c61b0c2e0054006845ea417009c8c7c7f90f2723a43c948039006463c204520985fe452a903c53b23ed4816076800aa4070b8c0f952018eda1da433751ff8ece17c430f51fd8caa1bd28fdc2c103ea095a57cd1fb06da0da457c51fb95ea0ddc59651f98ec615442e88600a3ef0f9420e51f5878618240e6416f82de002a8f9c1dd033521de43b8600a3e318043a88903111d47a60ee85c123d147be0ee837f073e0f628f6d1df0b3547ae34e862ca3d3179430f51e78ad214428f1c3e30bca478c8ea4d859b0636141ec51e587e2170c23c51e38b7616f41ff51e1905e0ee28eac4b323aa187a8efc4e509ce1a842cf4b61a3be025c04a8b60a3bf2e540498c2ca3bb095c13091db8c62087a8ecc3e307f9475e0fa8260a3ab10ec24851d38f1e226a8a9c21106291f0e8a987c2a3a31e2446f51cf8c021f7c47c889084e30ee4138882f239b23e44054877912223e443b48978f1a225c30051cb8c0a1242430c89910c1472640788c111f9240e4828902a38f23ac3e151c58ade1bca437c86f0faf234c3eb51c3898e03ba720c6590de935e6160838303ea35de6bc8d7707b138fe71f8e4107b147060ef81490c2e0f628dfc1f5237b0e0c17551bb8c6218b28dcc38305820f620a1c1df028546de2b484b9236b0fc422f51b38bd2166a8d8c1db03be29f20a4c1df0291071e0ed83a3038d30a661487fa91e31f6c44688f0a35f46a442451ad814e46ae3fe91a991a61e9a28ec5210a3a1802411c905104510561f28414a34f0ee445f88c11065469643791a391a623b28d0c3e3087a10528cfc27f00fd21ee482887a90c72414431519da2b6082a5f1c89f0c492f863ff87c5916a1f1237cc7690ece1be438087070e16348a5edc76d0ed62f8c5ed863917c11be63b487670df2331c37f8cce8df31c1437c8cc4a33722344264785900613443c28874a3330f7c366863f0811465e89987f8a32b1ddc3eb517f8eda1dac8bf51938f0a200a8c8c8030816463e3c2884e8eeb1dd41ef8847081546361f0913c8f4b23ac3d2518b8a7604ba8a5c1e52296083a8a2c1e50602451489d518987be07943b6876b0cb6197420f8221080e082c40bc84d111a20023bec8170efa461e3bd8002a30b00440055183834204ba8c0c76d0ed618f431f8c9ca2bb0f848ae517f8c7a18fc689517581d6002a8aec523227b102c2688d81908e30a6475886c90e707943b687690ece45d4391871f0c4e18ac34e86a110e630a47418e7b1c0239ac1f084ef0cde19c423082871b02012c88fc3ef1c6320ec3b8876f8ede000a614c34b1c620d2c0f2876d0ed61da4337867122c611841378c29227a38e440887710fde07bc110865d223d30a60f2915d225244d4614515d9c7a457489d917d907623a44084c2983ca30a28aec3e122ba3892718c1e51c6121ce1a581e510e639ec718cee91dda44ec40887710fde1db43b4867122c609bc7188c2985be07ca439c34b03ca30a44398781103244f48be8e772277079489d517d9d0e44a48b18e3ca27b079489e8e82985330a48bdce7706023b62614c3e106960f0c10283d1062e079476c8c29099a0f8473b8ed10eda1da416a88130eea234436b86d50d4a449c33c8c9e990f14446464c2986961db43b4876722f645843648ca1190e1a0c8b28c28a2f7146430d8609091e106c21e8ed107c21db43b5876722f632746518679229e39da8bdc6db1d991fde3c287f6899f0f842675179a23621aa8bbc3d107960bb28b1c76d0ed2458a886c003221a07ca3eac04b030a059c07f87d50f6f23a43db51758c22182489b859aa2e7012c0c28166a2e30a040ff4c838d161a04641515583ca45528b7c3e10d4e1a941699157099d45b64468872a2d70bb463848a38c4a133c4519169916a21c28b3c76d0ed61da43b38d270d4e34a28b2c2630ce1458e1408670a2c31db43b587671946327433f8c84a2bf10f432d515d89de0fba8adc6250ff623ac44f515987c2134416a915790e6223440c5155852a083a8a9c8eb10254546114820ca29f079418091278c4a449c16a514d802a002a89bce770d421da43b391370e41452e3fd877510260b528a4c6170c22005c28b5147830a03fa167c1e5059e45161079143a1fa204a8a0c2d110261dd43fd820ca27f0bfc6f9513d9dfa44ee18082d4a273228c3125137869607943b687690ce209bc1408e2d225e3b4416f912903e644d6408913391d21fba898d129224e1892897c76b0ed20f441e5912d85d21b02895c2870ce144a616f82d2a24f228c892c8b5102d1dde4698776a2471b3c62651218d9a340288fce3904523bd288ec7770005446e474883aa23304ac88bc00b222b00cc0a55113841e441e88387faa2231894452910f8f021dfc001510d8fde23a43b7510b8816442642391078eea1dce3b98002a20b227c881c8eb108d1de63bc88a191421892880c53b09d543fe46988a0a1fb23ac3fd4c6b8eda1dac31f863d18d543ee0f2820ea1f3079c16750f783ce0b42265c3e10995) (q (ReplayFast.packedGroup 6 0x2eb63b587690c2e184436086c70d3e143a5d4c36310e52dd63b6876b0c6208fc32e4b5b860201f259ec89d0c492c3e2a886e6949f03b42884a3d87d648540f748558f1622fa395c6a305e50e5e3b6876b0cba00f432d42ab8eda1dac77a8e3904a6198a038c10100fa040c1cb83270eda1dac3b487670eba18441eb83cb05561a8c3958bbb176e2ee431c8c550dce2bac46f819f0f1222f434982b1056e2d6c0388a3c8e570aac351810100fa040c1cb8107064e18241eb83c303961cac42a8a4e940f354c6a784251ac1215608083d107960ba442a8a07240a1db43b587670eba185c30886090a1e150c1f48d151a2e18e4536c6e7086e238c42bc8c110ad293e20f810100fa1db43b587690ece185c30486c10c4e1a7c32d85431a2a345c31c8e7f06063be2395c6a300fa041c08083270ed61da4527872b0d8d293e3b6876b0ed21d9c3ae80f31a0e342c684863918a91cae1e883cb05d21db43b587690ece185c308860907ae0f2c35f869f0a862cf40cf828d0ce10aae080807d02060e5c083860907ae0f0c1558a4f0e56073a527c41f0eda1dac3b4876707a20f2c5dd8bb717722ea431c86a501ea359477a8b750cc6094c1794a4581ea03cc587472b87a20f2c176872a940f1d9c30b860907ca0f9c2a08a0690ab07ec90b472b80fa04040818107072e0aac1e1860907ae072c522876b0ece1cac68480f518dd1cae080807d0ece1d7430b86090c72293c3958693117a1e2442a8437086a13ec20085471a09293e77e83031d0529163b687670c220f5c1e883cb1426341c07a80f318da2d1c179819f02d6290e009800a872f1db43b3860907ae0f0c25584ad093e2edc5358cff0156073a155c6170c22145c1f18511064e1db43b3861b0c120f5c1ea83c3072e0aac0e78bad176e135c15b8a3d01ca038c396c00d00150aae30b86110a2e0f8c288876d0ece186c1eb83d505562eb45db84d7056e28f4005914d0022039a155c6170c22145c1f485110eda1dac3b3860907ae0f0c0e580ed243610dc42b878b11c61cb469382ab056e31340548a6c8e5b185c3088511078618241eb81cb01da145c1f1876d0ece1d741e883cb0dce1cac8b38c6d05e64524005472b8ed21d9c15582b1056a0adc39586a714de02a4627472b8ece0f441e5872b0152293c522922714851cae3b383d1079630646059227178d0e5e1f4860907ae0f0c3958397039d1cae3b6876b0ece1d745db8bb90c7210dc349858990aa238445e43978116131c1f4832703ae1db43b587690ece1d7430483d70786072c0a680ed243610dc428885510ae1e443c4878b11061ebc45e88e301a21a4c5358d291a4e34541cb80ab0dce134c395872d19fe347c2e98588a4370f8c3b6876707aa0f4431b92250c7218fc90d8c02a44b18dc1f1876d0ed61d9c1ea83d11a4e18f4603921b8016005c8dfc01104c1445e1ea83d104b2097c774c00f00150e5e045832703ae1db43b3875d0f5e20c406883b914d60e5c0548c4a9947094c0ff4ca18ed61da41e883cb0d8e0ffc00b82e8991b03a40054c878d3e18b263fc3f10a2d2f6688d884493af0adc25780d280fb1d9c3b58ca30eda1da430b86110cde275c03e85550ab2323463f83f10a1d2c7615b84af0d2522ee1b9873680fb275c3b687690cde19c43b3861107ae0f2c64388bb163a01f40cf48bb9dd21d9c3b58ca30eda32843b48ca50eba185c1eb83d10b720de439b8c5511ee0edc19883330f0e2f6455a88bb02961a4c01e84ab18fd321e3b3876b19461da465286170c221a8c3528c8698ab0de42dc86e70e6e237452ac8f911ed275e3b687690cde19c477487670ed6328c6508ca50eba18441eb83cb237e2f6419882b518aa275c37388dd11be1e1c3c488f7117a1a4c2fe84af0e6e29541bc80752435275e3b3876b1946275c30b83d707a215442aa85590aba325c6468c7f156a135c88b4c558ed21d9c3b58ca3194a0f441e586a30d4e31548b182f2a37f1db43b486710ed60f441e591bf0d3e488c36052158fea21064468840a37f1d9c8df876d0ed219c41e883cb242a489c62a52158ece1dac6518c7f0ab21db43b4866f0ce23ba4652875d0d4e0dcc19686e711ba1e1c47b87370b722c7403e9214a37f1db43b4866f0ce21d9c3b58ca3194a275c1e891bf0ed61da430d86170d3e1afc31683f10ca248a422a4ee98ece1dac651876d1942275c3b4861b0c2e18dc31d863917b231fc77492250d3e19c433786bf24520fc422a52258ece1dac6518769194a1db4650863b17b20f4433891bfa37e31543538e8322c61d9c3b58ca30ed2329462a86a7244948ae741922585ba38e2774c7670eda32843b58ca30c7231fc3b492250ce219bc774847507e21da43b38ca50ed6328c64686a524293ba63b3876d19421dac651863b17b20f441e58ee9244f07d417947d38f1e1f4a774c7670ed6328c3b48ca518aa1a9c77486170c22143474e84f1191948963b687690ce2489c91252298ed61da41ea83d10c5a1b0431981f504b1489630b86110a1e1d9c3b58ca30eda328431d8bd90ed20f441e59224a44f1db43b4866f0ce21d9c650876b194618e463f863b17b20f441e583f1244b1b1c911c1f505d1488601a800aa43f0fac41dc62510764866474889ca42f1db43b48670a42b1d9c4eb861107ae0f441e592190016067c58e92151c72) (ReplayFast.packedGroup 6 0x2b2c0668c6d0f120a9414987670eda08cc5db923b1596075c509861107ae0f2c0cd814d02de1f7c0058ccb11ea05c41c987911a3e1f9c2eb81b48fbf1da43b3876d1a521dac69380cd18da1a9c1b9829314261d740b7800b199605c468f85ab0e061cca152c7670eda08cc5db923b15960f441e1810102060c6403e42719c261b6c70d40cd819a0a4c1e883cb05d209fc0ff40cd85261d9c3b68233176e033491d8acb0c3618441eb83d507a20f2c17482ed03d22dd411e81f518261f7c138807d02060a9410f881d11b6049c074819b00fe0a7c07248db8ece1dac3b68d270c2e18246f98543229120763b587690a0e1a7c35f42a58ece1db41198bb724762b2c03e8103019a1dac69387690c2e182431386330d7e141c29f8d15025a345a138c7690ece1db4694837704662edc066876b1a4e48ec565833303ae01443ae821118960e6c15282708fbf1d9c3b68c1305260334509861b0c2e0f441e1845f19ce281c319841908361f7c18c880b8246002a3efc7690ece1db4694837704662edc066876b1a4e48ec56583330aba075c3ae807d043e040c1cc87df14d60abc00f83b9027620c43e6c8e10f991f7e30d83d707aa02b407242938ece1db414942338eda1d9c3b48d2914261dac69383d107960f0c1198319023e002c009801505d231b43538bad24551e368828eb6846708cc03e478981e22d1a3c0c831077108ce3b68767142608cc005829387960f4400982e918da48ec565876901e22d1c03b80790ce90a460998d6484671d9c3b5876d1a4e185c30483d7078608cc3668d150242150c07681ca84671d9c3b6923b1596185c304823301d203b46f98543052508ce30483d7078608cc0e5416b8c220f5c1e5816b033508ce08080cd040a1d9c3b5876d1a4e48ec56583330aba1da4694875d0c220f5c1e583c30f02066c3518b470dc616e41bc88db11ba1e443c3881d11ee0c3c39983910dee0d9466540cd8eda1d9c509876b1a4e0a44066800b01d208cc5db811f024201f468a86cd1c363994743887324263c0c1a98cca84671da43b3876d1a520f2c06682911426002c074861107ae066c5a3837924762b2c3c086a302021dac69383330aba075c3ae83d507a20f0c3c487870f9620bc46e813b0dce006c31b825f062e300c03e82331cc11e263b487670eda34a41e580cd0522284c00580e90c220f5c0cd8b4706f216e491d8acb0f021a8c07581d700a21d7430487df11ee064439981530dee167468f47818ece1db430b861107ae0f441e580eb01d20bb4288819b148a341a066c2910ece1db491d8acb14260f441e580cd00161e24176876d0ed61da43b386170c120f441e18781062a1afc03e81071a2a135c2a147898eda1dac3b4876718da1e243b487670eda34a43b58d270d4e31ba3c4c6c10f031db43b386170c120f441e1869f063a150c9214293820e3452148c76d24761dac30d861707aa0f44009800d002a095c71c920d08ae09d6317865c819b0f541e18275054603343b3876b0eda349c91d8acb066615740eb805107aa0f4404587810036003406a813b14d600fc02087cd08921e2412c87af04fe032c1578c1284eb375c3b3876b0eda349c91d8acb0666075c02887691a521d74625829505260a446d192491a8607a413f8c1306ee09c2066c7670ed61db4693923b15960ccc2ae81d70ed234a43ae83d10796033400d813b0fa21e3447282750c6e1b9c35186a705da31b213ac7670ed61db4693923b15960ccc2ae81d7019a006c09d87cb0f0e202c6eb83d507a237ac13a82592422374a13ac7670eda01443b48d2903d209fc609837704e903361e180cd07aa0a8c92340cd9bae377c925828f019a1e068b18d42819b022c3b3876b0eda349c91d8acb066615740eb80511422283c00d800d01aa04ec535803f00821f34110841f0f12082c3d78801019a1e04251884d080d492e3b3876d1896491c924c08b0ece1dac3b68d2724762b2c199855d03ae014400d80d5027629ac3e682a90f121ebc06552479a8609fc1344d439a86375c3b6876707aa0f4412b8dd3044e300a922c7cd11c21eba921cd15020e01f291dd239248645be080876d0ece283c3b48d290ed6349c3ae81132476045c08a80eb01d22edc5a38d1500fa154436683290732386c7768e8702a605448b78ccb0dc6484c410c8e7061e1e3c4105243a47a49063b687671426002a91fc905103948f630b83d707a200340a5523b8c220f5c1e5923901d2066a91cc3d707a2185c0a3521b83aa054c2eb91cfa39e06428b3c8e511321f42882cd65084e3a72746c63d22cd3a0e08e81489cc30e641dc48bb8d4e22ea503d105140e3a342148e9898df3a0c73083d1078637bc18a8c6e97db1db43b38bed0c72486a5f6c76d0ece2fb467351d787aa0f448eb4c0b8c76302a91bc601019e1e2c44a52358c021f3447088928f171e2c3d852338dae48c640988d191d62342917c23d040148b6181807ca44b0f441e18316a28307948a05105940e10bc882521b8c7e300a5f6c63b17d9459e0108d60a2931b3468a513f8ed61da43b38d2b0d9a3462882c4271d6538e63b6876b0cc61d9c6938acb1806339c31f80231ac1353e743913f1cc9345e3668df29a130f441e582e89a0b114c1fd4cff8eda1dac31882490cb931be17f807c98331e3c3da4c0b803a35825dcd1050c49))) (q (ReplayFast.packedGroup 6 0x3acc77c87690ece185c30485230a7e346251ec7690ece2d2c351876b1a5600dc3ae83d70c2e0f4416b832d175a1b1c1f480f1159a052c00d8a3d095618e42ac8a6c947b044c6754a139d3213c47724a0f8d3e44ba503c7690ece185c304854111ef08cc395c72b19491946328862c91eb3a3467548db8ed21d9c3b58d2b0c2e18241e883c30a860c6468c807d0d9a04246f9489d8a7604a2417c76b0ed20f441e5800b07ee005c17486c68fdb0fdc00547e587ca004421f83fa836706cc90b472b8ed21d9c89f872b1a311f7e44c87e4883b0f9430d8617083a105c13ac62f08bd06d63b6876b04e906ce0d9828103691e4621f80448e57041c6f941b5a4020f943b587690c2e18241e883cb05d21b1c3608bad0c4e1a7c1f883f70836002c074854283670f2c1e181b306ca485c34e887307ca18b4319862f1cba18dc01b88730d3a1dac395861107960f5c0ce83e50ece18cc9148d7d030a06d23c7c76d0ed219d2395c3e50e5621cc34e8dfd0f1318cc316472b87860f2c1b281b38c220f2c1eb819d0ece1e1c39587890c4e1a7c135826d04de4804230878f019a38040f38281036503360668b45165e057c575478f87ca186c308860907ae0f0c0e591f5015e107420c847902421dc61f9800a83671db43b58e1d1bf2383c1f081b31c26197432d8221083e10f451e8e0483671be401b876b0ed21d9c312889d0ee21fbc0f782210c7606cc69587031a4103360668b9302a6331a3c4c76b0ed209ac36082811a111e1e3b487670d3a1c82395c6110c12167a353cd95030a384a2fcc3e501d61a7c88045dd8ed21d9c39143b38ed21d9c30886090b3e166c350872085271e3c3f64291a34e1a4a0dacb490c762bca0d9c0370ed61d9c666863b17c903360ac8151176901c672e8ef9060239fa01bc76d0ece18441eb83cb019a00dc0cf8b46806f48043b3876b0eda349c1ea83c307960f4401b810100e24704565861b07ae03340738a6b0ed234a40d981b50d4a1a9c6838c6d23ca339c71c801f1a76016c9138c12836b06cc3b3876d07aa0f0c1e583d1006e040403891c105222b2a0d9c61b019a184423c87670ed61db469383d507860f2c1e88037020201c48e08acb066615741eb80e714d61da469483790b7207543ae86170c121a8c40e873711ee1e1c44888dd0dc6150c68a85270a5236446ae80c70c0101c601b81010ed21d9c3b68d2906f216e40668a130ed6349c3ae861b0c2e184430483d10786006c0d98d07036a2b2c2ae833305261a8c90091e508f2339c28380710e6e315447b8bed0f0e23743718543063a345410a85270a56106c75742938ece1db40da8acb01e245dc63641b38ece1db401b81010c2e0f5c1e880f3036508ce1e883c3063106d601b8101247106ce0a38aca8183134c28740378ed21d9c3b68d2906f216e43b58d270eba0f441e580370f0e23dc06088bb0e6e1cac63641b1a2ea143a08cce0b01d2378a060c0c1001e1d9c3b68a13023231b40788acb00160f5c1e8861722de051a08cc1b10d4645da060c0370f0e06c4351876d0ece046468386170c220304089851683631db43b380370f0e23dc3b48d2906f216e43ae873681831d9c3b683d707a2185c0a58acb01e231b430d83d5019a039c5358ce71c7203040fa805b182504663b3876d11ee1da469483790b721dac693875d0d4a1cda060c7670eda186c1ea83d7019a039c535861707a234ec00f814b159500de3b3876d03aa03343b58d270eba186c30b861107ae0f543e588dd006e2b2c2ae83330276006c07980e71a0e29ac00f8ce70226117c060851682270fc490040c18d4618dc37340378c2e0f5c1e8814711ba03343b3876b0eda349c3ae861b07ae0f540d88d150aa2044c53580e7023200dc01c8c030cc60cc46ca86e5030a0302089c7670ed61db469381b11a2a06cc1988113180506ce3b3876d036631b40d88d150ece1db43ae88dd0ed6349c2a8861707ae0f441e5814b0466003c0da82f30d461b9a119c3d10ece1dac3b68d270aa2284c3ae83cb001608cc17686a30dc5044e1eb83d10c2e052c3b3876b0eda349c2a888910ed234a42dc81d514261d7401e803119ce12b430085dd176e044c00541b18ece1db441787691a520de40ea876b1a4e1d7408d8117023a2edc03e832907320ee43b3876d0fd20754066876b1a4e186c30b83d707aa0f440a58293076629ac01b80e30232198c0458d95030a06c21d9c76d0ece284c1598c03054b00c400542938eda1d9c01c803d14d60acc60141b3905e1fa43b487670eda34a41bc81d5019a1dac693875d0c360f5c1ea832d01e22b2c14985f90aa2156468a8ce72472046c08e8bb700fa0e641dc81b90116038c53581b30eda1d9c30b83d107660acc05f8c03037200f45db811b029106ce3b3876d0ed6349c149855919ce154468a85f901e22b2c196882f0fd21da4694837903aa03343ae8d73023604745db807d07320ee40dc82b30186300c01e8d3a823300dc01c8bec818322443f487690ece1db469485b903aa03343b58d270eba186c1eb83d50d9a01f408c8bb70bba18040d9808b0182038c53542338ece1dac3b682331a4d0a4e3b3876b0eda349c19687691a521a9c3ae88dd0dc61b9c0788acb0c2e0f5c1e8814b028e06d49208233822e045468a86cd00f906d6019803117d903363b3876d2476) (q (ReplayFast.packedGroup 6 0x33ac60488dd08aa00f401d8035159a29bc0eb83330aba12bc11b80d30f661ed43d888991072230441a889b0f9e04ec08081cf1776041468c8541031e0224902819a8113044c3b4876707a20f2c5a580f301e2342c63883f105e607d4044418f8ed21d9c30483c307ae04040e78bbb0eba18441e58d6f033e06b40d78b4b0772063c30042378ece1da401b876b1a5614a431d8c09101208f411b480980a200dc3b387690ed634ac294863919d618ec604803d159a044c3b4876707ae18441e883cb033e0bcc403cb4b01e231c2294c7690ece1dac69588070a52201c46e88db08a623dc3b387690036284c4628839101222fc46088e30ed634ac3ae8a07181200f41298acd0aba1f443734a13806e1d743494a07846a081411b49d78ed21db4137867491ef044c3b48767006e0f5c30d86170c220f5425784a714de33b4071803900e62b345a5872b81e61caa46fc2f305c631c246ec0370ed21d9c15a82b7181200ec5374807900e236e6e18eb30f5f1da43b3861b0c1212143d748bd82261da43b386170c220fa427d872a900f1dac3b68663049208de30d860907aa0f0c11b47d182261da43b3876b1a56185c30883d107960bcc28b8c710d52342a3d7c4971a051cae28b8d0a846f125c15187690ece340c11b8036872f22643d94331856e12bc06742378d06313a0d8c1cf035e2eea089c2370c6e1a8c3b487670ed634ac3ae83d70c2e184430483d107960f0c089801b19fe201c2248397033e2d2c0ea81b1159a0ccc2ae86e711ca22643e8813b0202151c18e872a83631da43b3861107ae08dc089880708a60cc43b58a190c2e0f440d84397846e044c403845306621da43b3876b14320f5c30b861107a21ebc56681b1828e0e5c31381b10d7d1ebe0288113003608dc31b86a30ed21d9c3b58d2b006e1d740eb83330aba1b9c46f88e10f5e22f44eb8a6e917b1da43b3876b1a56157419981130036075c35182370c6e1d7437388e511321f4409d8101100e11241eb86170c120f0c06a81cf177604142a38d18900f0f2c1e8823702261db43b5866304a61da432d862722590cc608982370c6e1a8c3b487670ed634ac01b876d0eba201c67586630ab200c40168acd14de0ccc19848078ed21d9c11b86370d461dac69580370eba00cc0178acd14de0ccc2ae83318dce237c47088bd1639044e1eb861b0c2e0f441e5814b0662201c0898bad08ae06cc417801305d120be3b38769159a28641eb86170c220f2c646819b169603cc0d88d0a82270cc408987690ece286419888db07ae0f4430b814b159a201c30883cb1a160ffc0798b4b033603a441748db87e60fd46504807846e201c31788db0ed21d9c50c86170c12321c2a148db8ece1da41eb83d10c2e052c28e8acc900f0cc43b4876707ae0f4430b814b159a186c22b881d140d14763b4876711ed0cc63b4876b07a208dc3b686630cb6189c31886c123f6485a11bc7690ece1dac6958a19006e0f5c30b861107a20f2c11b819b033e14740a58acd066233ac31c8d61003e04cc5378deb00d63232198c7690ece0f5c30b851d0796184411b819f0336286430d845f241a2074198800a88cb16a4232451d879618441eb8237033e066c3b487671432003400580ed066305ac07488db17750a966058c08846f1d9c3b48a3d18e21dac6958a19006e0f5c30d861707aa0f4428e82370296117c5668ceb0c7223746b08023026630246f5826101d607e400542378a3a1d9c3b48a3d18e21dac69580370c36185c11b86390c7633ac6048455006a00ec0d983d10796488c03f42378ed21d9c3b58d2b054a1574199801b0a3a2d2c0ea86a314321d741eb86090786237437380f311ca342c44c87d10276040411b800d001603b426c81cb1c26348c0a98bba846f08dc3b487671696147446e8a3d18e228641e883cb0d4e03b488b823d05d108de3b487670ed634ac35182a5066615743ae86e711c62304403801b147a31c401b83d10796302415a823703d20ba2152c01b0a3a1da43b38b4b03aa1a8c3b58d2b006e1d741eb861b0c2e0f445668147054a115401c803d036629bc6048051056e12bc31d833101a623743d9853b113234644728b0e854b0f5c1e886170ece1da456681470a3a1a8c3b58d2b006e1d7467584ab0c72156446e80eb054a302415a83310dce237c47088bd0d250a963b38769159a286415248dd8ed21d9c30b86110a1e284c685451d8ece1da428e8ceb006e1da43b3876b1a5618e4766451d87d21d9c3b48a3d18e22d2c351876b1a5600dc3ae83d70c36185c1e8851d0296117456681b3066615740288015148a33b404384a70b6e475c604863b0dce237447c885d08c929163b48767159514763b487670ed634ac28e852986620ccc604803d1599147621f801b103a1a8c3b487670ed634ac01b875d0c2e18245228acd0aba147431d8c09007629bc15b84af14da1b8c29f8d190a5229aa565c3f101e6342a294c1d50b6e017406987b50f6220e4460889b0f9e1804294813a94db00dc25782b70ed21d9c0ea88df11c21ebc069805d14d703cc67683f11a1514763b487670ed634ac5228acd0aba10fc00d881d03aa1a8c01b875d0c2e182477286e701e6237c4728d0b11c222641f888930fa233b409d84a70b6e040428e85411a31291621f881d0ed21d9c3b58d2b006e00f4604863b1dca) (ReplayFast.packedGroup 6 0x201c67d86fd19f12026314801507f5201e3b48767196232dc37d8cb49007186c3048633091d1f9e3458683006d1f460f2919c8f9f1db43b38ba517421a045b147b593ee18923d9c76d0ed211d433747b1985a335c3408cd08f4f2d8452c47778346029c00187770f4d1ace359862c8f5f0e240cf47ab8eca0ad431e86928f1f0b0c071478d8bce1d6a3aecc252246310a395c68d0c761b4a22dc4c30596039222cc4590c2a116a353c4b10921155625c85bd0c3d147626080e2894f1af42e2874487671da41a086b90de1067e0ee819e854b0de439a41b5802234120d8c11d067205aa0d6c5630bd612cc30f4171800646540b1416b8ace051a044c7670ed20224152411388f24802044c3b30112022c3b48767143200dc1eb86110796044c00d80d5001629bc0d881d9056e12bc0688b4b0f56066c0b7816b02e224140a68ccf1776348c3f383930bae06da089c11307a20f2c3b387690c2e06b430885171a161dac69581b50ece1da41eb83d10c2e052c5668113035a184428b8d0b076628641e58d6501e604cc5a58def191a066a1d9c1ad001a004c35342a5a43a2d2c0d8c1ad02261da43b386170c220f441e585171a1603dc8b541ad835a044c3b4876707ae185c30883d10796004400a8017033e0bcc0a5872a835b1da43b38a19035a002a0d7c803041906b60d787690ece0f5c30b83d10362114c0a58acd054a342c07981ad16950a9608986170c22144426b80eb0a3906c608987690ece28641eb86170c220f441fe851109ae03ac28e8147159906be08987690ece1dac69580370c36185c1e883cb03620a9468581af0c7218ec6758c0908ba00f456680f522d506be3b38769054a342c3b58d2b022606bc77a42a58aaa06c4044808b02261da43b3876b1a56286401b861b0c2e184431c863b19d6302422e83f107ea00ec00d88dd19da002c53784a703b203443da88391136144426b84d91a32348c2d491f8836300dc3b487670ed634ac0d88ceb0c72044c50c86170c220a9400b83fd0016293c01b87690ece1dac6958ceb0c72022450c83d107860ecc9098e5d0c660a7c20d821f02460c621d9ce131cfe02243b48767199e0d4c77d88731cba08de14f826c83631da43b38a19087e06c400b823700150aae1d985dc846f044c3b4876707ae185c30883d1079608dc07480ed028e0bb428882aa846f044c3b4876707ae185c30883d10796052c0cd82368e57201c566455582263bd43b4876707a20f2c1768e7f05c231c20d8c7690ece1dac695803707aa0f441308c090c760a920c7c76d0ed618bc8af40898112063c0d88555089210f4353c1130ed21d9c1eb86170c220f441e582f30296145c155c2ab18e115560d88089031e044c3b487670ed634ac01b86170c220f541e883cb05e60a94638863b1812098421f803d0a2e0aae56680f51a1506c604487690ece1dac695803719d618e40d882a582263bd471a87690ece0f441e588de83631dac0c7876d0c5e196a044c1e9031e044c3b487670ed634ac50c803707ae186c1ea83d10796022453780e501c6003c0d88ceb0c720aac15283fb00ea132617682028363044c3b487670ed634ac01b843f089200ec1528c090c763bd2044c18f02261da43b3876b1a5600dc1eb86170c220f2c044800f0362067c5a584c9087e112428b82a51a163bd46cb80f70c76016c6388c0903ea3052264c7690ece0f2c30883d70112003c0d8819f169600dc05d876b1a56286430b83d119d601040218639028e094c64686a68363006c01b84af056e07640c784010ed21d9c3b58d2b00a2034c3da87b11072230444d88590f9e06c467586390ab210d20d8c01b031e044c3b487670ed634ac01b875d07ae185c3088609078610fc22485171a1615541528dc71dea3a7431d84f71812180401e8acd105e0ccc0d8813a854b1da43b3876b1a56044c30b86110a2e342c0d7c3d1079606d2044c1af002602220dac6a922d502263b4876700a206d467583d707a2185c0a58acd0176063c089876b1a5600dc30881ad169603cc6858517087a022415241b58ece1da41eb83d10c2e052c56681130ed634ac01b801f0e5622f46b241af8ece1da41eb83d10c2e052c56681e9031e044c01b86110796067c5a580f301e2342c6388517035e016c02e8c1519da07d41f88c09036a23d20d7c3e90ed21d9c3b58d2b006e0f441e18d3b0e5600746758c0907e235e43c7418f82261da43b383d70c2e18441e883cb031e06bc0a5819f046f2b345a580f122d506be3b48767035e2d2c028861b07aa0f5c0c780e514de1dac69580370c2e0f440a58acd046e13241f4872b19d61e3400e808918111e360c78d3f0f5e354a395c55d095e0adc0ec8639003e034c21b85298f6a20e442c44c98ece1da41eb83d10c2e052c56681130c221caa11bc1130ed21d9c30d8617002a004c22b87d10f1a33aa0d7c7690ece28640d7800b00f201dc4eb8c14835f1da43b381af19d6186c1ea83d7031e0394537800502261da43b38a1907ae185c308860907a20f2c0a5819b159a32340768171003e14442a08d231aba342c2648d18835f063c30b861b08ae00540d6c1130ed21d9c50c83d70c2e18441e883cb0296066c566800b01da479c1768d0b01ea31c20c7c7690ece1dac6958a19006e0f5c30d86170c2218241e583c3003614a431b86390c76)))) (q (q (ReplayFast.packedGroup 6 0x1fbc14f841d04d218a4005863318011fbe03886330c4e1db43b587691b9a36e46d8866507be079c338916304de36a40cd82d705be1b046e3441d80e218cc30d860907960f0c14f826d06ca05cc24780b885a32edc66d863b17d5066e0f9862524321fba038c6270ed21d9c603807082ab1844304859a80e3055431786290c4e184430483d10786066c18b8b47222e002c03889f709ce13ac20e82d1165e167a168c3c307a20c5c168441d8c2e184420783f5083a003c3fd49f787860f4418b862f082214ec168caeb05a229bc4fb4a4f8376293a038c629001618bc88b83c307a20c5c0388b45165e06ec2098a4f949e02ca038c6110c121664317876b07960f0c1b280711e063be47438e1b184230241a98cc30c762f7a038c3cb07860d9430886090b323b841e183d1062e18bc6108c1300e22ff45ff4c2f85ae1b02616c74900fa286472e83091bd5308676285831c152ffe3b58767006e348431d8bfe97fb1db43b586cf0d96343468d8bfd082218f466f419b82aa066c60ac6110c12167c076859883370f0c1e883170796066c07680eb06ca2bac770885990b20224609419b8c5e066c0748b4587860f4418b8aeb00fa182430b85430ed6305477d8f031de237d42938bd5192618ec5a28bd2982b01f4605c7491db1066e3b383cb07860d940cd8e671c8a37f47328e5906a61d242c18cc683370f2c1e183651dc209ac1e183d1062e001431486270eda1dac3b483d70c36185c30883cb1816304c0cd866f22c60a1c17484790d8214441fe841111b630547438e1b1b360d4c0c28b26982b1dac3b387490d9a3482609c76900fa216437e8c9a981702248bd885898131db43b480371a3a1bf466041558c4e1da43b38155180f1c841b188731ca92fd65fa863d19a9300e00b81fe98031db43b483d70c36184430483d5091e02d403680e7002211e43374bfb87be464487d4bf98eda1d9c3d84bf38ed21d9c67a8cf70df633ba46dc7690ece236c0448cbf0df632f2347c3df0d1e102a5f8c8d311652fb603e867f19212f1687e883c97771d2438848ed8c7e33f246dc7690ece236c65d47798e221de44764b4983ce449a5a2c3d516330f4442649cb8eda1dac5a442d19cce3bec1688a6e91c70d4c709484da2c60962168ce8905fe37d20aacdbd0eda1da430b860907a20f0c18b884907be055429f82d1165e2bac5dd807d192a324442689cb0e9219fc34088e31ccd21361e183d1062e01f47818e651d0e29ac03e876d0c3618242478c8285a3185c304853f10921d9c308859d05a221345a283011cce396458c8dfc968b1824308859d0ece3a247008e7b16331d2429185831a21213630486110b3a0f2c1e183650eda1d9c30d8f031d0e3bb470d858306a63304663867f091e201a168c3cb07860d94136828f07a20c5c1688bc482ab18d41e183d1062e0554076884d159b2bac03e8ed90e923b82535c6fd2295213631483d70c2e0f440dd800b024e2134018814a909b1db43b583d70c2e0f4488a866282ab29ac147884907860f4418b86290c4e0f5c30b861102aa21341688aeb01d604ac00584e70296003c00887fb941e145a168c6270ed61da41ea83d107960f0c03e87491cce3a240f2820f0ff623ac40982d105ae1b0477f82df22c638fa426c3df07860f4418b86291e0639947438e1b178a07941a98aeb01d604ac005812f247a06846cd804b030a05c2424c3c307a20c5c75e8ebb1c9a2d1473741558c52182430b854701d6002c28c83cb07860d941358a6b051e05544268ed88d1f2124332874911a622cc347484d9caa1dfe1808e7682ab0f7c1e183d1062e1db403e8bc50e92399c70e81e5041e2b34400888d109a1dfc20580030cfe012c0aa8d9f00ee2c625e2cf031cca3a1c70d8353229529ae1e183d1062e18a4313861b0c2e18241e5826d06ca03b4535854709d6123c0ba80b897832eec5e28eba97772f045dd4be78eda2f9a4ebc76d0ece275c61a4be7a296320c03e4b47968e37325f2c28f22952f5e64086cb19e52f563b6876b1a261b2c6484bc59d5e149c6ef4bc18a4614ac6f34bb78eda2eda575caeb1bae353c1818e44977f28643b6876b118a1bf45ed8cc90c7e32a2462c76d0ed61da44624bbb9dda14946f94bb797f245fc66c4a198ed61d9c01b8bed143218f46744bad8e2246942684b638c7618f46184b4b8ed21d9c5e38bc50df62efa5a4cc49178218fc6174a6b837629ac0584b4787860f4418b8dad1b9636c45a2c74916b527de4fb8ef8965f03a40dd812e961f03a40dd818095e70f7c8854a6f8eda1dac537918118f618ec63e4aeb9a9e0c041848dda959b3c0c8a28e8895973974038914b1cfd29be3b6876b17aa2f5c31c8bce94db456c1064a6b8c52002c527c3d70c2e0f44093802b0295291676c8eab0ece185c30488f71bc6151c2958c44947b2fc45f9863917cd28663b5876717da301a509c7490d1d1d763b587670eb9281e3b6876b187630e431c8c2c93ef37ac73f87492459275e67b868119e11d763ae89d70d961b2461049d78ece1dac3ae807d0d9a311247bc1bb017122c647588b091eb0f441e1831700e201f2471d191041d237e31c8bfa91bb0c0473d48db9a1e1bf468848a7914e1892462cd25180218fc67248bd8c52186c30b8455230a117242cc76900fa31d437d8c7681131c243818088905f) (q (ReplayFast.packedGroup 6 0x3a1c1a985831986330431d87d094b3185c304853f040a1db41ea83d107860c5c90983631092296414782a3165e2bac5e088e397da238a52cd21306c60d2c10286170c1214fc42483c307a20c5c30d848f14b23a24781830117cd296610283c307a20c5c76c87490eba01f43f388dd13ad07b60f381ec941f0fcc22b4a07a206204a477c34b2295237629188dc91c72bac5e08bfa91ab00c431648bd80624622426d109080d07b616f81ec8f9f3bec4718e7e8f5322343d4419b83c6066a3d9c52b081501c61ef83e11d5d00c601883d10c661ecc1ea862f109900c630d88ef0f66084c31880310c5218441ea83d104d209b403880ed001607dc1308011001a044a038c6090c3601c404588ef092e1ecc10986290c4e1db43b587690ece0f5c1e583c323ea29bc1b2871f168a1f3c00588bd11aa281c52c8a668f9f182430d8071011623bc24b87b3042a084c01880eb09be1f3c4eb48ef80e22d14038808b07860f54151826d04d2182430d84970f6600c431486270c2e18441e88a65163203b476c88ef02ea13a400581f7141e2d8a477c07107860f4418b808b07aa0a8c3d9876d0ed61d9c1eb861b11de2e5412980e514d12e561e183d1062e01c404583d5054623bc3d9876d0ed61d9c12b8b9514d329a453386cb19052e563d98629005a002a58cc3c300e2022c1ea82a304da484c72a4a6587aa2c643d947cf87ae022c8fa87cf1596386c0d18df294b32e540498a590c7229925cacba10c722e525d1c2951cc929a65d2809314d1299e5d1809314cd2d8e12b80110a2d1dde026877695971dac3b38acb224201f2565c6c90d9e321246ac3d70c360f54072800d01c51ece46a87b314df18c476647b391aa18cc304861b00e2022c24b8a6f11aa18cc30d8071011618c401883d70c2e0f541e8845508ba22f400880eb028e00fc3d980e294df2d144e548bd8c6618c445e48d580e2022c1ea83c305462352471c8e3159528f65c0809514a527de36d86d493971db451e89cb0c7e18ec66849cb8eda1dac67e863d19a5235676c803111aa27dc31792250eba29bc208913713963972537c62f00621d74208853b139630b477d49f791aa01c4045861b0c120f441e18317092e2d14477cc1d0ed61d9c61f86cb1875235672a829500e1200e36a884b03e722d446a417383c607ca0aac8b511dd00c6018863307aa18bc1e8884d00e2022c018863307860f54151826d0c4e1da43b389f700620f0c31983d1062e200c0aa807101160f54151826d069605cc28c862f0c520f5c30b83cb06ca29bc3ae8e651d0e452c57580e9223129be3b587670fce0a5472e8e651cce1d2401b8d010c762fda0aac071011600c431983c307aa0a8c13682690c5e18a431387690ece0f5c30d83d10796103c401825904be09fc0fb800b01c601045d4836502aa1c7a401c071011600c431983c307aa0a8c0b985190c5e0f4453782951396200c77c4a6f87a20f0c72e8e6514321b3c18b8a6e85a30f5c30483c3039a03a40e7417380e2022c018863307860f54151862f0c520f5c30d86170c120f44134826d05a22d8c12c825f04fe07dc071800b02e62f5c23d8bc282e70f5c30483c302e607325b1c2d100e2022c018863307860f54151862f16c610443f389cb1d992d8e1688071011600c431983c307aa0a8c3b687670fce2d8a168c031176e0b425ebc4110a86045c0204bb787aa18cc3178b1897530f5c30b83d101d2051a168c071011600c431983c307aa0a8c136862f0ece0b444eb8411176e397477c8295187e1d245d48efa976f2fe43b6876b176e2862168c071011618cc1e183d5054618bc1e8840f08260b4472e8ef9052a200e18b875c806318243b386270ed2200c0184bb7947a2fac50340318c12186c038808b176e125c318803104da084c5eb8bfd11be2f045ff80e9117a2efc50c867f17b92ffe5eb88df0062182430d80710116125c3b487670c2216745a28c21105d2f5e5db803104da085c30b86090a7e18442cc86090c3601c404584970ed61d9c46d8b451e0623b65eb8cf68063185c3048bb70a7e186c038808b092e18c43b6876907960f0c1b28bff17fa2f0407488bd22ca18a400586310eda1dac1348031042a28644e587e70d022fe44768a3c80630f541e88219025607dc018826097ff1db43b491650c2e182429f861b00e2022c24b8b4513ad2f0e5e18097013e28e24fbc9f70e3d272e3b589ca97d71a044764a3d8eda1dac51e4bb780e2022c1e183d50546182430d84970ed21d9c3088bb710922fd420e88df090a0a5461f8c3d0df6166461b4bb780e2022c1e183d5054609b41b18bb724262faa5fac08b07860f5415186090c36125c30b853f109212144eb4bdd977e1dac3b48bf50dfa2f7431d8cb291bf3af446f8f02883b10747324bfd9d663be42918ee4976f189c3b487670e3e0d8c2bb92131c9a2edc7324beb890a39325e1c76d0ece30d45b1cc410cfe31124e5c9cb16c62f0c31c8bbc883b39342918e5885a31dac20e82d0976f457472c4b45890a3aaa46fc5231de110763b58bb722fe237a038cdbd00e218cc314829f04d21074600800a90071c841b186110b361c7a20ec071053e10743b386270ed21c841b183d70c120f0c5a280eb1006072c05c4b458ece189c3b4841d0e3e1c844fbc36302a91fee0f382d48fdf0f7c203441d80e2) (ReplayFast.packedGroup 6 0x1f6645a87d88f7722d43dd47a191a61e823cec8eb0f39224e47588aa8f2b23ac3ca489191d2231a447c8e91151189645286248c03226c3004881912a180243fc8930c0120d644886009067223c300455f9102157a3cec87f0abd0ee641a83b88f0720cc1dc404f8f3a013a001c783000513361f084cc89a30f84268484987c645320dbc1d3036d03460ec80d0908f079c89442d383ce0b4a106c1e5041908260f2820884170794105440b87be102a0dcc1d303711eae25587aa8f5f01dc3d746a78bca1a9a3c6c7670f19129e3b484a6906f1dac8e2478f83c21e3a28ec1e10a3905ae0ef816a87fb005c1fe433183b20cc2418c765163920b6007922e904b078c9014805867a47ea3f3c4b923c91f3e009919e81cf078407340e183c2038206fc1e101bd03960f080e487f70f8c1fd40e383c2038a0ccc1dd0331065e0ee8196833b07740ce41cf83b6073a0e5c1db03951a6e3b6869a87ff0f8c1ff44e787ce139a272c3e709c9138e1f384e287f30f8c1fc441b87ca106a20bc3e5082d10661f2841889d30f9c27444eb87ce13aa0a5c1df029505160ef8144828f077c0a346f58ed61bd23adc7670eb51bce3b586f28de31dac37846ef8ed61bba376c76b0dd907260ed81c8839b076c0e647598ece1d623abc7670ead1d563b387548e8b1da43a2445b83c2116a0dac3e3036906c60ef81b0846b08d41dc883111c220123dac3b90c02474c41b4787905a0ee237cc3b9107220da24cc1bb0165124e06a8082883b07948a843d78c4a43fc459420f8932181c2494071852a12143bb406d80da0f9c01888df07a20f0c038831900da0f9c075800b041e00c43b6876b0cb6107432e407180e200c410e806d07ce0f5c005820f0eda1dac32d841d941e4802203c66514250f5e304861b0df2125c036861701d6151c53788ec80e301c442441ed87be1f9a038c61b0c12123c1078071168e2d14770866507860f4418b83df03da1464205884711d6227c76c87670e921ed20f6c0310f9e39945d1918880e3186c304848f00da0f9c30b861107a20f0c18b81ed0b3e305403841ed87860f4418b861b0c12123c03683e70c2e07b4076807180e20f0c1e88317165e2b320f6ce7707860f4418b83cb06ca3b647708e5506022162038c547149e002a036ceab041e20945ba86170c1214fc20e86f700e200c43b6876b0c361844247806d14de0f5c2cd83630f0e09b4135826f0cb6197420f822104221f3c7438efd1c7a07b420388bfa2061fc21ebc825083a1bdc0368a6f0c361824247820f0c2e14fc018876d0ed61da43b383d707861c8c1b181cd14b2197467f88bf042229144eb48bf87ae185c1e8814b0259209630b86090a7e186c1e883c3062e20947378ebb1c9a0c0403e848f0f9e458433f86c917a9209620e83c307a20c5c30b86090a7e1bdc038820f00621db43b583d51caa0794412836304da0a8c32d865d165e107c1108bc115d606ba20ec41d1d551f9e0f281ae85ab079c17a82d4883b107477086110c12166430b853f0fcd22f62578601112a230445f8b1c883b1be41078b4717ea121420e82951179283e30d86172442283a37cc61b0c120f2c1e1848f0df208dc53483648df33b841e183d1062e395437c8ed8972b0d2c532c26f04d5083e1078eaa93970a7c05c48e383ce45623bfc48522b9083e3bf8031041e0f9c77088df8d4218b2107c20f0efe395430d8609091e1da43b386170a7e01b453788df11c60d8c390872304da18ac2bb88ed0c2e182429f861b07a20f0c18c821101d2002c5328bfd13961154565c01108b929961ef876d0ed633cc6788bef0c7644f477248e39db21dfc30d8609091e083c72a806d14de237c3b387690c22166c39186170a7e238c3b6876922ca275a52cc6090c2e14fc1e883c3063223b63e78ed891bf185c304853f0eda1dac7818efb11be1f3c67989d719e218ec1088bee80db186c304848f00621da43b383d70c220f541e883c3053e237405c80b514d2086c18c811f0b363b8438f82690c5601b23e7cacb0ed61d9c476477f8dee18245ca861b091e29641f3820f1caa2994537877f182a1f3a532c03107a20f0c14f88dd0172299408f8318972b083c52c861b0c12123c72a86f707960f0c1b28a6914de03b43e7cecd07ce302c3b587670c36185c01b8d010c7618e45fb87cf19ad2d8e0cf8b19850e09aa537cb451b7929a601883d10786237446d831894cf098401680b094cb00c41eb861b07aa0a7c05a8265043601b6005806d005a039a52cc6170c1214fc37b820f0c22166472a87e78fce291676c88e38a463b1246dc29f11ed1f9e30d8609091e1bdc1e583c317e6236c5a287e706ca36f476c829f0e92291246ec29f043d20be1b1826c904b21cc7704807854609a23bcc6650e921de23f4c63d17b51f3e910845c8eff201c04487690ece20ba107c20f226e3b8476c820507860f4418b86f98e921dfc03e420f8c2e182429f820503ca1da41ea83d10786296418b86f9029a09b414782a301162cbc5758bc100fa083c6398c9510020e5437e836d111a0d543e3882511f21fa43e78ebb1a62377c3a781b702211f3e1028aeb07860f4418b86170c1214fc5e0876d11c51be610286170c1214fc0388873109209b414787cf1dc2182430888730b3a08141e183d1062e1db43b586f911b6216446e8e1b1dda))) (q (ReplayFast.packedGroup 6 0x2d2c20d8b5b09aa14425adc3d507a20ff48df91d8969737f4036818f00621d7410d83d507a210fc6f14a6b8d3a3a8c3a48e9e90e70a1c0d9475d8ed61d9c3ae8c4d006e380403683d507a229ac74f818f10e63be2535c76b0ece1d7462680371c0201b41ea83d1103a063c47a88738c7618e45e38d171865207672483d107860c5c5ad8e6a8ebb1d7472a882f10e51d761e883c3062e3804036876d0ed61da440e875d0a3214ec60f8c251846309c33f8a6b183a3a8c206818f1916306a3aec06d1c021da43b6866f07ca00c4308860907aa0f443ae841b1d3e3c0c732843f07e6063c6b4825f1df208ac646859f1695307e6058e671e060c047444a6b9c0a0f843b686110c121d2437d8e8703ce16642688a6b188d2076700881c94d745b46fc481d8eda1dac3b486170c122bac6128c2714d61d243ae8ea30a86135440e8ddf183d29ae5758f031d0e29ac7324c8b8c723bea60fcc8b0d02307a527c049149d381677687491de138061f48dfd8ed21db4337861b0c2244ac23c4df98cf218926fad157099d37ce0f78def8fe243f41064deb850e11e26f4cbe31bcf224c3234de3a2c609826efc6a51dfd376e11e821a9baf2f643f74dd3884a487a6e6c33b0de5372e30686050ada159c8f64dc78b76167a6e1c01707f536f61d681cc9b7300f41a1814a9b6b142421d801523b136ce6d98db50c3d36c607584e69b5b1a842cb80ed09d1190e36d86429b5302e40598da3857a039a6cfd16d09a12dd61478b749b37148c2054d97826201126cac23f1a0a08741008335074e0c626c8c5f1091d35f66f58de907b135e634586d69ae713b42bb84e89adf0bd410e4d65860208326b0c3090419357628c8d5389da139a6a7c59701da332a6a1c3c7079a0bb269fc38705d934ee18187fa9a6311ec9034d2b87ce4812694c1cb0171349e1c182b907b134966c88d8f07b1348e7078e0d07b1347e36d86469a3b0c041044d1b89de1aba68cc30121ed345e21f825e9a2b0b5c1004d138602344610682211a19343e0f987fe9a1b32f41004d058c623412685cba921ed32962938ca49a13148c2044d07896a1062682c23f0435340e19e825e9a030944172820099ff12f43c74cfd899a33ee20f8519083533e628c840a99ef18bc20c4c7b88a631ea679c53b240e106c2598cf299eb21041f74cf38836332c2228cda99e31a8427484e70a62336a677c7250e420eac3c64ced86062b32675c33b0de12f0690a81ee863f13a427180050a322f0218dc31f077a0c6a674c28f21f5339e115820c99cb141c1ff4437886e215c4404cdf999e13a266dc58d0b26187a66bc01507f533568998c7c99a7141c668c4e7199f00141ff4ccb8d4213aa664c247043532fe3188cbe998f38c41f54cbf848e0c4410e4cbd85ae43da65dd1250ff532de3a386d68487090c10d4cb582f607740c9861e996713cc2664cb18de21972654c303187932961848110994313b464dc011087e476264ac43908313246317843d0831320e25b848e98fb089c0f74c7b8022476263bc4b107f531263178c4898e70c2487d4c71a38e0442637c7eb077131b62bb8b0e916b07cc45a4c5591c2235a627c7eb104d312e4338880989310f420d4bb997721022622c65f0cb60d14621c5650de131061a58178987f0f8c3164c3d85be43da61dc41f09da476261cc6d50c7e08325f9c41f17e6476261bc2d7040530d62128408986310a42044c2d85ea3086110821c98271b6c3564c0991c21892603c3fb07fe107c2768c0188122ffe6c084cc97fb04cc5fdc10f0f8a461a5fcd10f17ef206487b4bf5837602c25f9c4ed09992fbe10f821b037e0d8619b831886b70d6c1b04bed85ca08ec1004beba1ee03d42664be785c243da5eec4bd01c90d861b083d88b9b17341c6819e97b71ab45ebc891102111ce23983fe97ab206c87b4bc385ae0b4a5e0d1d9176f107c2044bada1ee13b45d4c2d70d852e962138408974713c48264ba1846207ba5bac2f5043d2d1e28c847b23ed2d16110821a963b45b43fa4acd85ba284a537c4f305c229a6266915721ed1cee34e873b0e49296627888c6949f02f488e87a100cd291616f8a13a1ee283e89a817293af0f8c8f5490591a21b5247cc4ef099923b600b83fe91d71b6c27986ac91d30f8400148e1a2da1332469c017040523268818408918f13348bc83ee91830f9464648bb887e010245ac6d709a21d1c2bb872691670b340b9478587c21e12455c3e1175922a63b08c54914b16b490d489f87ce477a3c8c0110f210a963b082a491371d8c45d48998ed647f2446c33d237121a619b915290731dac72043ef87ba0fba373c7630dcd1b963b186e4832307540c847518ebe1d42065c1d901950fb61ee83ec87d70f741f546e38ec61b8a398c7610e6107be0f181ee880b0f7c202440987be10220f8c1e303e1034e0ec80d2819f076406746938eca1a4a09dc1d702751cce3b087328e6f1d8439b472f8ec21cba39ac7610e69013e41c804e905320e4414482b913221a23f5c8990fd5000e4158002903720ac40d47c990561f223dfc82b0f7d1e6e415879a8abf22342af47db911a1f6a3e3c88d0f8d1ef644687bc8f4722343d14799911a1e62433c8c110cd217e460885e901f2304407487d91c221f243cc8e110f1221647c888490bb23e442e4883920a220a44ac8b51191) (q (ReplayFast.packedGroup 6 0x390c56187cf1cf635fc6a58909017a39bc6d749099cfe079c0f28e43158639ec6a5861903c2076c0ee861303be243c485890901e604cc4928dd901d2002c094817b002e030273fc1e703ca390c5618e7b1a9607740f087cf1afe37fc0c28e77121e02f46d74e7b83c2077c007823d007d39de0f081db1cdf0a7c0584e6b88c20fba733c52523193356113820b19aa1fe2732c2871afd2b0e0f381e31c412a2e0f081db03be2b0c5108095151506be1ef81ae9cc3005c1c38667094e0ffa72ec6710ce60e1c72cc5c90e89395625a82bf0d3539368cd88ac9c9318cc20c4e458cee39063388e3f89761a6a311c6230c421dca71ec5ef039138e6088840b1c6b1f244274e2d8a321e7e09882f50255019e03380270f2a1e7a712c0e71c3b0af41344e1b8aca1bca70bc56109a6150a41cc3451071384e8e682729c1f17b41d5c3ab0eb1382e2b983470295381616580e6855708ac32382ab041938062b18571025537f62b981469beb18b4325869a99af11d466b4de984d20e841354de38b7a170c2744d278f4a471c0538b47022100c60188d2699e700c46794cb5806232d2678c03119e1336e0188cda86b700c41ad4555806215520d6c0310359377e01891e29ad300c48f4488d80622232690c03123dd187e01891d487b300c430f42f180620f62177c2f1078a0bba68bc69b057e345613d826899f700c4134821b043e09ec19b83d899c738c41f64ce18d9e1342666c34b04d9286650c8bb2965b054c5964caf8092443a656c841119532ae35784cf193f45b44654c9d963a133a64cc81b05a5322e1f6921503e131ae110820098bb0f748884c4d8bc20e748f84a7995c2040c53c4a7395aa04145394b5996662e6c0a88cae96af03b42cb817a95a32b445ac815916ad309e269859a983703540204c1586c609aa3f1c78b0fc5302e110864694db07945364c058456082a5e6c00d1a5506be0f2852b061206ba5e0cb4d17a604145494bbf85fe43da5c9c3dd114d2d0e1a58cba943333140a88b42933b013460d48d58a7613aa249c00d092514a6294843487af0f5c203407d89de0fb201bc07d006d231689c88aba24a43da3f4c99d1bd11db642083ec8ed72f041f64769851e09a2368c1a1051e02e230dc1e522b64552308c74911550f56899817287a31bec5c943cb84fe004c0ff427186ee1ed20c7c00f047a0112044c00f11a901b60ea837500c2473a01bc7490da100c63b687690c36184401b8089083e063c76680311dc219bc338828704c611e41ea8a19118a2efc37e87e8806301b41f280310c5a3b6473b91631c5a063c76680890ed60f441e5869d0d423b4417582710db60b7c1ea8c6b17992bae114820a918b107c3b58769118a18f431c8c0491ab08f40ff418f8112107c018876d0ed6196a044cdfd0112063c036476785c607c2044c0891d9918268bc84cc87ab458c03680370062186c30483d507a20964130829f087e1d9a42ccdf505a51d9e24a84188bbb08a40f783c3a32e082a155d193115d046640d8846811304640448ee100620aac76282d187ce237a155c4c704e3186c30886092402177423c859b02430d8c58c411981123b8476c876d0ed61da41e883cb07c619c4337826f11aa3b4436d81210556053473b806d22c60bac7168a4505be0c0c62e811907e606ca089c2211a290226613861b0c2201b40448121163206cc08983f3240106ce1f2800a824300dc3b6876922c9022601b876d0ed2459437b8c1500da18dc01b8b19243a048460581b304e20222090c06d00620f441e182d1053e02bc18b91f710b2048457542718ece05f406682711c2d02263b587671a4202246664c4783ce2282613c06d006e1db43b48c470ce2098c6134c4787ca1bdc01b80310eda1da430886090c5a19c41318c470b32137420d4c2781121da43b38c26988f1da43b38ca719c61bf46704c27995a1bec6554c2583c61fb2611cbff0815307e36d86d09837068c0534bc7833e05ea5add21502e529ae110826f03dd235634e88d48bbb00dc3b6876922ca177250ac1550e2123d6332911090e70a54105483b809a443a40eccfb07d900de03683e5006e2352405c28704d1045e08b816a8fdb20ec1f64617805e039a119ca551069081e0bc806b016101f60f99138806f01b403e818f0ed21db401880370436087c33883e507aa0f441408261087e004420d880b046501f601880370436088410f82f50fda38043b687690ce209bc1408e2504da07bc1a587f31cd6449416f90f8806f1db43b486710cde186c3088deb0eda01b40c787ed0c2e1dac1e883c3062e00dc3408ed91cee395476683010db6327201bc3d107860c5c01b88f500fa19f476c80310ed61d9c36d8a15142e44e45f181f311261b4428c841b083e191c1038e548fdb380476887ed10e629ac40e8e9e90e701b476887ed244a1a7c34e86170eda1da43378475036618443048599183e21ca5a5c28104b121ce340876d0ed2327c64c86fb1dc11fb6700806d10e6063c3f648738eda1da43388a6b10e51fb6018806d0436087c3b687690ce219bc3b58b5b07860f443f683188ebb079445046178ed21db43378dfd00da063c018875d0436087c338876b07a20f0c30b831916962d6e21f83f123ae1b1a5a5c18f0fdb0f94018841b16b6048c3f646179bfa01b40c780310eba086c1f286170c22) (ReplayFast.packedGroup 6 0x35fa62dc22103c2076c0ef8c5b143e2a148fe9201851e024c0588d6ca3fb36146c183cf07920f4c1e091fd1a72003c6bb820910021fe4420913307da03dc0f851fd8052463c1044c5b844236146c180050c320f3c0ed83c90c260f4c1e081df01e603c46458d77001e07e469c8c5b0266143c6b881290a3214ec0f68d86a3f7006c6c28d83079e07840ee83d303be28ac53b801d15de47d414791f905ea084412b8d7b03f20824582880101ea1db28fcc1df03ba29dc0ed8ad9000a049c58981031ae147d60ee81db15b207848fa8a2a9b0b00141e781e103b607741e981df002e004400a8d391b0a28ac56c8a77026600746b88aef024e095c10891f5816247e457e4d858022005469c91f5044236128fac011002a34e400b8005079e07840ed83c907a6077c8fa813301e235c409382e914962dac5e58257042202c460b91f9812635b28fac011002a34e400b8909079e07840ed83d303be251450f8a95150a095c01487950ee602347378d6c9b0b005400b8d8523ea0f041e983cf079235dc0ef82e91afe0b7455151f5879e07841e480f1003a0ba45254d85879e0f240ef8d8497d30f3c0ee83c907a60f040ef8be9002e00546bb82571a7235ec1138aef1b0b2a5407882e917952fa60028619079e076c0ee83c90c260f4c1e081df1b0a391c6a680131c46095c1138aef16a22a540a7813301e6380c6ee8be902f603040944d51885e10946a851f1848a011c8f7c3390439458e25b9162a3d30cf419a821ca3cf0f74887518d885e1b6c1f6918d0c8d4796009828d0405309e2dd85e3184d478e2c184d0a3bf06ec58780e923af05e48eac5c1033d474e2248418947319741a086b105d9288651c81031441473e1f284b5091d1526199855d0276491406845458a9218142a251c5866e0aec108825ea38317d40e751bf87ba42f28dcc1c70746073429c85e909d5469e2c184cea34b15a42b0841aa33f18cc2d0859f0bca14dc8fb519d8c06183c24a428b85160a24178519589de46462669179a2f20fb2253c387094d463642088aca2930f9420691491b86170c1fe5189a24e341c34d517b857e39548938e48a2ef449c34d84c3008544de2b286ec9f771e4c0134fb18626087a7bdc52509993dd627d83ed01fa3cf63df88429e0b13040724ee5847a003c3188d050402022474cc21d074e0cd401842139d32084c8b0418f801e063c19f82008a3b09fc135418f807e14740c749e588be106a4b4cfb3123f121484e4913876217d40e6490b896e039a109c9691d32242489b8297053a0a7c131890b05e2084c1bd821103f9242e4b48e990476242c04483cb01bd242e74c89691f6208ec485800f007d242e74c896904760f2c7728e9921263a644b48fb10476079c00b81fd066a0d04172821d0c6611644898f391ef6242c7db491383ce247c4f28f331e623cf479d8425122527960f3890b13c9247e0f38f051eea3dfc48f8f7c9f6308ec19f81fc93cb3ec47dd8fb9123f10a4489c6db13c9242e05e890b123e008c4894ee592d23a64484823f0c623b9432e917b230244ac8bb8268a2570a5c131912aa30309ac136827d04ee45fe14e82f09dcb3a644b489091dca0a04895517b8c6208fc19d821ca2ef098c682512b847e09a4135911703fa0a7419a912aa21309fc884516f896a345a8b5c2810ce54596007825322e14426134826b1bd244228b1c2bd015a038a8b0c28104d5457615f8670a2b715bc2b583fc95870e9c5614efd875e3bf28acc0172251454e4418586875717c41d551518bc60f642b1856107f945260d685eb07fa15841ec4ebd8bc63af289fc2810ced44f62f78dbca26f3a64897c28104d144b66f482a2a213004c13f83cb13d64424101512b86f60bc2894c26b04d207fc101909306f644a2884c37b221144a61d0910985760bc2882c5cb033d440641e83eca1ff171c0cf509384060cf40ff4fa1899e3d6664f8c129e1b10bc1f549eb84fe004c1e5833d0405084e109896983ce079483842139d3209f48848e99220a084c46e911713d63a6413e912321fe005c009847b078e079c135837f06ae0e048808e491eb225a4894891f090a424c799842f214125a60f38fb71f423c347d88429030a25a2894c0bd090a3cca7accf75090a3d62880d1270ce1084e1099100a20b09f488281fca24f12fc34d5123801e08f488c51218b860f6288cc1ff0706080288bc23f222b18c410e49eb9d32079c0f2827d22160dec1c081fd0cee19c4230837d13d608fc838510b84fa09aa884c203220b0dec135510184fa09a287fc3c701be039400984bd04060e1404349eb9caa345c25d89eaa09b1e6c4214f03850e020a77fc4b109293bf62f8875a9df7091410c4ef98c66087a77ac13300513bc636d8e4d0c8d36e62b88db89ddb10941f6437d84da0df41344ee5852e0b141344ee18be21d6276cc35702f20e261c4826a9c6b38d40874ed18492086a766c39f06313b163a486d69d7b158c2aa4b6386c61c8c135817d07162d8a75dc4790ce53ade1428eb386b209aa74fc63304360cdc136839f1d3e09b2757c3a9024a3aae2f781ce9d470ea42f9820f092a073c31984b3024a106a74fc2691d3b0b041be82f09d33078c0f3903e9d1b13ec1f64e89847e3a1e31886609cff0864561c39f04d9249613b8268921f0d74178490983ce07940ee81db03c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2e0ed81df150e041c5ce46118cca1842387c52505fe29ba35ec665227113de0f081db013202740478a3686e307840ed80b2860b356c2148ee284af205c3f7422f8c32078430e81df007e011c00884548423107c02040c1818207840ed81dd0aee3b046dd8049009a362c70487cf16ae03b47148edd02f20d2c73986651a66074412b84610422003400a8d571d220b7416981f91032204440a88412266468c1f783eb03e21c44387855309ee10ac117822d0e9a1d2c138421183c20774108807e84af07840ee8085042309bc104c2dd03f3283c16940c183c2076c05980b10c16187473b80c1091d053e16e82d281830a3c0ed81dd1d8239440f58de1029e362c0258e0901da05e41a580c0829f07ac1e781e103ba0f4c0ef87cf029e003401f8041089209620f5c1db03be03ac44e414f9bc207840ee87cf1c5239441e783d30782077c6ab8257044e0c5473982ff02662a4a060d2091ce501ee30c81e103b6077430981df000a36140fc8013001a01ec5158a1f146a03cc0788a5b1496145c35d86bd0d46298453183330aba0de42dc814f018205ec52f81530322380c6a28df70fc248048e882310dcd053e0f081db146a077c50f81dd14560f3c1e483d3078204a452e81051ba235046ee9201044208c41138d7d1d0e3752065c5e1073a06da03dc1f9001a361430c860b03c2076c30e861303be032c5428209011a01ec5f48e6f1b6501ee0ef81db01962a140ee8a771b0a07e4104814f011a004c00283cf079201ec6fb8da702f628843b68dd103b607740bd81df150a0f3c1e080c1157e04245578e77062901ee06581f9001a004c03d81eb07da210c3df80fd05ba352a0f5c1df03ba084453b407b83be076c0658a8503ba29dc6c281f90412053c0468013079e0f2418283ed107a210c3ca87bf005203f4159837103d62a6403d8abb0b6e12a40c887e3019d08461e783c9060908260028013001a08240ef81dd14ee2514484821101ee338a108c3cf0792077c1084a958c32182c31985468413077c4a289091a9a388c104834b221e20643b787930052088411382311c8e3a5c318821d05ea39a416e90f89443077c0ee8a77079e076c1e4812901821db655e830581ee08461748aa28413077c0ed8a8503ba29dc0bc8ab702a2380a065c1f9001a004c6c280050412032c6a681331bba084418282dd1cd10c160ef81db024e0bd448483cf079239a417489b717f1084600281df03b6032c6c281f9001a35340998ddd024e007400982090c32182c1e781e1079218743098be91cd20ba416e8b6b1796023410880b11b65032e00281f90026003410481db03be288400e876d01e603c41f6883d21fa032c6a0812705ea2a54577830521f63522065c1f9000a004c00682090eda03c4510801d0196352454a830583c2076c56083cf03b60f2418240cb8eda00140fc8013001a082407880f307da210c3fb817306ea20f487e8a210566007419783cf03b60f2454a8aef01960c1604682e916d5032e69681d101960e5c1dc830521f52bbe0f081db051e023c0588d3c8edb00140fc8013001a288400e8209079e07741e4876d1a952b067378d3c952b0f7448481e103ba000c3b78cc7108644cc23083ed010a03d4137817294430f741048909079e076c0ee83d303be48049028ad915de095c1308631144208440938b1302061dbc04688dd1b4128860ee81db15b208241e781e1079202c457e80931b5e1db617482dd160908261e781e103b607741e981df1a8e04cc00e8dd1024e082456c8aef04ae0844058876d15f908260ef81db1a8e04cc6e88127003a0f3c0f083d301e208245e58b6b04ae08440588c170edb024c6d34209879e0f2417441f99b0a0f3c0f081db03ba0f241e983c11b062b041048a3515b232ec5a880f124022dac0fc8d7684132b046c28d8307ba001448483cf03c2076c0ee83c907a60f04104834b152a05e451591fb1aea32ec69c815b001e480c3b74209958236146c181e103ba08245158a2101e635fc880876d103108265608d851b060f3c1e483d3078247f465d91f51af6316c8fc91fb05ea34e4104800f0ff2480e9028d76a3eb2b0465d8d851b060f3c0f083c907a60f040ef92031a7239ec0238d77240247d410891f8a4072b046c28d8307ba24248fd8a21241a480c40c477d8efa1fea906d1011afd481688d913307da03d40f8510181e243e265dc1e103be088400e80471a712b060ef81dd14ee076c5428a9514422abc6bf8ac10aee00141e783c1063204a428c88e31b1e14ec6c384091976212a54ac00503b607741a5815102f235d2510cc5b000a186430581e103b6077c17a81271ae22a541108047043a34e43198d990a8e361c2958a21003a2afa54ac00503be076c17a81271ae22a5462d8d851b06481411e81f91a7204cc0148aa30f2a03dc8805205800a077c0ed82f5024e35c462d8d851b060f7448483cf03c20f241e983c11aee480450f8a851582042455f80c1157a03dc0f887f52407443c0468e771ad9480607980f119152a560ed81df16a2040c54a51fd83c2076c90040c18c32184c0604ac183be076c542800503ba05ec56081531ae9316e62d81e103be011c69c8d7b23fa29445e7c3cf07820c5a528c1e103be2f3c557801d14a147f600281db03be47f262dcd7b000a076c0ef8c5b23fb0bd40938d7105fe) (q (ReplayFast.packedGroup 6 0x1d12067c1db2402061c0a88e2303ba033c193833306562dfc5a08b7323ea03340c687231bba297c3998b3e831b18641d940cf83c2076c900818702a228ec1b58e2303a247841dc8f010356033c8fc9201030e05440ed818d17310cc632b869a831b022c0ed9201030e054430581dd0c3a0f042438b9f092e10345d585db2421033e0e8818706d647840d586f912021e0c3c581e103b648040a88a3b0c1607741e0818d019e17dc02d805d15a22d643368a190e6a1bdc5da41ab83c2076c900818702a228ec1b581dd095212bc5ac8b3f0cd62b4402d8e12830f48040f081db03a2077430e83d303be2e2c55c8a57030e35ac909889916821d8c2ae833117d247ec066839d03563044660418d8f061ed43c5818d019d0cc60ef8ab911322d042ae87632426061c0f08a5703b62e2c4ed920103a207741e4861322a2330419882b7095e06ac662839d034e06941cd83990e8a03342a48c2b16221c4c00d801d003e2f7c6538651238945460ed8b8b2402182c0ee83c122a20e74908c75b019945460ef8ab911322d042ae92131ad6061c0f08a5703a218741e98c11982234d631b869a997316e439b4c118ec622a43738cc511ce19a437c82af182122669098d6b030e078452b81df1572480430c83cf03a2454465c8d350dea18dc1488cc11132194c5ef8047003a358a65cd20122a2484c6b5818703c2295c0ef8ab903b62e2c0e881dd17d247ec066875f2422330415b81ab0df217ec2ab890119721cdc35b8cc4a423076c0ee920117d247ec90880cca427077c55c833306562d0462c92130d7603cc65c521383be2ae41998b41064e2c4430c8cea9ad70f2435181df15720f3c07882ed18b1061e0c3920099871cdc254823285230adc2578290975f07740f08a2d164e480415782b715ee19a459f4b558cce2e42567c4a900ba20d442e846690ab03cc5c4472fa4022b3c53a8be90d46076c0ee91fb019a1cbc35b86b9164a03d4581472f83ba07845148a750c320f3c0ef8b2d172216ac39788fd10aa1bcc31b8831165219543298d6b15d92b3e5f486a3240218641e781e103b607740ef815902be289453891fb019a1c245aa8ae906da1cc447e88550de618dc4188ae50caa194c6b58ace96ab076c0ef81dd14e21adc35c8adf01ea2b4a59fc1db03ba2cfc0a88bae94bf076c0ee92010c160f043ac80cd0c320f3c3798e2303c2077c32a8653008e2d54661801d0046297a5aac1db03ba2bc40a88b54a42318641e786f303c2295c0ef8ab90caa194c5ef8d6b808e0074661cd6b0e92359a5a0d2011682330a50cd20103b6077450c4c578c320f3c1e4861301e603c4176851118ad483e8a1820c84cf0a041334c75a28e1edc3b74b7782a22c2a5a0c1db03ba2d02588d20103b6077463a8b7702a62c42906c8910d5d48260ed81df000a04a2901c891119d20a64148900a403076c0ee817d1c111f7644187dc80f7115c03d51fd8b561c0c2c54d45807e35128fdc60b07821d625dac75907a30f4438186fd17690f461e88b8a9d0f306474341ab835612bc15b91f983121ed20d5c2b703550cc615b833306f247e40d5c1ab03520ee41cb8330a3f30de42dc84af056e157419987b50c02069c60c8330a2a3076c5c581dd073a44068fa80cc9e030e5c8804e618c32076c197832b16aa2dcc35d88388e9f18641e781db12021bc435186b722a11cce0ed81dd02a247d406681e1147612bc1b5861903a20ecc6758e6117661c8c3518f010e6623fc3a78896a3eb182c1e0875aa2a31ccc5d95101803e12b4743c18501a539a635d8b36976307840ed8a33056e2e32595c1db03ba2e3c0a98b2a965b076c0ee8b2c94eb076c0ee81df14ea054c5414331830a0cc25a0cb4102a22ec2730c1510b722eca711c1db03ba077c546815114f5380e081832718de06e26eec1db03ba1c2437e8a189723076c0ee86fb165b2cb45c84db38a4632ca6c2c2490c62360e10e80450cc20ce46fe4d7f8b8247ca6bdc41923ee107c28c9190974713cc5d149e5989e27920b2c7d702c92ee61ef8425177135de19f8d6d8ada052a69cc29f0435049609285ef039534ce1a086bb0de934b616180e699c701340014cbb8a12142c1ec4c5b83ca000a627c41b096647da60bc1450ace15b42714be98d3a1ce43924bcb91261fc25b5c4b50d352d463398e610ced2c4e1f38c86960b461c3dd912515fb03fc577c15905a52b0621f841a957f00149074abd8bea1d6255dc4ef18252ade2de83fd09724542557c2a105320bc2239c01508e509d6302860723ee09d420b416f850e2c641f18475002a05bc0434aa385ba2a660b98a87972a0b4a542c34b04d529de21d91d894c713fc8ec4a5b89e2133a1fec3e307f928ae3dd87f28f1b1a7439c87250e420ebc3c648a387c2228a0dbc39306aa313c0db40c18aee077c1e0861303ba076c0f083cf0c160304263859b0b32296c73783631ce620bc0bc828f01d20c546f08a2b1ca1298600a84750101197e317843d0cbd2976002808094b7030426386130c1616642cd8c15050e292e6dd80491b151dd63ba886c946f0a3c2034a2b85fe43ec40087ff22da449426884cf21ee03dc5394a21879e076c1e081df062e049a50fca1f009201346ba4a1f9ada012c6d2489da1f61fec40ac28f19991f8e02387e18082003c12c476d86960b4a3a6c52711c5) (ReplayFast.packedGroup 6 0x22f430081870c6e1be4130837303ea2c0a0d4c1e103ba033c90083b302a628a40ae8a750792184c0d485ab0b52169c2bd8b2d164a1d141cb801d06162bb21cbd201019e06a41d9815303ba16a459085a7164a078451480d3165206341cb808b012a06e4591430b83ba2c844b3896503c228a4484801f06162c7c663865107e21a8474a439783c2077451484af056e186430980d1072e230c41886390a2e0fc458f430b83c2077451486190c3a006c00f91b5163d06a60f081dd019e48041d981531452034c59484af056e25942eb815d031a29d4199855d0ec624240e885b1117a20cc300889715da18dc91f8c19030e0ee41b781a9034e2bec33e9110835306a406841a783ba033c900815312ca05740c68a75066624241e783d30036097c8e2910f040a2c4440c810305a60c2a0c3c18d2402033c53a855d03c207741d981531452034c59484af0ec6175c0e88601183222f431b83330b622bb415b81a707360e640688afb1622006c8e240d383ba033c90083b302a6175c0c68a750aba1d8c30581db03a20f042da85db15da17843008881112e306442f88ff08d22bd40698b210cce17dc0c38b2c88d316d40ee83cf079219a4596889b244e2c0a069c1e103ba28a430c861d055e017c06984690036007c1f48b1f0cae117a2fbc5b503ba19ac3338af90e6a2cb22f0c0cf24020ecc0a981dd0bb62bb40f08a29095a2c7c32b81aa8bb7480406781530b6a07840ee8a290bae063453a83330aba1d8c30581db03a20f042d884a91642199c59685db030f1bdc37d81868bb7054c0ee81e11452074453a85d70b6a16c42548b210cce2cb43358af9003a0acc1db8735034a23ec3e6813a8b6b07742d585a9165a199c59045b1803a0acc2a4c1a90c02306406843b783c2077451481d10bfa12a4590866b0cce2be459686f912021cd21d9d201019e29d430c81e103b607743098a3315ae47d406683b7076612a42578b87171a19ac3338ad10e46016c6ce80f308ea145c5c443b7a402033c0ed81dd019a0ecc2ea8ad70b5a063453a855d0ec607441e48613112e23fc1528b2d0e8a1c9c3508c5687670f2430986f70e8a2e42195c1db03c228cc0e886370cae0caa1b3c01f095a0cc67438600865722f45c641ab8c3a0f4c34d418d819e48040c6815303b605645c781df150606ac0798b890d7603c45b441aba402033c0c6815903b6054c5c78619079e1bc20c6c0cf240206340ed81dd1656057c573418d819e18641e7872f0de1033e9008619079e07840ee80cf164e28b40c682b3056e2bc459f81ab1682195437941ab819e063490081dd164e078451682b7167e0cac1598af105522bfc1db81db15c6077c53d83c10aba06ac09d8101020621a458b41ab819e06345d78a1903ba078451682af15ee480459382b7167e19ac59985b5076a1f2c52a81ab0e6906a60d181a9246a04ea195c1dd03c228b41598af103be29ec30e83d3003e0cc4598418d83b6077406785f7031906e6305861d092906360ee80cf164e48040ed8ae302b625cc484818d0dee47ec0668707222106360ee80cf164e48040ed8ae302b6077c53d81e1145a25cc484818d00360074578910f0fea06e41b4836715ee07bc585880503ea08dc6d341b983be07740678a7b0b620784516818d003a2bc400f8b3107662d041998763164e48040ed8ae31212056c4b9910f00360e4c4ba8619079e074430e83d307721e043f591d10a9206e4389865108ba1e2412f41b983ba033c59381db15c60e4c0ef8a7b24020f3c0e883c1019a17840dc8e0302020caa2a4c1df03ba033c53d8af116620ecc5a083330aba22b40ed8973240224241e486130e8a1a8c8fd86e7019a0f466fc86448767077c0ee80cf14f6186441c86b90d6e2c2c07a8b36831b16c41e881dd019e2c9c0ed8ae3072607845168619079e074406883970a922d04378818d07662fa45858d3706ce0ee22a4c1dd03c2033c51683d103b62b8c0ef8a7b079e0f042a4810102060cae18c8b16831b077c0ee80cf14f60cac0c68b0a8b630f440ee80cf164e48040ed8ae302b607845168a190bb616d42d88b59166e06ac8fa87230bf61cc42ff80d08e63077c0ee8a7b03c228b44b98909003e2cc466386fd87e23a822ffc1ab03ba033c5938a1906da1d840ed8ae30726077c53d8619079e07443d6839714aa0ee439883330d461bc45a045fb83b6077406785f795c60784516860b0c3a022c04a84951669176e50c85db03571bdc30583c103b607749008a19019e06ac59345db83ba033c593836d0ec20f440ed8ae30726077c53d92010c320f3c0e8873511fe240437c833306562d0458591f5019a178444b85571cd21bc21e8c1dd019e2c9c0ed8ae30726077c53d81e1145a48040e883d30bfe17f425484af09462d6459f8b350cd6199c50c8af907a21cd448086f9065e0ccc5788b410caa2daa1e8d2010c16076c0ee83c10dee06ae37e81878eb20332067d201030e06ac1e880cf03b607741ca910087a307840ed9201030e054451d81dd0eca1d8459f8bb30cce19a45cd808500ba34ba0d5c60b07821d6c0f081db2402061c0a88a3b056e2cfc0ee82af15a219ac5cd805d0cd2286439183d116323672067c1db2402061c0a8836b1c4607440ee83c90c26033c2fd85570aba156c5d38b41173247d473080cd0df21d3c37b8ddd0d6e))) (q (ReplayFast.packedGroup 6 0x17a40e44aa995e22dc40818aa895eb0ce40a34af18212041c5404ae589ce2b942754aed875a073a574c2bd01c92b9e17182dd1f712b962dd851691cf14c422285b0915707c445587f28527032c14988e695c7060c0434ae1912a1ab256fc843159f1fdc40d8ace95bb0b7c5674adb86962c6256cd133223622440f883ed0c7e1ab256bcbd70d5d2b563fa8819159f2b3c0f84ad182e62e544234acf844235bc87b4abd984207c255cc86b10ea44cc55bc81b15452a0e124804494eb0d1437a4a5f83c6229c3fb822718fa24043e84a578e921b4a52ac42707d928ee29187ae9473111429a841a94671fd40f84a2d84522892514c56b0dd92896184820d1a1e27da50cc4fb09e23f4a4edc2df1a311e6e3cd88ae92eb10941f68bd91a11259e6eb83ec907b109c11383ed0ed620f413790fd124b09a4147820a9213109c483c3ed17b21022481c22718fa082c480c26f0ed123ee21283b491cb44cc408884691ab30a426648c58892106a45ed1c7021d145616f8bbe8a271454306851291530a3c405489b83e21aa43234899884a2bac438cbc507d921a641c86ae90ab1cc44534839912a1fca418d1931692201640a90fa8fd744cc8928a9882330d2c08c47e985063aca3e9c3530b06238a2cec59d01911f361a9858310b11f2e4cf87e88f67079c46247af87c2302201bc665006d1eb60f388708f17189c51c478983c644c23c1c2bf1be91e060e98c4c80db16dc03647518c5e33ca3a7c1e719c5063e11e818e8e6f0f8c55b473383c6443a198c4b106610cae34f832a8e630f7c62d46238092188a397c29d1cfd1c8e6968e248e273a7c77c46fd852e249235cc00d1835119624e846484bb0f7c3d940cd8aba033212dc25d079a096a33ec44f14c5194607588d48c9b178c70b42a58b720a922ffc3a710d104961d481248bfb15ac69945fb8c6647da2fbc5f1239d178631791d28bb70ec455e45b5876247022d8c6330835168e1ef91be8b4339ec772457d8ade20e22a4c3e322b512a62b28cea88d3130c70243d1868e37f21dbc5c70f5d0ed627783b39a12148c5ff439d885e0fb21ccc21d043e08ec11c917e872f002c02080e9072b0d0c0a34373896e038a1b6c3e50f110d9e17381fc86670b740f8433189660fea195c50709ce0c2e00291d8856f168c30185a0852313cc45141d18a5610220d4cbf10ff9069e2df8744831b0cfc176418787021c643a240d3859219345b540cf879a0f1c17440cd86661b92064d20103ba076c880818d2402033c064815903b6077c0ee815f14e20ccc2ae81e1144a1d8c0e887090baa0e540668ae90b560db439a88ff1202225c37c84a9095e0abc56d8ae50cd62b42066c0c9072a033c2ea8709031a48040ac81db03be07740af8a710666078451287630c32074430e80cd0b52169c56d8adf0cce19b45728ad1056e0da414886f90c6e18e44838ad90ea20fc433f86c908aa2b742068ae0819b480406780c902b2057c06983950baa1c240c681db03be0774538855d02c21d8c0e880cd15b220cc48188830ea21b245708187098e16120c3c1db03ba256448486190c1614fc2068add0d0a4442069c1dd03c2076c51284a9095e2b6c3338ae4819b03241ca80cf0baa1c240c6920102b2076c0ef81dd02be29c4199855d03c228943b183cf03a20f0400f84ad1066180448187d30ea204ec365810106322b52064c18d0ec6033c90081e103b607440ee8a750aba034c3518be90192054c2d68a3323f603342ea8187003e12b41b381a7112e0ed415788ff0e6e2b443348b2c830f033c0ed81dd2402034c5f480c902a647ec06685d503c228cc2d6818d14ea15743b181d1159e033c90080c902a6076c0ee80d317d247ec06685d50b5a1a8c0c68a75066615743b1861d07a62e1c0c381a70cce2cb469a88a8834f076c0f08a3303a22e345d884af0661061e0ed8b87170a0784519855d0ec6186430e801b003a2d3c195845f07e22152064c0d317d248040678a75121207840ed81dd1452259456b815d030e007c58f80c90b52169c2be8b21198e1bf459240c9819e48040ed81dd15ae24240f08a2914ea061c0ae8965221e007c00e80d317d247ec066839d0bae1a8c0c683330aba1d8c0e880c9034e239447388970df212a42578b21165219ac3338af8834f22b4199855d12120f4437340c983ba07845149201019e29d40c3801f163e007457681db15ae034c5f491fb019a0e742eb818d0aba1d8c0e882b7055e0aa40648b2915ea2bec41988970cae19a491f88ff165a226c0d3418783b6077490080d317d247ec06680cf15ae175c0f08a290d46063453a83330aba1d8c0e8818703522ca418583b5055e2bd433586691642330c596430b83ba074453a81e11452076c56b85d703522ca41ce854909520edc5aa8b2083530adc2578548830f077490080cf0b5616a45968b210cda09aa069c18d2402033c53a83330aba1d8c0f081d103ba0ecc2eb81531452034c59482b7095e06a457a81870a9216ac2d48b2d0cda2c820c3c1dd019e48041d9815303522bd40f08a2901a62ca425785d7031a29d42ae87630c32074430e801b003e2c7c0c38b2d0cda2c842d488bd110218dc42f845f07d2118a0c3c0cf24020ecc0a981dd14ea0784514801d15da006c0d48af501a62ca425782b70bae0634199855d0ec60f3c0e883d30b56) (q (ReplayFast.packedGroup 6 0x235294eced522123e3294dc4cd22da22725d4c6d917514a663e28110a52f40340748fdc9e7b44e40f98ec498ab13bc62a4bbf977e3cf41ce4bbf800a2efa94acff901d2408a949cc4f13ca181424a52919ca24422947c527166e34ea6edce7b1bb52efe0998bbf022603f2946cfdf01d2403a945c213103935ee2788d7aa5133e7c40d8be69f3f13c491e48e1a2b6149c470483183ca20c240ec4f107ba20743124f959f2a03a47cf52878e9e48f27d4d2791f514a1600491ea9b0709246c14ddba246376c11e8089043a080415c83a723d20bc2635cc6b04193a66682823f04023a640ff5283a3d200c2940ce5122123dc293fc71f24fb0e943ad527ba21209fc5b452799cee49de14f8712a4eb0c0444e52738d8a1afc70dc3411c3549c61378264a2270bfc8895065a01e03b4832526f81d2407a936c2e120a549ae40888911825484e6fa8ab90f7a484c52d526984de3052474c4f1073a23a4421525583c608a492a500b875e3b827edd00b1fb5499e1148332998b0f746624ae3800a2c64143834b05a620643de884101fe2b8c1f74af986222be2932c34b0ff52fe617f8bf8a4c70dec176451d84fe490c28e526181e6042a5f2c80b17ca2c623bec2ff0ef911de17087b288df11bc23b525f89f6451a92ec13301f9496e076901ea4b310bc77a525784620cca571c46115c549568838872a4a7123424583d89c47078c7114397872e010a62ec1e318b920763d788411039380e1148e02920324040f752518b06228a927c66507ad49360258f5aa49709bc924c28f0bb9491e1ee911e82d31f640b4524588f6029a921c26917cb0d2c5f24c558a4e0c0c62a89f6a48345b446b523d90ea210c67e523b908245b467eccfd07d948e629387aea46b0bfc8aa4e2387ba388a917c15d09a148b61818ec4a45713cc2675229890a3e9a913cfe701d6429a912cfe7244703a480b521f8746072a90ed0a701da405a90dc2ff221e227290cc35f04d9402e074900aa2a3079c8a852179fb203a4804485f90be2202909c0ff02ae2c12908c7290d5d30b63fa881903e230b487c52019ade450e8a187faa3f731c43fd4cc783ce331a69bc14d1a6d33160f38cc48b6b2bc40e385b50e4d47e682b80eb1fb1459e86f80ed2045075e82b80ed201104ee09d80ed01d63f5a09dd02101d23fda07cc1d503ae03e2066c0cd22ce04ea8f9c425172120a641483549ba70f7c6e951d390f620ca89ac4fb22692e9e5d380b49007200c0e851cf89f62b6254cc2dd03c60f7c54c51c58be6072a67cc47b19f1470e6b782290ff244cc1994a99a21e2a628e0c0491f3d31d602581e305c631d28dfc04b00051dee0f383df0ef536065c88d811ef546d68a382d322ff1edc4085179830a2c221c4c19706fe0e221b9c2c706e5456e17f889d9002206444e5151809a2c1289ac2e1228d44c689a82d2a2032ec452d4eed89de3bb2826c04b221d3c0628a91431add3b968a190f69d671e940514ea18fb6206274fc81905a53a1e29583031c7137be6f7833280e30f7c0384e7f900243ea734c88f0c8d20c641888a6998f0b7c6634e6185fe38c61138e259bde07c2711c04d2221365e1108d9695331fd440c8a989c2f0bfc5a0c2dd1681384e3f887f321fa4494575881505a520ee1ef883a9c0b08a43fa88011c0707bc4808aea9bfb43ec147882e9beb20643fa8aa29adf08a46b74ddd843e0cdc10d4c7198e2204a6ebc0d5007d36761ef8ce29adf0bfc10648e38aee238a6b5c0bb008134de08091c29a6b12143f74d338fee206c54c4d2f8436087c19b8260913708c444d4cf5853e09a255bc7f7156d33ce43688e3238e056c0884ce9860648ca663d1390fd62cf2662d139167a44cc8928aa29987466c5da4a2b945603f2660c2e101f923ce40d88f2960b000c5828875099d329e1188c8b8e6628ca62dc13305c613cc11880fd14561d9a62cc4271d19315e3fb8766989b03fc0ab84ce9857109c2778b989853109c610c4f11731306e2b38144982303540028c109833109c3f74c118d720e561ca80429813180c307848e97ff0b8c27d80fd1e7a0fba5efcb590ecd2f7611482311e552f662c1866511452f5e2788231177f04cc217839d209a00a25dac52508152ece2308cf49763055c07f47758a4a1dd47bd4baf9c620e725d3c0b3075a072a5cfc28709251dee3bd8f7a973713c42128b9987da2f645c84899884a08a444c89010ed52e462928408971f158428745cb80fe020c2e591f2971b09e4135447788ee0f625c5c5e51b8d2e2628c85fa970f107c28c85b0970b14ec20d4b7f80fe2f740434b77800a11240224b7386821bd25b8c42f0462322a5b4c1dd03c201fa594c38507062ca41e383850706039403f4b678ac2145a5adc1f100522d663cc87f496ab29940b94b4f9ef6109c8bc47ed884a0f743f64b45917e1fba5a0d0f714262cfe409826f21fa33a41344b37a2ae133259ac42719152cce5ad83ee966332a4596d23113ed2cae42784089653021c25e807e964f0e7c1784afb95f632d2591c39f16452c961dd83c7078a0c64130821c96072c0c5928ad302b22dca592c15f16ed2c0e5818c5902a62da2591c3a11df12c861bf91f2963f1fdc1478b4503e12c5e38d83810e892c46118918c95ff180c302851695f7183c30a851695f3091410e4af798a62d9c0828aa095e3) (ReplayFast.packedGroup 6 0x1efc17786f709e218b481f90ab05c61d9c412914701fe0ab41378375031209cc135880f0e3223f439a8c64a32f02fc912508fa15641c481f8e0305c61d9c85480fd0442089c0988b771e694236142835704d5419610992c89f53199494546bda2d21af2072c2c701c93d762f68754842304c410847118e521b6c35540bf823e3d7417f8b41017e1c4431781ab20ad3da613482991c893d767b48f5d023d3da67b4862f017e06ac8fc4f69823e1c447aecde5017e438a6f2c30116812d1e13788f3a48609aa388c0bf25ae415a1ebc8f30e21047e05f83dd023e040407783d70c66379484682dd159a3d743d943d7823e040407780bf03ce0f741eb82dd168e42346998acd114e3d761378665182a423a5a3c2dd020203bc0f392d1254e2b3c5a38c15114e31be33290e4968f079c1378287159a0c0c7ea8caf1f250f5e08f8101017e3794637830301de05340f383dd24f24b847178fa90e260a3c7ae90650cca3cf45a383d69ebb079c1ee800923d63054830828717ce3da46578818823f02fc08f86332105047e08f80bf1eba420a8b7c4fb22f13d7616e80bf25a24a9c8b7814d01de465c17a821d04420ccc3f9912505a60d2c58c8f5d03ce479a8cbc2dd1a66210c004862d21ee2b34408826f226609ac1998b2304420874091841b083e0fac23086770e324afa8b7c0bf0275047e05f91f9017e3794319811ea28b13ec6095141a4d62f9a826c3dd2099418e58c880b1d770d2c14791449bcb395c894903298df418c7759128900b0b5c1109140830708a4480411fa2524b546f240bf87ba3aec05f84f1023e040417f80ef029a032c0c182dd238643dc40d8f9f072718bc874418387ba13c40a680cb20b9047e27880bf000a047c16e8393060234645668819103609bc3de88411f3e240407f83ef0c5e08a40c1806108c2021c7c4439385ba13c420082a71a6621d44218a5b099a0fbc1f6857b0b02153c252852f1da63b5c8e942a79ffa03a4813411f817e3aec153862f20ba0c041c98805029a03bc27883e90d460b845f3851305de206462887bd22da047c07f8a5b02a62dba402c0bf09e2455c75d905b20be3e5439c834b22762064420916d07de0fb42668461083e1464337916f082d0e4e75d9216854f02fc75d905d03a70c047cf9193103604d6402913a81970bfc0f38527099a21b443a91c721fa234440d8003194a043c639820d0dae346469d81d3072604d404c82a70ebe032c16d8c6e9203240489d834b04d609b4137828f03de465c68e49019026204487e913312023472532c7f714c948be293922e87630ec43ad522f8f8e45b49174d7b8cca43c2343c6870dad02fe75d80bf09e235ec94682dd1a6621d4266852721114a3627890370606149c2668a6f10da21d481a88d1103634ec1a58f951d8a40e26bdc4f1017e4a3416e92a90c4e18bc69988751086296c26683ed0aee146420f92d92112421420b92b71af6422c843873924fe17c438f528d817e4b0a943ce6b0ced3f6e29384ef166e32a27cac78d04d935ee27782df182634cc4664c679a6648f205fc0bf1d7618cc08092b924f241742788527099a21ac88d8d7b07da107c20d85eb0a86185424a48278a4e0c0c0f391870f5a1f14892811102be34ea193c3030a4e3cf2062c3030a4e1f4a05fcebb017e03144138326977719945dd48278c66079c40e43278c664ae493c8fad09e24a1a062c0bf0c664ae475d81e7103a4a3205fc6331d760fa400486f70c5a1a7493c8513017e18cc95c84f11f3e1efc97282e115c6451c7b340bf85de18cc95c84f1252e3f6c7ca82e11af63e7c57187bf103603e407e80ff17ce0b4c193836b05ea0bf410f83551dfa458c413882318ce2934430875f0d9e1e1c52c80bf018a16dc23352e78606149c53452e5a0be4a1482d4f3d8cca3cf295ec4ef257a48f28bed17d17cd21be4379172a4ff1ce493f8be8a5c71ce436252e187d2001489492e30c1618646ed8d9525c14b8e894880785020f041e98806a5ab03a400492d4a5c3150c4f252df86024552883d10722a94a1e1ee9286a5bb13bc8c64d278346349a75dcebb25ad4b6e099810e9d7718bc0d5d12903563aea96bc3e900120014894828125ae13228abc353234e455c89d52d9a02603a47f052d78c5a184c30e820316d211e435a86769d770fa4002912905023aea6cac0051b294b568948281099247ac969c3c107920d941354ebb8c2618745b48ebaa58b4b1474f52d185ba2b52967c7991de9132600284c88f871f0c87b52cd8cca417a965c2dd21ee206c7cf52c987ba4b22264d12905020f241e784c89ea71efc7cf4d639ea6358c74c52c980063e7a963c04d1f8d4b160f3910e9ebb012c0268f5ca587394489490308efb079c3be52c18cca40a295fc38106c94af616f8acea57713bc91e4cfd89de33f2951c1e725454ae616e8acf1f3d4ade16e84f10f9944a6002828122512076332881c8b3b0f0430983c906ca167295ac2ed25670a0410152b185022a12957c84107394ab63328ffe945728ac0f852aba3261fdc70152a9956e3e7a846c2ff06064232594cb2905d1375e0028dd6a54f0b7469c88dd04424a9617a88aaa5472b3c453522fa45e32926cfc5771b3d4a8602681a32532461a532ca6503dd4a7e23d8a36916722cc87d41698b060d4c02681a302d2461a46acc730a4e)))) (q (q (ReplayFast.packedGroup 6 0xb7487b4b3f800e3a620d5ca45167e1452036d0f7142620641378841250d018e1ee804b0ef9015e0d58057244a13c403680630356015c94a8975054d01b627880630356015c0368009000a0a9c29184cd10d621d4899881b0a3e2a8c96c8b9f242d344e39c867680c7018c0d58057121d2e7e6898d9494b339cc89443278e7210d20d5c327035613c410990ad0a4630042668a59084e21d42308f351b3a41947d98b9f1eed0c9e0d58326886b0a1c33b41ab800a002403684c7029a03bc21a8d811a2606aa6c0cd81086a07a427880051b060b349614d839daa44a20d5c1ab0869360621a80631d4e44a269bc7391c89344e74c823f0c6232fc1e4820123d60bb265bc28117b31ce433844359a6e13c40f38cb71a26148c4ba84cd10da21d48818d9d174a10d482c8fa717b23c7221accb7086a40c26b5c34b046d34de0318cb7209d1f7e3dd87bd0fe61f7a21ac4f1086a147c689d05d196f13c40f383dd05ba484a21ac4f100ae018c7548ea5209e0b7469988751086296c26683ef07da16042bd84a50a9e20cc440887b10ae14bc4808183044e10d2644d1931a250b3629182cc98cb058426847078d8a2efc4468706984344cc17a8fa503dd1ebe73b829f046e34e4134835f048e3a723bac72905250f5613783d48e0f0bd410c429384de19da065d1231cf608f40448277211d015e27880cb0a4a0a4c0368f7b10da440c8f990a9215a131c03181010a8a1dd446890fd22da21d41f487070d46015c289903f1b2a41c418d830919111c1e00490ab0e0e47ac31890708e0f42b463983091af11b9e10987ae8527032c2928d37020213c45cd8c210eea3dec3bd842310da21d438391c711a2206c55b8c65060629bc149432da24a464c148429386061b5c36a90f702220cb404d82930dcd319682e90891b2a43a2065c0630196427235ec2130c49032e03184f1237e032c6b58c650a4e0c0c2668875103643dc16b80051d4e413c74c882d0d79032e2788d3700c60f7406590d48fbf206455145b9a0fe41f42938303251e1a7439c84cd069621b439088d1196d015e46587f70f7e078c2788d3700da1bdc1ee882505c6346c07f83770b721cd447f87df0322015c0014d638f8a057c0884c718a4a0c0c4138cf302c205746388d3a99e7149467984d09a23084c8324bbf8d8a1afc16b86d921ee2b8e91886d49047414c75a91091f09119e0f2921a859b1c2c266886d10ea43f440d82cd1a3101b6233806d15c62efa1aac82306a92efe7ff80e920512b8e03690af15c613c43bd8f7b10ea360455b84250e0e01b4002905f211643ac76e8e9897271a1436b4b378db21982571c06d232d0a4617f8d1080db119c148806d24490b3616b82cd18d51c2e2918b37227501b6036829108ce1c2c0748e03242d1c2e1488467242e3784894406d85ba2efc278846704260f74699887510862e4c52d84cd07de0fb42bf870b0a3610841698ae310321ef488780ff03f201646c6806c977f0a442338063121f49bc7f9470789e23dec43a881b10da43f48e391030a4a001417f840921f6083408790f702221dd420f8427051e0274110813105ae0b740d0847b008a080405c8f0a8d7b3d045df90d085230a44278821307ba0c9c35e8f7a864f018c84e429184260c9c1ee852509e23dec8b4886d11a221d440d8707052221ac88d83ed083e2e6c61484c7020203bc00291f9156e360c6b18d851b2a2fb477b8f5523021bf4891890e9b0b41a46c28f229ac7358c31890f48e0f0c0c69d86d70e0e44e26c1d0371cc644a26b1cd831bb6358a6c1d0671b063c82148c4f11ef621ac43a881b11220b8435782d30e061c0414851f989e20c9c8e9cf7b22da456a193d1bf07ba084c193806318c935ae0318d6aa37f0b7469984f100c621d4266852721a9423e39782f09dbf107c5c84edba4661fea582c5230999147e29183012535119e233908f029a380c82f4467a37e423c857908f04262adc43a884309e20f7426683ef099e0fb428f851b1db63b7c2bd842105ba20d4582885d0096119a8dfd08f232f018c86b4fb984263ee2847c6650426423a8aec5230c21423e2789250a0cb0f748df4fb989e2228a74cc6311d3136563188d949f4b088410c4eb9853e0df475c436191ba34e456183608e9b0c0c3a64eb9846e23741cf83649c970c0c29392a09c0744a414092d29ad7392c894902e98cb3ae4894905497b318c41248d389073160c86b4063898e018a407c7390cdd1dae87e91331c0513261068801031348bc8874063817e018c27884c903111c363a4870c8993084c5ec90ae831302fc0319223042613c485690af101e3f9a031c1890c5e18cc05f84c9035605340778063215a40fc85590a920e20b8c11481f110722aea031ceb709e23e5439c835f207e42a4838822900c609a48ae8e4480c739cc002826f04f60a1c0f7876b05e23ddc3fa841f085e012c0c287a31e6a018c09e8d6a899306243178633017e06ac2649016903b1ce47b444c981d20d8c7ca903f1fce42b485590a920e2149c5164189817e062408080ef099213c410990ad215e203e3329238899300248f58363182a132458c826f1f3e1fdc278880f103a419447ec0491eed20767dc88251f49203e8c987f70f7e49e48474189817e465c0c48213103a42ba0c4c0bf07d200248f58513099200248f58f9f0fee) (q (ReplayFast.packedGroup 6 0x84c01b477984261de26fcc2131bf12fee1098bfa97fb084c5fe477384261dca3b7c2130edd4476109911ca30f084c8c348a78426229a89cc21322712cf61098b3c9143084c4504be384262f8a001c21300051dde109877695e7084c5794171842605c247ac21311e9479e10991e6a4ef0fa46f5c61d0c2637aa923c3011489392e1098dab1baa37ec7218e571c96398a887c2310456387a527c213149d3ac61e483c106c91e9e0f081db0f4d3546109910e96c3084c9234a359aa2357c2138eb08f4f2d843d38a49013e28d23d3c1e103b61e9a937c60b03c2076c30e848f016520862bb834b01911b9641086e48c4b084c421883f1082206c44a862505a61c043575251873a32b46094b738582097a2a4c5490afa10f45b9908ea48710fc21e825ea46715b40a2522f8b861442911c5490de5393621486471c9a102290dc5c71641458e8b180469eeb04cc7ba5213843a0aec10f52058ace15b427352018ada2bd28fdc2c701cd47e62b085c507b147ce1de83bb05d122161d4812b039114a61c3874481a31564010863f0a52034241cd01f1072433a2c5c835110a162a8e4c4bb08f10b2e26182ca849709dc12581fea38b18cc6ed4385870a067a8dfc5051f493a0e19c8e82a32f08ac21481ae964f0cd4593518f87c2443a8aac73917d21c842f385bb0b350a962798767104a451c07f86af055a0ddc13991c9054930e646890fd2206148c1808c391a114486673822b231e496257bc62f0c592aa65548af68787089c1e181f095df2bbc2675113a036430c2c190caa2134024883d05f0b06415a87ac20f1d4617cc6de8ef8a1bb0a5c68a508f802e0802840d0832116160c809507f8b7a167a83ec4b50ce941a639c8720a0cf15142a1856308314196209862ca0a702c48e280b4a06f067c0bf4fdb8be602ac0e442cb8596038a7d5c793044e48140144fa58d3e13a27afd0f71026440c0e84f55874e0afc17847ed8ade1bb20f1c1e30fd93d0e339866f071617143a24f238d3e141c273484d88522132790c5bb09a62e3a785c5bb0ac2178c1ec4eb99d72476277bc12b07520c5a76ec33506761b0275ec37b05d13ae61ff8ebd09d13a762f283d89b0317ac24a4d07a3b20fec2b091208cb71104683865a83cb07946c0470785721c1a6c0c049220d334e400915498e30b5c42c4c558342029a5cdc2ff14730a0447948e983ca23a2038c1e500e11eb61ef910e8f070f843d64781897e1e0a3afc75f0f01081e0028206831f0f340c747378e6e23b245dc0111175286634f8cd2918b18bc51c48058c5e23123a6c00d01aa010a383c181075a0a8a0adc5770301018e0318b9b00c6056c1ee8c7121d1079e101880503fd018e031870682d300b469740c58d3a0db2031c0630c660f746c0806307ba031493c815b02d218cc1f28fcd18aa47ac7e5416983ce43a4764852706064a8493b8fc8818b05343a680c5009a05a441390f08e9b18cc75c40c59f9a03147e7406382b6018c84290890a4e0c0c62a87d3210e422c3a6834b1f291d36278928e80c70f940ad805707ba1454874800b00c60d2c136826b051e09bc70185dd009628640098f8c80c70bfc90080628e0f3a740ad81e707ba43443a690d50a4e0c0c62a92a121a63f0434e85271d4e0a7c11b826906960d7c94784ed0e721c1a74ec3dd20f6145486a4e778e721c7a701c1e7222536566738bc5073936161148df29ac71ce435f4cf389e20b743efc7df228d319e7b8903114d7004c93d474d9072435486b83530e99286682e85152061208e224866089270bfc28e415b87ba056c0f38c71092614944118c291e99208e3188249102a34e417a92a11f991ebe25f856308ad124e1ee815b0efa1ebc026804b1f5e3dc42498c291e51124e006927b206213c406a800d0a4a3dec463919110d6118420f9133092629ac02147af82b613c43bd477d8a4a0bfc3be8cf302c205748fd477d85fe14940f391870f5a358c3be44c985fe2f920adc8230a4e0c0c3e983dd03ce4a8426487af07ca18c493c815b23d63f3a0adc4c90f5e49e4411863107ba079c293830325420f9402b800b104e012c50c84ef251e48f40ad87c9022128662638f5f00263eac50c8ae718cd273e31885e1118a112412485eb0cc215942a1416983ce05a2411c4c90f5e49e431883dd1b023f3240ac631049208723d7c4c903ce0f7486a852706064a843e990d71f8216e631887ae899313242dc862f07ca0f748f588150a4e0c0c3e985152115205684483e50c5e47ac02b881500c60d4c878406387ca018c7c68a4320b9205695b90f08b7313241ee90d50a4e0c0c3e985150606149c35190810d3a16e439c84ed177d145618181e70312200440c881521f513264e784c909de079c1ee85150a4e3f6c94784cd10da21d48e3882320624194940451589de1454317905d253a079c832923c8a2b18bc84484ef0a2a206c91e49cf899213bc1ee90d50a4e4a3c266886d238e41ec411cca502b6209a264c82309920f7487688270096416c7c58ecf221113261f281e700ae0f748768303139e421c11384c8939f209c0258f8b0e5a3d2a40ac8151a75208e080831b098e0f742a290dd20fa149c18189cf1b0a209c02588229b0b0c0c0f3805707ba209c0c4804b10023e14106872d044e3d0a5fcc1e717f1360e129800f040136063a78f9e973f) (ReplayFast.packedGroup 6 0x28742024b6f83b607740bd4b3582f60d92585c519154f0f7c5954a5d94ba2a9a580c48515e5288609180eb14412a9e09181eb01d60f9c0ed81df024e002c17a8017002a2a9a569c3f709d12ab60608d50954f0f7c9378a1f1aa2206487b82dd1c512a8616e8da6950318c461f4a5d8246076c0ee80eb02f603040f583cf03c20f040ef88e32412049c28c83171cde36ec513ca1d15e5238e09187b181d60f9c00547a7879e0f2400b83fd0a0e4ad23afc0a52356082a2cec2271915125e2778b34860b1e0c6a88577103249940644151879e07841e981df0fc5048e0918401144e0544200860b03c2076c30e8e6f092d05460a88619024610040ef81db0c1614fc0968a5d01d20bd40f080b3060a38346df8ee717ce20ec40c4305824610040ef81db0c32182c29f812d14ba184c0a880e905ea166c064834b0ff620648b68ecf1b663b5210bc6c90ebd05460a880e9251d05460a883e30b3a1a7409184010c32182c0f081db0c3a0f4c0ef853f144e48240968a5d1542238c10a91f5042e08bc34d80b1250e476427687a7060a1ec46b38d3d0a46121461147b1880210a45cb8dc08f4f1874200860b092e186429f87a71b7e372429187b119b219fc66e41518b3a048c2008a5d024610040a888e3144f186430583cf03b60f040ef853f062e04b2471c0090c6247aa0a8c6130c32143c34e83cf0de6358a091cea70246238c0748151079e076c1e081df144e0c5c09683e1144e14640048005079e07840ed83d30782077c54088bb15421044209862f23b202cc12f84ed0546133443a881b154e2aae66682d2954f0b5c16e82011bee1d3c6d34a8180ae3a4252ec6190c16076c0ef853f0251238e4718ea6949b354466948e382a2048c0ed81df1442049c094851905ea238c513c0c50b39238e0ed81dd02f205ec1a588e28a1b005c00541518246076c0ef815101d2143416e82e11c6e3ad41f2812702520bd428c8a27099a21d440d87fb069603242bb80c10f05289e2788e9b1327005c646450d81d2048c0ed81dd03be049c09482f50a3243dc40c916d09a215dc0bd415187920f3c17686130c321444091860b03c2077c0a88e1505c213cc5268aa70a1a37dc2cd80c906960b4c40c881122da44cc26681f10a32088400e92091a8914360f08a4d03ba2c243e78d7500b60a04606415182463a2c0a84209800621d20a8c3c9079e0bb430986190a220f840ed81dd02a20824569850d02be0574962450d8c160774309859b1615082630581db0c26077c0798a8102a6166c555415183b607745848b6f02a6054442c4123879e07840ed81dd07920f4c0ef8ead1326048c17a8127000a03a405f8e0d0b3a3a5406288bb1dce0bb46ad82e11cde36fc2868d8f16fe1f3c52e82091c5d14360f081dd017a0614513412382463a5405f850d132618cc1f281e103b62ab440c8b011cde36fa580c3dd079e076c0ee83c907a60f046a880c1009a05ec6914aad83b607743fd834b02f22a82286ce950c320f3c0f081dd0792184c0ef8ee70a1a0bb45f382e109f620645848a4d154e21041f783ed00ba107c00f8d8f1ab60034020412383be078445d8d5b13260f941e781db03ba0f241e983c1024604a428c8aad018a16744248d251cde36fc0058179009202f400b834b1c5e0ba43fd82dd1232354440c4aad9dd618cc30c83cf1dce1bc45f388131022234489989f71dc610f474486611c5e08843b34123932618cc1f280e902462a868f5859d8c161672091ceeb0c320f3c0ee83c90c26077c773851105da1bc45f382e110222244550812318923b8c36d8c13161a03cc5564aa183ba077c55049938c320f3c0ed81dd0792184c1e081df1442395c00280e9017e383474a8eeb062e0c04096899324863b9c28882ed05c22a866288aa101e62c02921ce570602077c0f088bb1ab60f941e783d323b213b4921822104be083431787ff224a1fec1a991eb1ddd490e52892a721ee204c40c90fd0f7a083401180fc9327395c0ef81e11176356c1e781db07a610f4921840d1dc602cc1158ce71b7e264c400804d1aa14a9e16b82dd040238ba595c003165531e6002860b03b6077430980c902f2166a5cbcd57254e3a9a5bccb9718f204145bc4b97820e040c5cb52bf9ce63a2e1708ece990314942958eea973b04cc6ab4a8b8c16187424881db143a2a2c6408103173935366a68a351d154ade2958af2a54f3b2430c860b0c3a1004214849108ba1e9a950c2ff06123a1274bc6db0555353651a8e970852353294ec9f7253707cc89c4a1d890a3a9a010c0230042287253fc107021229fa60ec7ef16bf000c4274a47983a291c04a8b5e96f7068c3a5c1db0e962dea943c6190c3a0db49434a5d83c2077452e528f8c16076c0ee861302f605e41b18598a51b0f8476052878c62117273cc3df1d4d39966a887f4841307840ed8e6f04de118407582091cf236bc1f08a4f1cc908260758ec104de4a1c06080c906960822943c2dd07c24432657c3dd09f6447a109c213195d463e109918e909b084c4264a3b842628ea79ec2131e7906261098188a09b084c82648558426215291cc213247149ee10992a099c7084c6714dd38426374a886c213221920ee109883a9b3b084c6ce511f8426447a3d6c2130f592ebe1098bae9773084c5dc511184264442451c2131145493e109924e806f))) (q (q (ReplayFast.packedGroup 6 0x23d47774a5383b607740bd80ed14a3015c7604a478c160f2430983c1147b0d942cf80c891eb0f7447a4a31851e291a517cbf31a111f3e00687cf166923be0038b6891bf1fdc4534085850e02123e7d27716d11bd60ee81e10f9d1b26079893e86e3107c1fe42eb84de07e212cc619079e1bd409181e103ba0f241e983c1062a09643e782eb1afa37b46b88df118a21b6c58d8a5300b60a0460742eb83f6201c17592a102460f3c1e083150c321bd40ed81df0d9239f47408e850db60dc45c046c985d64a8412c8123079e0f0418a86190dea182c0ed88df16fa2e0447786c90eb62e0a477c1dd03b607844c087cf1b32012423348df83be18641e786f502460f0418a82eb25420dc40d1825911de237c36d82811a99237e0f081dd0f9e384446f8d9291df07840ee87cf1b32386446fc049105e353c147928d1c050dc6559810519250bae09183cf07820c5430c86f5037207840ed81df1baa396c72f8e431cc60c0c36d8a3d15662e046428105081a324a12cc123079e0f0418a81b9023e07840ed83c907a6077c17582591baa397c70f8e4305be2aa420688df1bf6068c5b68a2f012e0a8c5ae4259879e0f4c12c83c905d6048c1e0831506e235f46ec8ded1ba208a416f8c5117910dc61b881fb100d237e08f83d307820a8c4174371879e0f4c12c83c905d6048c1e0831503b6077c55492a106e20a3c87d880111be0d8c6a780c9251a2ab246fd2a10c320f3c37a81db11de28c416f8e7d11be37fa518c1db1c7637dc71986db03462e02477c1db1de638dc70a88df8452068c5a6437182460f3c1e08315023e182c30e849514a107ee0dc811f02460f3c1e483d30782189c319862f081e104418a82a304d220bc13781fb06e223bc1768a3104be08045208b4b1bb2390c46f8dfe9697048c1e783c1062a076c0ef8b4b1baa397c70f82df15512d2e09183cf07820c545288ded18a229146e84a51a5420a545104a41824636ac6d08dc11b5e37147808da694630f3c0f083d303be2d2c01f48ef8c32001427383f515c90dc61e983c10c66047c151882f04d206e4208840f0c5e0a041438a1f079e0f4c94683c10546048c18a8e4b06e21dcc47790fd1b9e38446ff8d6f1bed07ee1e983c10c66047c151882f04d2182c3ad86190c5e0f3c379862707ca048c1e487390d821afc38f82e903f6002c26c80ee91df048c6f088df83c2076c9508b7b0346288404b8a3086e3048c6d08daf1b4a372428a8dbe8373237c1b8862f0372105246fc3710c5e201a1b8c3711c9206e608f81b8900f048c30c860b1a791f8e4a08bfa86e3048c0f081df06e2011c3f188071a9635046a48d5f2386351a403c123079e0f0418a87e306e2297446f88ef18a2201a477c37114ba048c1e783c1062a201c47792a11c8523be09183cf07820c5452e88ef0606398a403c1e103be201a477c1e103b60bfc6928b4d148202545e848df94ba047c09183cf03c20f040ef8dab1b420c546d782ff100f2944520801f15251f8e08f88068fc30a8c8974371879e07841e981df0fc2097a08fc3cf03c2076c1e981df1cde33641b888df023e49bc20787e2823f0b440f08cd903be39cc93788bb18f2047c05f8e90823f07840ed8e6f03be22ec08f83e501620a3c477800a98f3048c6f048ef85fe23bc63c411f824637547238e57023e018c9478dfa91bf237c9374d4d8246397c6f692a111e534d616f88aa91bf0f94317861919b22014091860b11be150a66cc1e103b639bc091926f01620a3c66c8de11ca234d47394d458c5e048c30c860b189234f616885429a6b0bfc1f2862f23d63b3c87d8d238ffe44945f34cd983c2076c7378e5103c2076c73780b119b2348a692c123079e07840ed83c103be0bfc18a8a93169a2904082801f17a610345284d2382463784764828f1c5217741378e7319bb0bfc4794cd98c3a0f4c34d83cf04be334e0f081dd0f9e187430982810ce607fc00b8478999b005c8b84bcf83c2076c7378bce98a3048c6f88dd5060237620c4c3e103113036899876697ef012c6a8407b80a2186430e801500f52ef6026918e96ff13c48c84b5f9b3a213c69a4817a1f6205c2044a4787be291c1054b3583c2077400680808247048c7394a8f9c0e06146c34a5d94ba443c72d4a3f977a28fc00f8a8e9617212c0f989f694bb089c1158e32948f35444004a27a31e2002510c1e103b6291a117c3e1045d238e6a88e7e880b440c5f1422f841213420f5d1730fae44720a8c1db03ba0f241e086a109ba2cd40644123824607ac753861d0c32297409181eb11c611541178a211a9a054406080eb080928860f081df008110160ed81df161604a2117c1e103b6288473781db03be048c075812705ea0544904851911c6030452e81eb080a08bc0078221144e2dfa202c3df1a9a2d7c2028dba91c7048c0a888e31442482426e82d587ce46ea10acd5117ed054652e812301d60f241e080c9181a0d9435084e902a2048c07583e70c320f3c0ed86130782077c09383170c6247ac28b4151824603ac1e083c9019230341b286a114ba07ac1f3861903c2076c30e81df08aa0b540938151008e085431642d5824607ac52e8d4d01d60f041e480c9181a0d946658519069610244259125024603ac0ed81df05aa049a606c12301d62dba464c8c910252e5e16e88aa96ff369c55088aa880b) (ReplayFast.packedGroup 6 0x31e406083df0006447443a87a101021494078834b019209ac2bb826f0502132c3c180691c4203dc88640f18802182c26381230c32150463c852500fe0f7c6a8881903b607740ef8e730ef60c1416980f714f102060608c7900fe0f7c6a8881901020d2c0b240818102076c0ee817901da3b02060c1b900fe02040ed81dd0aee05ec076928d1aa22064739808103b607742bb817d06962ab463c408d811a020403f8c7901820d8c0648ec10aee08bc29281b88183020403f8c7903b6077406081b90aee05f41a5928d02ed0306040807f00f631e40ed81dd07be000c43a80c10aee05ec0028ec102a20ffa060cc791d821494078408d810201fc03d81db03ba03b45b781790aee0d2c0dc83df1aa2206473982d3257e0b7428388ed1c5101fe0ae8e730102076c0ee80c102f600140f0807f03b6077404080c102fa098c04681230c160f3c30e83c10922292c13f83190102076c0ee80c102f60f3c1e482e90246182c0768619011a150463c81df15522a8427b882114410576937808d8102076c0ee80c102f603b403d81230c32182c0f0808d01620a7c5e7815d0a8631220aec07b03be078445d808101da048c30c860b079e0f2430e83d30d36097c66982e90a8607ea046c31502ba077c03d81e1117602040ed81dd018205f4091860b079e0f2430e83d307821254525827f04c639cc64882e904c20c6477c8a53152229f450d808d15410c56060808103b607740bd800503c201fe03f8a4a82bb077c03d81e102b906e60dc8ea703be01ec0f088bb0a321f8c6248123079e0f0418a807b07920f4c12f81fb199a0ba23f1c5fb03c2182c0ed861d1cde1252309c62f2341096620783fa83f701ec1e783d304be28748478a52837302040ed825903ba2d5c1b180c901824a3463c807b079e07841e481df0ee61f8c3ca88bb1a8a07ec0dc861313ae107c5fe82ed1dea0bd4110908f043a29723f1cead0f0639b23d3cd51103234ea309cd4b0f06356a12ccea7010203c4076807b18f2048c1e781e10782077c45d8b6f01822e747398ed506320c0c3f141779aa220640b2caad1ce503c6040860b03c2076c0ee861303be166406480f114f6288c0b28b6f01620014131807f1536016c6c5416581e2182c30985991b7607840ef8a2303b62a34305861d012a125456240f183be01ec0f081230c161864078854102bb22ec5ce8c7881e3182c309859901920d2c63c8123079e076c0ee83c90782077c5648bab1676040c6478315026603c40798c6902ba39ec17440818c160f2430983c1010228f208fca791629020603d811f002a11d4040411f9c1201ec41388ef04b239e463c88070ee6440c08f81771b3237240c2816482ef074420f87a718f20964091807b104e05dc28386190c16151c1e781db07920f040ef82f306324afc554480791de096473c811f100d209e477817709da09647538c791902096473c918722d2133476041778c32048c30582590a8e28d452083cf0782047c18c8a1f02ee209a520c6a109c528d612c8e790c32048c305854700f60f8c63c8613018247b400291d9083e047c40387732206074476a480784b2381c54781651b6d096612c83c102460f3c18c860b0792184c51e807b002e077c0f088bb079e0f4c0fd8d4504c2201c10e8a531439096603d83c9078229fc06483651a8a0f241e08a7f01920d940ef807b03c222ec09183cf06320f4c12c917104be18cc77c836d100e47dc1318e550e3219c2413cc791b5e37246d28dbf07c2209a12cc3c1079203241b281fb03be01ec0f088bb079e0f4c13083c9078203241b2811f02460c644eb821d04b2290250eca1d146929fe30586130b3e166c35081fb187e01ea50eca1d18f1294e52e8d5f1a8e08a46a44a3598f2076c0ef8bc0943b287408481072361287663c81db03be2a5c0818b52904331e40ed81df104231e40ed81df14fd23d63178c3e91df047c50f47cf880a2ed23a5c00515a51bd600284d907fd05de50e860b0c3a125463c81df0e962a2c0848105156105766ad88591a9505462768f7a810b003c651407b8f9e054406088f51aae3a44309861d010a11e437a861900f61a8c28b846118f2076c0ef84fb02662ffc5638a8902ba37da0a8c07b1d2202142308cae80f7076c0ee86130c3a021423c807b11ea05dc0bc834b03c23a4493b807f00260304477880b251e0a3c0a8862d1ce63a441ee808508c231e40918e031aa2447c40c84ed1a76139c54a8e6282a30f3c1e482e918f2048c0ed83c103be1a7c0a88e371d020c6416e8aa880f71f3c0428e9124ee184c30e847911de2da45298a9f0c5a047c40583d3078207ec03d8a350c620a8a54fc6130c3a021423c8eb11631294e30e8613010a11e458c83c907820d9434e8ece94a30f74230911e8f9f1874309808508f21f3c74848f5810a186430581e103b6077430e861308f237ac65a800500fd05de0bb8b1890432d940818a9e810b0214748416598f2461c3ec8164810307840ee80808faf1494579408591ea021470481db03ba0d8c5ab8a5102f102161ee88f5010a012c88e87d7023e012c63c8dbb030a05960d1816310420592042c1e103ba02146c54a4787ba000a0b2c1a302ca447247ac1db03ba291c7488a530696032447a817894a73a445238a53018231e473983dd1aa22064556cd3b1da923d606080ed00ae)) (q (ReplayFast.packedGroup 6 0x3548294ddfa2e2195c8b54dd987ca02fc0054dd585fe44820a1c343028537462958133085238d40e84c0f8c66086a0bbc25308a605da426c3df1099287621e8a1c83bf1ce41fd8d1303be19ba53cc3df222128a61f38c0f0015225e1d68eaa903f08c453c46b78d6e28a21a3c573068e1bca186c8970f6a207c16c830c9b9f350c0fe4dc99ed60b747be4d638b7a166434e8d629b8b005c36845418c0e18542a04c5785c6304c1148c57119937068a386af0f7e23326dfc48b1b7710e420b4db7884a3a32531c7ed14c61bb25bfc42516fd36be34e92e29b5717942f480b89b4f0f8459e4da58d3a39da3e7c3e10f9d36862838fa49b170f7c35e4b2386f618cc59192131b15366627584e91b2714dc6c7c50304b132ae27982e3195507ae02581ea9b1747a40fd40cf819e1cda57ec2dd15f9361e2308d129afb189c3614d75896613040594a1d8836106450e8cf0946b03ac51a403d8c6616c401e821c9ae317cc0578aec8e97141c34f83f90e9647626b7c0eb0a6604fc0954d6796762c3c1bf819e997312dc65c4bb7976e01126afc773238e04326adc9f70222355e3e488d89a9b178c2cf4a8f884a2a3a6a5c69f0d8535261818f5e90071b6c29583031005351e25e867299f323dc67c8b2e9a8b0c641dd82ec96570f7c2128b2a9a8318548e54d3d809202f4759877290f7139c8fb8c4f0bca16ec8d282589067199435e473786f61cda296c83310f614b2692c5e509620962683c7550bce17b42724cfb8ade1bc2678c5eb0fc533a6008880518f61f942f085610b8617ac50e825899b713bc8ca82df07da48f441f881b112a43dc36686ac95ef0f9457b4adf95be3a32104c20909993366170926b1a31334e87b917f24b9076e1f18453002231ec0ed800a999f11d40da4371802e234c0ff82d70442497477a84ed06e1281e12e8a071a7533360c0817b06fe441265dc33b0c9e20da65cc0ad15d132d636d8de717c532be319821c994b0a048b8826b04d2080c84982bb1629328e1808ce6968b10a45a28ba096b32d640134c93982a492c41745559c9216c425885548cf719ec3224c85885e31a259fc17b167e05fa640c6db18f310bc11881f118ef2f2c3234c6986023a5a628c5191aa60fb2607cdad0b2e30541b183b702fd302e135826906ba0d5c5ffc29703f52ff6356889116792fce7fe853b21a92fae02f8ba097a709bc2ee908297a30f840259186979f0974295884b03e648b25e4c2bd1e09038e15e80e297830a543a489a913aa0ebc3ab4bab8bca12525d1c365074209a25cec69f19bd2e2e11389009707140c5be83f9081a30225becccf09c92dee8af865f068a310c6244acb87fe2b2c1fc4b6f8ac609625b6c38103f52da617184fb137d2d962f3859896bb0d7c0fd4b5786f232e232bc2c90cae449a5a9c403091109d622b848d04e92d362f481cc9697052c12c83390bd604ba0a4c3470ae6052259fc3a3039d045608a800a96772afc6464b358b862a5e25c8258952715cc1a386f094fb29f459a8a9702122a4a59ac103020a2f4a53ecb5314fa041c5a64b278a6e03ac2fc85e902512c6e2f98efe962b0dec1d081fa900f005c319821b043a423c0ff83a7100d2b4e27f825895931bf40fd835d0c392b1e1ef84051a112b16184852b021d2ace25b91fa9563012c8e04aaf838606ec057826d06fa0d92556cce91a75285650a9138953f2a7c7934aa18376049a54fcf2d05be3c6254dcffb1fb20b7c7f34a959fd63f7416f9004952308a479c4a8f880a1fba546c4271f552a2e23a83fe951305cc90a83ec910b22140e64a8385c2416a53fcba3209613ec8304a7b85ba42aa53cc2dd05c642da530c5e504e9297631985fb189e179412c4a5398e6068c8d64a4b8bca16ec27f867904b20c5463b40b7825204bc2b680b6947b06ec0944a358c5e481c328853b07a623142f28a1b189e163c12c4a2f85fe288e87d8be10221186e332861a9443204c4368bea859f0c0416742458a4600144098819220645b45174241848209140fd4a1f85ba0b8c79d4a1d8962112c1fd4a1b89ce2e2c27548ef8d3e141c03d488d8892010a03dc07b09cd209e003862c90430dec0fd407b80f63ae2403c07b25051f8e03d8d068f1f01ec8fc478380f63d523a8c07b1e151cde03d8b268e2701ec59f446f80f611ba368c07b1d311aee03d91288cf301ec929461f80f632ea1ccc07b0731187603d9180851701ec145461980f62aba305c07b0e6d155603d914889ef01ec89544cb80f64562248c07b0e250f6603d8cfa806301ec01843d380f61d421e7c07b19e10f2603d8cda86b701ec1ad43c180f615520d6c07b03590c5603d8dde860b01ec8ff42f180f62232144c07b0c3d096603d83d883f701ec17841e18c66235c45686db03c219e432186410442107c10e85b105ea14644fb41e18db618cc46b88ad183e1b4c28c82f50836087420f8c0a83bf0b1489341dd994a1b4463941db902a2a0c08a9200837301d46964177802e07fc8478dc323b219ac331856b0d760d04378416585120b240ff415d838236a20a8c3dd07de048e88d8b3c81e3038c3c78e1c819306ec59780c1825202de19c814a811b0e9c05b407f80f603ac008843f0a76105c20d862704b247643288de3096213fc74e407b83ba078403d8a6100fd0206131817c80ff362c046846100fe) (ReplayFast.packedGroup 6 0x169c2c54eef8db625e230bd0e30a6e435215ecc8d11ee02cc15e86169dd7005c6524ac78dce30ec5634ee78a4e0b8c2798f5919653b8e1f191849dab0a044694ed18a0e00c2767c6a108e2140c2c68cde9d9313ec9068b3c9d831a8412c83c90a7213aa75ec0171c053ae6328853b0c4e47da5ffc82f1db22ffa717c63309ce38bc2754eb38c5e313c759841a8a1f170c2874d0f8612343c6394eb586123584687cd0f0dad287e27d8150903f207c50f4eb3888a096211cc239047607ea758c4a9067633ec20d4ead996a2e1c94e4eaba3b248bc1fd4ea7972230ec7bd4285806615c422f419d833a0e3414286749d3b0f8486143498dda0d2206cc1fb0c3203648294a79809a29e274dc5eb01653a663948d1a96172c2c61a4e95851e3452748c4fb18ad226e4479133085e08c444d918c9ccb387c45fc8bf186139361188e4c995b32b48a24e39851e212c5a1cb4304d923e647c924113ed37c61848e2499ff148c6c5916d23c50eae70783ab23ed267629184f304111d8614a923523562672372c42700f913d6356839106521b92211c4f508460fb2355c7610ec61aaa5b6c4271be1288e3fa8801120523967328c7c91c70e845b6473180ea33fa296c33f0295100e2ec84030a9e14b2070c4bd01c10276472882881330f7c04c8a23022238e43e2809d230d02661ef8099109e102c04f809b11c502668c98731013243ea745c6db25361b4a742c48504b92d962ed8179030217045b24e81884a307209ac301026939fe09886b89cfb0d2c5034e7ba45a235c46887c7144328840874d5f887614c420d4a9f834601340998d5e94fb0f848a842af94fa2aa41188229153d014e02982af246d2c763b38b1d196539e671e81c90be647da73bc3e1214d39ce1a191ee9cdb429c2c190ae9cc7087c6ee8d2f077e0c62571c6db0a4e0c0c5718ca89c870c047214e4b8452392a72fcff101d2407272dc2dd22620cca72bc2e109e6304c56788cc9cab01248c34e4b9c960cca728c28f0921326616e8c9891bf237c1994e4b8e661fd2723c57115e9055e17187670fea1ef48b684f3245603fc0ab918e9c87483c61e4e3b860238c26d4c29d03f52bbe57780fe953b0bfc6d44a4981aa37841d180b0947f08ac4394021947e0084524801d153938de5d1826a90530b7c70f47358d821b142b58dcc8e071c0c41487349bff179459a8dff0b7a227a71ac10f17c243ea719c26d0fd2186213acb3507e209d2717c5bb234a2972714c23f04393886319833180222b0421f833119e21062198c3311929387e11881f084eb181c13a4c1d87be307270ed155006110161ef840494a701345294d45866a35125a9c4f319b112b62ec8b52819303a4064415d8c0e0572068c4ad01a114561f085148efb0f7c3be4baf87ba2eba5a8cb5111a531fe2b48c7e8e1b19943864c9d89e632725cec507173933263188cc89c33003c8e24a3d81d228f270ac0090c59059600b81648497003c1254ddb801e376a1e9c0eb07a534962de8d24966b15a459a4b178b7e2c5a708c6311da121561ef88549c1b1a7493f4e0981d204a2146ccd708ea0a341e586570ce500ee260803b01c9381e8bd8c0e9c071aec0054dfba416082a6efc525177136be00b8ddf1b8508261f082089aeb001450ec62f14391c7600280b9016635d438e8da29b530c0c83c45418a821d426a3d1031a8e10226bacd751b51351e87e91c7021e008c10647ab857a44b22c4c4ab0c7a1eac2c48430977f173433b4b298986351a58ac56309820962539c4f309f6425a538c4f11475033617f83010199208637990a305c640f21a4c2ef06911d4e17f8b96846708cc39a471d897a0fea1aac3550f0d1bce16e926c8d270f246654149868e20140a443af875e0e8439041758bd20e8c0ba81cc8cab17b493e45f7856a1a4a2b9c4b11a4a0c146d244bb99de0e7c18b4455830a3de21a0c303177d010e7de80571f8d00c66d780430d3a1ce435f834100610e0e306861508f10b2e162869a80630e0c13d81fb06be1c8413683af0061010e0218d131bf60f9c16583b18bea0ec2165c7390d3a1c846d285bd0bd205d42cd41ff8b7a178c12c40439b5e1a7439c86bf0682344c3388dfb00860f9425d87390d3a07fc165872108aa17942474455817202cc15e8b14859712ec1f185bd08f20f9c00485f70bce1c74059859b00e605e20ffcda517d217dc1bd83a5017202cc15e81fa8087344c39c867109761a7435f865500861ba493f85bd04b1010e68987390ce212ec02182c90d35010e34e87390d7e344c33884bb1bf60f941f182cb000e07fc02186f2859715bc22a404380860114165857308dd1bce6fd83e3000e344c39c867109761a7435f8daf06821bcc2de8b2908f11bce39c869d0d7e36bc1a08ebd17d1195639c869d0d7e36bc1a086550c0a1bca32acdfb000e1ce4338869d0d7e36bc1a086550d2e07fc3a985e71d7a1c823a9cda517d21d4c410411f823e29cc084810714e10ba61fe82e89bf71a746fd862c9bff16f42f2859a9bf7344c34e87390d7e19c432484bb1a2d10162428665080a102a56bcad705a5283e50788469b3336646fbc59504b137c61ee8c1c9bdb00340d94c5190863142529c29514a50f5e1eb8d3a9b930b846e44d27809a349a6f5c84122da33f2437c58310de469a655ccab0eea327664e88249bc3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e242ee8f7081a302ec02e80fb13da27c41b581590b5a1c0a010c0bb01a2008402e89ed13be260c4a38153003e3c5a010cf071eb63dc414a802085670edc5df40d187be256c4b5897912b2257c159809301a1040e57682a307760e9c8f9819f12c6258449a895902062a6a149c0b501662e9c1d6908d03f60c6c1a4416b87c2415c86f908321c608a448090a6823703cc20683fb19ae0fe408d84b50aca12dc24d860f08260f741498923122216dc231886111fe152c0b5851109aa209a149c0f3081a335c1fc811b0916104c3f283db045a1354316427184e2016c02e89a284e325b402f895c845b0f847c38f47017a3f1a0b5c6a307b62d5c3598930823703cc20683f909da370c66b83fb0bd611ec3f2854b07c21d4430f82590f1e140c2e38f8720ae3d1c87082e302360a4c412411b800a00041f087f10fea1e943de925d228e3fdc810817b157e06847e380bd014503ce1f083df01e6433a07dc9d9123a01744b240f38a960f741ef90bd01e603ec24d846b089a3d04741816b07f20ffc47681450966112c2608db9002a413c08d90d101663e0c1188fc1017a24520b5c3df1e8204c47528ea907ba42f427684d30a0e48cc6bb8d6d21a6382c080811b06420d0c5f9909d211e3304170904f0f761ef44e189b5132225fc4e389b90fe6232c17e822d0bae1b742d4882504e21aba07dc0f307ba0f7c85e854b07c2146407d85030a0e096430b85390d4a48ca07dc0f307be0f7485e854b01f62b2c4768c7b209e05147a0814b020214e465f8bf30dea427483d86f31c7503ee07983dd07be42f42a583e10a3211c412c86170a7242740b583d118360cfc6a5867481e7196407d83dd07be42f42ea8ed10a0e435c37a846b089a2e747a084df02662fcc7f980f31c1e176c09340f387be0f7485e846b07fe0054307874913fa03d407989c9070a25ea37ac3df07ba42f476890d70a0e152c12c847308e23e0c5ce84df0b82163c86a8d07203e1d240c2897a8bab196407d83dd07be42f42a590d30baa1bd412c8ecf08e2435c56583ff11da31ec002904f1e820b8c0998bf30f72383c3ce47b987be0f7485e8c7b1e8204cc7f990d3209e0b8c86b81270bb61e763a4871785de272237ac3dd07be42f4235844d07f223b47a0841f0896413c09990d104620b8c70f8bf30d971b6c63b45d587be434c32c80fb07ba42f42a584ed0a06134c26a8259093611ac2268f41026604e45f985d508961a546e1904f150219cc33782e320f609bc394886918f917561ef90d31d4a3aa42a583dd21a21b6c3768a0913de16a4231885d106a17542eb8a170762262a226c46b089a00441fd465981f60f741ef90bd0a960f8428c86070bc6185c29c8ff30cb2141c0998f410d4b427433ac3df21a63fcc1ee90bd06060b8432990d103b605dc18d82ef136919661ee83df217a427418181331e8231ec868865321a61a7c7688fa5068203b43a18acb07be435c84e901f06a60f7485e84751f0619b42e68ba3030a2592329cb2d17cd10c64aa86fb12ad03ee1ee83df217a152c1f0851908621b6407d847108d6096430b85391fe617dc181909c8bef043c6ab86d481f710c436c83dd07be42f44a380fb12960fe41ff88ed0b5e107c008904f1e8219d44a4849d08c6218446185f721a208c4323879b005117de31b86590ca624e42fb89508ceb30240d640fb928e10c436c83df1d4a3aa41ee90bd0a96140c07d8949035a17ac38b83fb19ae096436589348acb0edc2e6867481f712741ee83e107be146427684d70a06134c26a894f0b52174c231885b10ba218c44188350912161c045814d0aca03ec49a87b903321e742d1c41f19ad15960a6815302b224dc8dc894288630f7c7528ea907ba42f44a9856521a6168c276850309a6253c21889470dea1c5c4a486a50f821edc660909c8e2f0f741ef90bd0a9606b42f58cd704b23e0c25b805d12191bd64a384d3129e140c276854b01f624d43dc91c70d4a25240d685eb07f6335c12c86cb876e173483e46a58b520f741f083df0a32174c24e846310b621744318883106a12242c386dd17e6068c086443192a615942d184d3129e13b41ef90d307ba42f47528ea907c214641fb846b07e21f8c67889450b9e17b430b8539129215644ab86db1fe6127c3658431021e215c3e088810f6e16b407d45a387be434c1ee90bd12961a943548955127e159c2e484750a523e0c2e68dad126a061480f456791da0bba2b2c3dd07be42f434f85070d7e1d042b283f919be1bd44a385e310922c547c185cd121a017449a456587ba0f7c85e854b08ea11ac7c185cd03fe24d46d0818524b5152e1ee83e107be18542a585630aca15842b385a323b2335c1fe83f900221c5c7c18f41219e14cc7f98133129625146b1869f0d7e199c33685cd12a224ec49a858900b624e48fd890c9ac7254c1ef90d30d520bbc49f47178b4615842b183f923b200440028cd70ace1594302860d07c214c429a8f4721c63fdc099894b12a63c1478c85991ac6438436d86a521be1c5c4aa4f1983420f844a78ccd204206640a989349e0b15942b383e10b46158c2b091d90a6214d47fb80111e8e04cc4a983fd20ae438c28c810d126e1f048998f0521c200c487285db1e171d244ab4f0587c21b6c3b390df044218bc33045a387ba0f842d1853121851c5e38b8af69de7) (q (ReplayFast.packedGroup 6 0x31c3268133026e38348658f5d0e92282c4f4843310a2214c431885d01a227cc2d4846281a3126c1ee83df096212f472489f9126641dc2e98489012e343a063c031015302a41ee80211d3a1a7c07983db20c902a61ee802101e63a7429d8fed2192425418190cb003a392418d8f5d005f1d244ea401d80420f740798e9d219214ec7f685370a96146408d801d005e096422180a925b63cfa017c5190a9603cc01083dd1d3a14dc29d8fed2192046c00e80c70d3e14143a086bf0d8a386c224802e818f0f7474e869f0bee043c36c80a904b214143a086be81531f1c46b87c50ffe0f742208443218a3cfc67390771d8a0314865402f82663cfa00ec0f300420f7474e853b1fda432408d840d083e14dc2a58519218e007479f85e1088643143f682590db6356c4fb85a513ea17dc0d088d7119e04c43d1888f0c8e1904110832f09420ad4054802f125e025407d402f87ba3e0405d802f018e022c04f80e31365031e2ef83dd1d1e3a4c74e800107be122469588651056406c42e81a508c60ee40c5806481530f7474e800d1a5600fc80d80d503463ef200ec3dd0042431c0798e9d0a763fb486484110236103429b8e8f1d26152c28c801b003a096406385a505a211bc60d80a9026625244a389370bee127423185df0dba217a00ec3dd218e107c8648441098243143f686db13ee17dc49788cf003a39a2063c3dd00423e0400d80f31d3a14ec7f690c90822046c2a5851908be0b4406380a901a1046e1ee811186064252068c02107ba3a74079841105a2103406880bd01f702cc7de40d180420f7486590c91236383c3a48932818f039c8fd8469079a32c2054c3dd219643240d081110f8e235c762402181e6152c1f083df0a320084238847508d607fc12c85cf0bd617b42f786170a6e14f47c38ff70152438407d843d087e1f9c86f87ed1e8e1b6c4fa8a09142e262c06889fb0d16169c4d985851b4622244978867018e025424440fb87c23924841830919ee437c36d8a2d144a17dc82b8221045604c400b80451e8d02a61f080f30a960084235847104b214dc29e8ff707be185c2f685eb03fe14646d290e501523924841830919ee437c3a489e913aa3ad46e6863f142d02a61f080f30a960084235847104b214dc29e8ff707be185c23a8519082210f421f87e71e8e02a407d86c705ae429c18190f71026471c96d40fb81e6152c010846b08e2096429b83e1087a437c1ef861703fe17ac2f68da521ca104429e8ff7087e3d1c05480d10dbe11d43f386a31d863afc2e783dd0cce1d244fc8a0b13fa28442d384a110ee13f2068c749142d02a61f090df083e1b6441b8dcd068a0874841830905550086079854b0fca00841fc843d087202a429d853704b2034434f874124e503461fc87ed18360ffc00a841f11da034408d80fb0462439c7fc82e30266159c49f411b9e3a3d347a58f4905c6040e36d82ef138d03460688f1d1e9a3d2c0818f4881a3034407dd05b20b23f6482e86db0266254a068c0d101f63fec7fc81038d961d9a07dc1331dea251c49c879523f61fc448681ef0ece017c7c540d187be2fcc8768bdf1de902a6079802107f210f420f88ed0fca0f847a390df20ae08c405490e10ece1fc444981030c8d02a607983e10fca3d1c01083f9087a437c476905704620ffc00a8f87087200c487280a90bc616642e090e31eba1d244f989a112f647ec02e8932815303cc1f08021006243943f28f4707f210f486f88ed20ae08c47618ebf02360f748718f5d0e9227cc4fc89a1141627f424e8db90b52174c4ab84630aae217a010c0f30fca152c1ed83e100420fec20884390ea2364c7a380a90c3e17b429e8da51fee48cc8728133129e255c37d86b312a902a605480f300420fec21c8751087a046c1f0851921c2034489b83e1087a437c3f28f471d863afc028841f09da0f7450489f513de16a42e9849d08ca217441a828d20ae08c432388ad0272157a068c0f300420fec21e83e10206437a054c0f300420fec21c8751087a046c3f2854b07c202a42a480d104b2169428185c71f0e437c87080fb02071b6c87140fb87ba0f8450489f513de25e42e9849d08c606148a9885a81a303cc1ee83e107be173c2f686170a6e3e1c7a390df21c21b6c5048a1713ea27bc2d4849d0d16118c4d9885b1b46218c49780bd091102a6079802107f610e421e841f0fca152c1f083df0c4202a430b85370dda3e1c82b8f4721be438411886db0c8e27bc3e588af23f61fdc5f5892e815313b41ed83e104b2140c7c390571e8e437c870823105c61d9c3f887f50f2a1ef477a91471fee3234810402189da046c07987e50a96001400a83f5002e33dc20c8e490c4e096c0b5853b0a6e140c2698507182e096437682b30042034414980a9051e03ec08182c3122a248431f892e85872ca416180df0172487c13640fb89a62cfc05a84c314523d0a054c6ed07ba0f7c07d8b3f015202d44c789ab1366130c2ac858913610a4e1ee83df1222256c49a896b0986156c2c4897681532cfc0bd80a9098a1a6414940fb82060d2407d818520250d260c290088207061481140fb84521774030899681a33d9c7c48f711f1a315c7c540218a9603cc67b84190dda14dc12c86270a76305c724825b0176131434c8293167e38f4010828f0546040c1c783a104d609bc33480d11ece) (ReplayFast.packedGroup 6 0xfdc2e184ff0cf2434c84e82e108ea3e0c1db80eb0165035e258830b09ca139c2f28d250c4e357c247405b80de12c41ee83e107be433c74e848d07ae00742d88c4921be438c02d80d704b206e41fe8c9b033e415c12d869117ba0694705893883730f7474e83e10c3e15ac2b684a121c1067e1f090df07ba3a741ef90cf07fa326c82b825b17ba345c4cd40d787ba11c474e405b87ba3a7423883e107be433c1ee8e9d00de12c41eb801d1892437c2d890830262067c7a3822b00b628f4810848d04b2035c30f8db507fa3e1c0cc825b030a256a06bc13100b60f841ef90cf07ae0f7474e801d1892438406b830b0aea04ac19d86ee81af0f841ef90cf07ba3a7403784b107ae007462490df21c61b6c2d890830262067c7a3822b09da15ac62b89e7133e415c00f892f156606e406b84ad9a06234a0cfc3e100b60f7474e806f09620f5c00e8a3d20420f7c867848d21c6312486f8c9b0d72170c30f8f8704b2066487081850ad63bba02dc3e107be433c1eb83dd1d3a01bc258801d21c6312486f848d1fee016c0088c9b0b86187c12c90e10ada15ac36d84df0287280c4a98069820a262a02dc3e107ae0f7c86783dd1d3a00742d89083189211d41f090df1e8e08ac7fb813321c60c2467388010f3200943d183dd1d3a11840008f8708e2016c034814304de17340cf83c71c89050e49a814312b5016e1ee8e9d07c2016c6f98eeb20ad0f5e1f0806f07be433c1ee8e9d055710ec238867880df01bc73b83dd00de3a741f083df219e007420b83f100de0f841ef90cf21c60f7474e8c9121be105c2fd91f7083e10fc84186271e8e0c0467382ab18d21ffc36c90e1224a342a13ac01d082d01be13a801d0b9e01bc1fb85c307e211d41ef909d0a0e434c17084ed1d523a940458f83076e03b426c901f033206146e0896f12e225ac4b985d90a9e127c25685ab189502ce1ef8ff3213a43541818cd321ee3d0440c85890f7a451c80f406f80de0f7c2e78ff3213a007413a80b306160cac1fe84e721a6413c31382df21aa0c0c17788ab136a088469c831a816701bc1ef85cf1fe6427400e8275097202cc22784531e82034486b847508e23e0c12c83d709ca051407681330b0a407a1ebc3df0c4215dc2ca901f06a60f5c86a40d187922902059c5cf07be09d400e85ed21a63c8c076901f0a2216f41f984b900de3fcc23a80311f060664068859f030a17a44b889590166041401c89348bdb173c1ef827507e642741ed847508e234ac00585df87be407c7c186a30332061417089610d760bba068c45d0c0a34ac06845cf803a09d420b91f708760fc421f862709ce138c1e085e908ea1c72037c5cf04ea007407585d507b611ac03745d58b7a170c272406f81d6096427f889f11ee06ec03780b28b9f03ac1ed8603038a02cc03780b88b6f03ac2d6c3db0ee11696099893884eb00741ee83df217a42541ed84170bf647dc83b86270c5e431413a80eb1fda470c35d904884eb12e46f184e708f215a439682748b130044695406f897a002c03784790022368a2c2c199030a24d22b3c937012a25222afc4bd15d10f5e3a483d68a9728fc115920a8a931eec07f45118a0e1a7c27144e189d6139434f8afe89bf02ac02044c592a2255c340893c895328040828988886310c44a744a18db6254a24ec74908e6281436689d4893724b44908639125d122605e82270ebd11ce50b8a030d9e274a237ca1713661a04506446591a6424c931446389fe117e18584e486f343f4639419186f216ac0ac91fd0fba0642220c749155910ce118822b20ae201c841440d85c6258436489bc87a30d4c72d43b989c20db21dbc3db00150e3e1818652870b1a7c93985c90b7e2e721b5cffb02663d2a1a4c0150a0e33941978a9723b10cbe28184728587235c15ac7c725b50a4e1ee8e9d002a004411641a5834a28344f3863d133d06960d289950c72266a0d2c63f0c76278a0c5c1a31301024e1ee8093219105ae39286550e3d04e621c83f90962325209bc3df203e3e0c0cc818512b10446075854681e74b6c16e87c281a32e9c0738da3077e34a2054c62f23d50086871818321bd007601080f307ba146474e853b1fda432400e80a9218e044406881372189034628c80f300420f7474e853b1fda432400e80a9218e0344088c3dd1d3a031c86286db022217da063c62f05a102a607983dd00423a7429b853b015200c43268e0c803b00841ee80f31d3a432429d8fed0a320074063869f0a0a1d041a09094818f00841ee80f31d3a031c862862f05a204de57b802107ba432c86380f31d3a432429d8fed0a6e425418181370952310c1de8759005d04de1ee802101e63a7429d8fed2192425418184d5219614647ae8749245a285c4fe88d90d522f52063c0d1003a00841ee80f31d3a432429d8fed0a321a842c6873d0e3e1c943a3834b01272ab484a401d8262007401083dd01e63a74864853b1fda14dc2a5851904b2031c86380fb218a1bb436d89e7026e41dc7248679096a12dc08d8fbd141a24bc6ad89d30c7a024c4cf85ff136504de00e802107ba03cc74e90c90a763fb428c8a2d144a4124110822b1e7e003c02240d180420f7486590c72192152c7ae874901a103ee31786951889034631b86db0dda285a063c54b01e60f740108e9d0a6e096424d801d219214ec7f683df0a32))) (q (ReplayFast.packedGroup 6 0xb8440991c7012e0ff403c904f05de042c098840c80e7007c03780ed0b5901a61ef806f003e03b479190d30b2a016c3538fc100e602541f983c10cfa15bc228857121a2045436d8068812b0f7c037801f01da3c8c869805b0d4e3f04170809707fa0bbc4dd897f23b2025400a801101c2246204bc01f0b2a025c037407387be01bc00f80ed1e46434c2ca805b0d4e3aa47528ff305c201cc03c809788d6067a03cc3e107fa0bbc4dd89c1136e26f424f84f9080501ce1e08571025100f617a812e803f0f7c00f801d00de00f402d80b300e6434c28885bd0d4e167c2f4807880e70f7c00f801d00de01cc1f8909d203e02cc86b835300b63f0400082e1013e0b4c4098819238e1f6c04b857709ca03ac7f990d503460c0c9308162812f01bc1ef9173012d02ce037807307e200f400e805b07be007c7e086a101a229042c984e71a8211442b880eb1e823fcc0e48133022901ce01e801d07be007c80f805b1f8201bc19590d300e6427422f84ed013e170c0cf90d70d42332c0758ff3034602cc2fa81c70e4d02ce1ef90d3213a0b8409b897f14d60bba04fc2e100de0f7c1a982d310321ef48a3809788ea3e0a039c06f003a00f400f83db00e617a402d86a70b7a01bc03cc47507be407c02d8fc11f06066409b818512de025404f891101c6257a039c5bd033e0c2c8f6403d803e0f7c037846d1f0612f425886070c1e407c02d8fc1033206144b78911012a025c09b8dbd12bd007e00e806f189201bc05984b108f6016c03c83e1003e052424a8bab0c0a17c42888af5028a051c01e82ab158210fc1e683430c4e2dac27581a51f92459c85487612109007e03780b300b601e400f8f991dfe016c7e68fc900de18142f985e50a221bb47e586db0285007e03780b30962016c03c801f00222b0421f88bb0f22189c31980d3065647647ed873106e6292c275849514c6014403985f102120c6c1558b7900d212a406b811f0ab61d8c25589ff130a26941ba88a485573ff40728472803f02cc02d806f00f2007c20f83f107e6103c18a8a4109ca39e428887ed02120dac1428ffd1ff23f5c7898fe71ffe039463482e106a63f844e389dd1a8a2c8a142c18b00d2073e36d81ce80d301a4501418b82663d22084c3e112a624dc07281a3204e459c36d902481cb3ff47fc86db1ff5007e05984b100b601bc03c832b0b62125458d86050be21bb418d801f12ae250449b894d0d9e04247fe401f80de0cac1b5818b00b63ff47fc8fe11e2608ac36d89e7133e007c072892e816702cc20b418b8316073e0998f4c8317062c4c2831b01ad062e0d181051e2e404c81189e10046289208ac05b129224dc2b3809f121a157c49e40b380de184c2fd805b00f2107c25c83f1087610fc06891f7028a189c271831b15e20f042f380b3022a3ebc7e78f99061200ba08ac31b022a062c1848981139a04144a0418ba0e2404c181818a822b0c6c7f38fff1fc20c045e040d7820e04144c040b380b63f348748ffd1e9a42242a581330acd01e629d80eb00f2481c20b862707e2139a03cc0eb0a7612c406b83f11bfe1392037c05b07ba0f7c85e83e12186007403784b100f23fb406b8bab01d6175405940d78836189c5d58650816717e40e7407982020f7484a806f096200741f090c307be42f405985b101ae11e408a80ed1a5638bc00980790d3e412417790c9218e31fc16e811b081a391c4da41cf98fe139208ac3dd00b63ef480d81a307be42f40598633020239e403784b107c2430c24a85f1131a0b4486587492191035e037805b233902ce1ee909500de12c402d90770992467423c406f87ba035c7f680b3003a0f7c85e85fb20ee016c7de83e121864324184806f01da0c6c0c5901a80df0f7400e83df217a47dc3178627082e01bc1f090c307b6175427384790e5a46da06bc0b300de0f7400e83df217a0f8486183db01d6481c094812f082e18bc1428114816700741ee83e121860f7c85e80b31fda03ac9038eb9082e189c2f48b3509cd02ce1ee805b1f7a00741ef90bd0bf641dc14a810100de432418480b30c0611e45f2909481672bb40e783a9135101be1ee801d07be42f425c841680b7007402d80b301d601ba059c0b305560f741ef9279217901be1ee80b300b601bc1ef90bd091a035c59a84b107b61754273889f08f23acc34f8d2b14860a14863807920920bbc20642ab87ba02cc02d806f07be42f424680d7212a3fb483b82ff081e0b4486590c906361d5401740d787ba0f7c05990bd00b601bc25885b1083641dc313862f2192431406b84e709c6425407585bd1fda11e48e184932091035e03783dd07be02cc85e848d00b612c41ed84ed0b8611e412c85010ad615b486386b90db6315c79f8953209204cc52180eb1fd902ce02d806f09620f6c1ef80b30556035c27683f707e213fc283819f19e2434c2f9909d05c20edc0ed907b07ae45d47f943d785fe2f9c409881921fa1ef41068d9719810ede1ef84ed1e820edc7f981450266334c4a68109126d0ede07580b681af02cc63d83df05563d0402d806f0962123c6c886050bd6034406b90d70b6e3fcc0a290d502663c2a155c0b303730074624419f8b862b4a059c06f01660aac03784b1003a016c05983f107be123c604909d0c0a179422e851109ca162486984750bbd02ce037801d00b60f7c19580d709da) (q (ReplayFast.packedGroup 6 0x3a740dc83e107ba3a741ef90cf003a36fc68b83e107be433c017801f21be45ac93c867317a6415a030c01f00c1030631d8a16810f3cac7a882291e3d01e62838a19035a0fe2037c015010d01761a982d2805f01bc06083df209e035c03c802f003e007450c90d305c6038c084868305de26ec4dc84b3096e0fec66b83f912323e0c2b2805d12c1042603783df005e0074060904f003e035c50c90d305c601e408440e380de03041ef904f003e00bc06b8a1921a60b8c03c80e302130bbc4e240e380de03041ef904f003e00bc06b8a1921a60b8c341868101c60bbc4dd40e380de03041ef904f003e00bc06b8a1921a60b8c6c8871681af01bc1f083df219d01be071806f003e00bc3f2807901ae197c1478c0f07c2437c8418f470456266c341868104da26644d083a50e2a3b82071c079003e19ba037c079003e19bc147811f00de1c54136406f803e00bc00e87e500f201940848439022a0ffc281825900d20a3c06b8c0f0cbe01bc18d814514321314071818b0555047e00f802f003a1f9403c8065021210e408a83ff0a060964034828f01ae303c32f806f0636051450c8745077644643ab80e301c1045650c800507ea1a4c5be86730cde0e2c0d34109803e00bc00e8a19051e01e404f83f91e8619bc6658b1704d9038e03c828f098a11bc15581cf06d5038684290591e923fe411385a481af394406b406184e2248c4888061122d035e017801f003a1f94624825b018300bc059c01f1b5d01e6017801f00f202cc00e86571b8603043f28c4904b5030603c828f07be41ec14a8fc1018212d426180b4818301e405982c90cae00bc00f869b19ae06d423480e0816701e401780b3002a004423480d7097e0304070c28f07be41ec14a8fc1016a038405840c1805e030406bc0e304ea038c06b84b5005e06e434d40e3805e02cc008801508d201e414783df20f60a547e080b5016212d4070c5f3091d02ce017801f01660fea06bc2c50ed102ce01780b3018310f474a91268167007c01783ff0ad212fc03c828f07c20f7c867907b0a06096405981b51a2a45da059c3df052a3f0401783e1219e007c7a080b31fe648cc0998daf1272089c82740b381d614e40e280b680f3007414780b3181e00bc00f83e107be433c50c90d30182370c03c904f07f60a3c607802f07be004410d82191e8218c48688dcd21aa08c436d899e8183007c017828f0166303c1f083df219e286425f83df051e303c869802f043608643188cbb21a21a6c86a83c7079a059436d82f3209e0b8c4e340b3805e007c1f083df0cae16c48678a1907be434c017801f0cae370c82782210ece1fc444982e30166088434883df0d2a434432190d481670f7c017801f0cae370c82782c904420a3c34d81b5048e4774952909c805f00741ee828f07be42f40598c0f20ee0a547de802f0762035c05c402f87ba425407083dd21920f7c85e83e121860a3c0598c0f20ee0c04060862f146a0b4418d802f219503061ee90c9051e0f7c85e80b3181e41dc18090c504d209bc6c280c081c30f7486483df217a0f84861828f0166303c83b869f04d24254863826f248e0306140904881670f740599077051e030484a40d7891a49f413640c187ba0304069c30121910306110820d16861ffa059c3dd07be42f41ed86330b624254316865707ba0f7c85e828f1df20bd43198ddd04420f8486186a10d3e43241d590c719f611bc36d90c5047e34d482440a381d6462a04fc00507f5025e1408b5080f30f841ef90cf09fe007c1fc406f94321fb2034c0eb016e17cc2f48eb880cf00742d8825a80cb13fc21d83f880b70304097401f87c20f7c00f90cf00b606e4037405b803a0f8402d801f1f8e0f7c867806f00ca2b04319908321c6019c96f8e7680cf0f841ef801f219e0074032806f087e105c03c8ac100b612542f886050c66420c7e38295175611ec00891d909da438c8ce862721be1fe43fe889117e2101c87285730e3e1c44870406580de11d41f0801f1e8e437c00e83df219e01bc02d80e1045a019c11080650d220b243358069083e16c4256825a80d319143cd802680cf0f841ef801f219e01a4037406580b6038400e801f045a24a4037809707e2249c2a683f3083e24b41f08f871e8e437c7e38ec31d7e0f7c867846107ba0004110802700ce1e5c3cc82b10f4246a445680650c8e16cc1ba809f0bf611ec18a80a3014a24ac2eb839b02a6161c44588870df221e437084fc813f088400f83e1083e3d1c02d822d004e1e64400800108c23e1c033826f124a420a04bc05b01c2007c116892d07c2437c00e83df219e01bc2d88921093618f448a825b068a005c1fe825f0bfa0b0410140698866245200fc069003e01bc00e809500d2007c076806f0baa025c27f8079033e36642ca8627082a17cc23a8ccc812f025407684e70c4e106a04ac0ed0baa12e41f8843b1bee139203cc46b00dd01a600e83df00de007c07680691b42434c1ed85d509ca13ac84e84ed07ee0fc486a862705c211d403982d3102244cc44886ad18261b64868866104421d9c701904e80e70d2c846903680d30f7c84e83df003e03b4037806921a600747914069803a1a8c034805b0d4e0f7c7548ea500de025c86a830300e60b8403c4069803a0f7c86a801f00b61a9c7548ea501da01bc79190d300d206840b6807317ce) (ReplayFast.packedGroup 6 0xe54020410589da0822081c30105fe3ff2070c5e316dd037e00087d081af475c0c040c18a6219e2049c41f1839019e2f8875480cb00046124061910a04a202fc42904ae301201dd1131c4220e2017c5272206471c87e840b08f6077200fc0012221007661385bb236604ba000c3dd00be00ec00e80ed20364254000806721960d4c0758fed07be42f401790c902361d2469d914b0126204c83b8519116217ec23d840680030f7402f803b003a42540758fed000209bc1ef90bd0c6641dc54e88f2803b000413783dd07be017c85e803b005e007c31080610c4e18cc31790772192431403290fb0ff21ff44488bf101821a343a490cb003a139c2768d130cee1c4486340c1800209bc00f86910ce5018600e83dd00be425403390cb00c241dc1ef90bd007617ec2d88e2f08f61a7c86480c105ea32bc77c857d20161272060c00104de00bc135834b080e1fec40d88b880cf0b4401d406180ca0f7402f9095168e00061ee805f212a019c1ee805f000241241ef90bd00c241dc319803b159a0bd446e801d0bf601ce627849517561382033c3dd00be000482483df217a018483b8633007603b416890952036432c16e835303f100061ed86bb14860f741ef805f217a018483b86331bb600741ee805f1e7e3e04000806120ee1bf41ef90bd0c66313c07383611f7a02f4140891680030f7402f806120ee0f7c85e8633007600bc000853b23ee0b4470c847b21963cfc864927914d63ef47c080bd014a1ea445b840680c30f7402f806120920f7402f9095005e019487d87ff224a4ac43fd4061803a00bc1ee805f00ca43ec3fc913307be42f403085dd18fa43142248f3e80cb0f7402f90c906024252030c3dd07be017c85e802f0b6241dc2ee8c7d218a201479f405f80ce01941ef803b00be141c86984ff0a0613b486a801f003a01cc6e183fb19ae413c00882b31f063d04030826f02e61fd43f980c10f7a225480f80fd24ba304c6a781311fe643447a18e090d2a06f412c4061803e19cc234806080e701941ef80670076017c2838503003e035c03986770e8a0e342538381211a258458c901f030a3e0a039c06507be007c06b8097209e00ec02f850309fe141c7a184bf04b2019c869826f050e05cc3f980c1224a407c0768595213a01cc42340d7803e36bc03283df007600746a7901f01820b44033805f0a0e434c86a801f209e05cc13786730cee192c35b810321a1030603283df00ce00ec02f850721a613b400f87f50fe61ef444a91470d5e3e0c394843480cf01941ef803b00be141c86982e12139017e06b806507be007c476904f21aa00ec84e80c121a60b7c02f8221003a22ac18182ef1fe62704075803d0d9e176c4e4405f803a0f7c032909d003e23b482780c121a60b7c177899100be41ec113806700223d0202fc3df00ca427400f88ed209e030486982df00760bbc4c889b9005e269c1ff8cd107f2005400886271f063d0410e823105ea4344509844b00be368c48c40d78076007c00e86a119a1030600f803b003a2862033c01f07fd019600e80d71b76007c6d7801f0076019c3f2810900ca05146248a190dda035c2fd810505de038418d80df026e0ec40608a0112a2041c4e840c1818219fc4fa863b1331030606089a0820b007c01d8a19005e1a6c1df83c7079a0afc0b2831d05e626bc49e89a9020e037a06bc03b003e035c3078b830b7e00746248105059619da082c01f0076007403280d70a060ffc1fc860f0229035e00e801f007601e4032867900ce1f94084814518921bb408f8259060a2eac2f981050c66201c7038c0f164a0bbc65c80df01ae0b443a28143128e25444a98937121a255c218894d0b5212bc2a8821682870a141b54105803e00ec0328c490dda019c3f28109028a00bc18d82ab026e005c84791191a860bb41de82a3135e24f4082897c826f0bbc07082af1552416c170903e823f007c624803b00ca019c3f28145087212d46e185b1034a0382084c01f0076019c3f28065005e000429d80e31892286437680e508f617cc08482590cf20a2425a8c4f1b8616c40d288091e923f248428f8909124162084c03b003e01943f280e301ca14ec50c802f0c1e140c8ce8b8311da02bc6b482ef135a269c07b895e81cb03ac29d9207082e3ae431384390bd2363c27340e38a7603ac02d40b38296051419c80a280cf02cc00f803b003a31243f2825b00ce01940718a5d16fa0fd41b6803b07b6136c00540e38166007c00e8c490fca096c31980e30202398c2fd829f2339038e00f801d0fca312405980670076286412d82ef0bf636e421c806514ea037c075812b0d26016c5578ea281bf2a6c07289c681af261c4ff8105129d00ee06b80df0212195c01d80e28213007c1f083df219e0f7474e801d18921f946e1806681c70f8400f83df219e0f7474e87e501ae038c1498f030459038e1f0801f07be433c1ee8e9d01be007462490df0fca3d1c1108daf0ce6415c033826f083e2d645d040df81ae0f7474e83e107be433c017801f02123d1c00e8daf1892415c86f8231131e038c33982b9050e08b406f891481c70f840848f47003e0f7c86783dd1d3a007462490df1b5e415c11880d708b6381c48a80e3210504261ee8e9d07c20f7c867801f0fc9038e149822d005e007c1f0808304de09fc2ee905681af0f841ef90cf07ba)))) (q (q (ReplayFast.packedGroup 6 0x45c2162c3e904e2408434f80f3203e409c0a981170a323c5c5d288451096446c89281f3202e1b5436c82c520462eb41ce42c58c6208fc32e87af1d110ace16f901684e34024138902302a6146481382b3204a0afe4fb88d9103630f480b42b3857e406c8138271204640240a9851901e6407c81083e70d3e141c1628f170022002c8ec901701d6107c16e82b2858b39345d48e64857f409c138902302a61464079901f057e2c2c81242bf8002146480482712046409c079901f084a054c80b8f3d20520b74813815301e6407c15990210a7200c46138e0c85673d7c7eb4271a012045c318815320420f9c80b8b13204a0b7c0f682570c5907b600087b282a740841f3901703da054c0079027060645d47eb415383da045c28c80f3203e3c5c0a9902504e2408c6188429108a212c8cd888f03e6409c155c0010db6307c6fc864084e30bd488b41539e2e07b417a9017022e40841f3902706063f5c0758539222e054c286901a82a71464079901f204630c4422911b20420e74276815283db07b480d9017055609c4811902706063f5c079901f0a32402480b902505be399478b82b1a0420f9c0089174855707b480d9009202e1464079901f20421a7c28382dd04e2408c7328f17002201ec07582aa84e30bd480b81ed2036408408b81db0c62476c10e824704e20aae7eb8303204d09c607585390a66052c09388dd1b7907b6804901701e6407c0f69023084a409c138902505be32b474642859a3e2f2c0f84271a042405c81383031fae03ac29c80f3203e408c810815309da309c0f18e0d2581054e34f927309d200c40a941eda0120bd480b81170a3203cc80f8631102a3c5c0f6902505be0bd45d2884522662af20f6c1170c6206b208bc519022e408c138901703da4094329902683db0aac80d85192026045c8118271202e069c80480f3203e07b4810869f0a0e182c03d831f01d6212c427832d1fad07b600780171e2e406c217822b03d909c61429012822f03cc80f90130a32045c8128285202e409c5f38813220643f44688270850b0a1480b42aba02603cc80f851920420f9c0e39017050a409c1558f17055f003c70142ab8002109c5d288171096440c0f9868717c50a4e21384fb120d0a16180902684eb00045fe41c7a02609d4804411781e6407c810869f204e045c80d850718f63c5c1429009002e182c0e3807a850b3c5c12dc22704b5045e81380f3203e146481083e704ea402480b8301050a3c5c0078d8304a6340416b90f71026002c8818117176d0a162138ba51c72205a13ad0271bca405a138c6d708161a2c87d41c7863e03ac4258fd70f8a06d60998ac4835b2c4c8104147966e1b52079c001204203cc81181ad2036051c31981c70b622b040ee841f202e40940da9009100e08841388cb5204d09c61b682578d424b020dacf17105208c43f888930369071e0e38147835a406c07990232026409c0a39025202e095c66c8ca11e2d096e4809016828f40840d6901b204e03cc80981472046141c791832b19364874075841f1e2e328c7eb822b259e200212bc3011a46328a0eec5111432357c69291f6828f408c28c85310a6e14ec7eb902703ba10442098257204a051c51290090456005c6e18f17020e12f43f142578002409c7eb83090a0e0e141a483f904b23d9425e81e5174e3e8a0eed0270a763f5c28c902307ce07248128a2504563c5c31684d51935072629b85310a0e0e1409c8258835b03cc81083e9035a072431981dd0b62107c80b8e191e2e279430686050ad2227c0758fd704ae40941708f7484af1a7c018919f09c507760e481c781e6408c81085190a763f5c8139017060606e40e341c9835a03cc81090130392077210bc4ed19b107760ee90270c4e408c80b830104ae3f5c6ea82171e2d095e1f380eb09ce13b46ca8ee91e2d08b60008a4c83bb408c58981dd2049085e007820d8502079a0eed027202e073e27d8cd88393404c0d690210a763f5c81383091472405a0e3c653204906b607990232012405c0e386330359071e80b900901e6408c81081ad038e16c420f81c9204a0b7c56f41c9837206b20e3d023201206b428c853b1fae409c18181b9166240920dcc69f06d906b60d69012836b191c36d9026835b08a44809026834f2d1c6c241a5873a2f1460240c1818210620cfc679082d062e3e292da828f1464516902681e7405c0799009028e406c0b2c0171439051e07990090c5e40841f381471fae05948098e19047e38a46828f1705ea0e9c18c833b1d1219743c0869f204a0b840cf4165a04203cc804814717363f5a0a3c0010c5e14ec1e991f7205211ec813814720263414147924e828f28d434f9025204e0f4c81480010602199423b40f3a042059428c853b1fae409c1818147203633a40798f16828f0004813853b1fae0c0c28c814720260db43508f3d2051051e1028af70d3e051a0b2d0272042062c0b2419f89f6334a0c5c8051e2e0b7c71d90130bf611ec3178af70d4240a40b6c0010cca493c58f88a682cb408481281638d3e2bda0a9c5bf0b3d051e8129013028e3f5a0a4ca930cc1051e18484fb05c6315c7188e2520463c5c110862f100a112428c86610db21ab490186d4828716348df4137883e1464195411f89f6494208dc2dd145501062b685690081045629d80eb09c904268a1820c820f) (q (ReplayFast.packedGroup 6 0xb0c762431583c640241969023000240240f181771c423c5c1188314865b05dc81380c52052405c16e8177192211ec62485eb0a3202d4319832d09da04e493c8494865b1334534886d05ea22c451b8ef883c7078c80d431fa02e0c7627782df247628ca0f1d00903c6000418ac8df202d0b560008c0f195e0a3c17a924f1e7a11ec5c442cd8a462e920f1c001016a409c0f182c5a04a05dc89c8b3d22d2446c6d9901f0c6633f20f1c2c520520b3478b8001016a05dc3a49139114207cc5f882d520460c1480f84f103c50c161108c0f195e0a3c17a872a85ab00040bb80b5102a0bd479e85190a46201480f42cd858a40a411081770462408c3188001016a05dc4508bf1059a1464291901f04364a7c8fb42cd800220cc8cd81771e7a2e9417a8caf203d0b1605a8177018a00c480f84ed1475083611482dd1c260cca0e3c011008a04fc75541a787861fcc1479125155505de0bb81a7038e404c81390170602004410642b59de23422158c4f305c61d9c58e8e250fe61b3457042938a4e0c2496d8be11ac10a462918e4c83cf387c3f887f31126225468f8c3b1825069e81380b52026406c0bb81a703ce407c007901709e20b320f3c00f03ce02d20d3d009034e406c8139013202e0c0405a901f0a46096e16e84f114d1069e80d9009204e404c80b830104b6069c811425b860202d431792ca83cf015c0d941ad84422cda0c6d2890169062e0008a6c82ef3c5c809902704b6402480b8153860228e208fc523084e13c460041178ce2172423c40f3884e0ed205ad017035a045c079901f2042409c05a8153023e076c11e91232046423c16b81771fae0c0c2958d490ca6107c195902482ef03ac79182ed031a0cd4095411f835a054c05a800f202e409c079901f022e40848098301023e3f5c29581e702ee408c32990250d3e141c50c866d0681054e05a9017204e06b4079901f2036047c7eb81532026168481184251a920b5c4164153a04e03cc80f811f1fae14ac80b8303203606b405a800f02a6408c2128c35035e212c11091251a19054e181800f1b06094c16b8d4921ee107c4098045238e04c4562411fa0420f9c0d680b5001e45d205ad017204e06b4079901f1e2e02d40a99013023e3f5c181852b1ba24b6c81191c7047e204c65e908e823f047c0d64153835a02d400b8f17202e409c079901f0602054c7eb852b1a8e204c14882b51001054e0d680b5023f005c14940b59e2e405c81380f3203e406c05a81532046047c7eb83031ba1047e813901b016a054c8118f17202e062c81282e1023d062e00090271e2e406c05a815301e6116481080eb2046407c21381ad022e0f9c34f84e709da02dc1ce89671086210400186bd0016004c7b283b100921a143448fa3053e30ca0a9cf1701e6407c213901703163f5c18181528317000478b901701e6407c810818b0d3e1a84812902905c2316427d8624831732fc81080eb022e139c27580b71ada17a444285b91b8d02d680d8f17204e405c08b80f3203e40848098301016a408c0c58d95232e40942768fd70d3e36c205ad017204e404c1808f1701e6407c80d8427016a3f5c0a9c52b02a6074205ad017204e404c180901b1e2e03cc80f80b5204a45f462c40b5a04203ac80b902720263c5c079901f2036109c08b869f09ce13b405a822110e2359205ac001202e045c81080eb0d3e139c28084eb035a409c809830101e60ac41628457096613043038dc70526004c05b8f65076207947d180b5051e452c1a59068858b408408b80eb0d3e139c282850109d6198c05b85e90d2a0962158c6eb1c163bdc05b418b81e6407c78b842903163a5a091c00102463162142c5e9016d095e00092a2835b4024079901f204e071c80b81ad20360a14812825703b6408c1588fd7060614ac59842b1835a406c158825685271ec48104257a012405c81381ad20360a1481282df01e6407c78b82931fae095c81182311c3e10a4365429385be0c0c2958ca91a9222ac40980231179095e00081c70c62402480b9027035a406c1429025022e408465f829305ea2a0412b8476852703ac1f3821d0256052c6dc8dcb08c50a1608b80f3203e4084791832b01d6107c16e8d491fad06b68139017038e402408b80f3203e40841f48293035a408c21282c5204a0b7c40182851fae088416a82f522fa36da16ac0eb1ade08743138ae4858b045c079901f20421a7c16e8d491fae03ac27384ed07da210c3df881b01fa1e7c87b41ada012405c14981c7102a0bd431881ad204a0b7c27d8be7102201b444892108527405c0e380f3203e409c80490211e2e109c149902505be35247eb80eb058a320481142c5838e18c48049017204e3c5c149902505be03cc80f8427022e0b1417a84fb05be03cc80f8427204229540328843107e206c44a82d121f21abc3809028858b0874095822102622d6a149c0f3203e408416e8271204608c47328c790d9a2e5a138c69f05a9062e180901682a7062c425411782a6146481382c5204a045c8118653202d045e13882932036005c368811685270b14812902704e2054c08b851901e6407c14985a11616408a149c2c5204a1464079901f05263c5a162d02704e2054c08b80f3203e408434f82c52036005c2838bed1b8a0ff403d90172446107c07586c31fae0b5c7af42c584e2045c162800f047a) (ReplayFast.packedGroup 6 0x37ac1cc455f855620621ecc3d906c105a6737829f1a720b1c0b4800a87b30a7c7d8837d07b1095e16e82568ab7092441145559d46038a08ac53b240e2e146278bab083e04522a8c9050719153618182148a9708846eb44fda4760e6227cc2e3081d138e41484df8fee0eda26dd10307191356137840e89930aac74f44c585ba07b2261c2df09de2162260d169077512ee88d83aa89670aac40044af8006210a256c38d0ed60eaa000c0011d5912ae0008ec88953000454744a18002239224ec001153d126e0008e4a8927000472a44898002322a23bc0011d1511ce00088de88df000465341eb800207aa236c001106511a60008d3c88cf00043d34463800232d222fc0011429116e000861a842b000410a44598002189222bc00117ed084e000821288a30004233443b80022fe221ac0011061079600081e48867000479e44318002495220cc00124f51056000847688270004671440f80024432206c00118e9100e0008c4687f700043a743f78002493a1fac0010eb900de000803687c300043bc43df80022fea1eec0010e650f6e000877287af00043b743c1800244721ddc001230d0ede00088a68763000489c43ab80022cf21ccc0010d790e360008be280070004001438b8002293a1bac0010eed066e000819a82e300040b8436b80022d22196c001229d00fe12a803e8657000466340cd8aba033218fc5070e960cac1fc85e320fd08be291822e862b141c7918da1070a353215fc475065e0a1c58c81870ced0ad6000859c8567000452f41dd8d4230fa0e4c1c903b90aae0008d50852303ac18d41e780021e2208ac06509da04520f1cedd09750306060841a831b131c34e80311c3a13b41a5870a82ef14ec32880eb10f5047e113818a816b02d40bb81e3023e063431886332046407c813852325821bf414080891c8a3c5c39c84291862409415a88450442446c6018eed20350636159902703ce0bd405a818d13ae409480b8291204613cc17091408523047c00b86d102ed0636813901b05220aac81281e7016a0bd4811901b11f2405c291818d203d0aae813901b0522408c0bb869d06da0eac80f4291823e05dc05a85a10e2647ac78b9025202e13bc148901f0a462422148c1e705ea06320f3c2b3023e05dc75b8398823f05dc05a9009063e40940f382f5204e047c31886332046407c29182be823f047c80f80b5063e409481381e705ea0a44811852313ee0dac46b411fa02e0a44811902703ce0bd418f9025023e402416f90f710262044468913313ee20a418a4291a04e0c7c08f9009065a407c80b80b50a46079c17a831f14de40920f3d009063e40940bb80b5204e079c319901f0a460dd48139009071a408c18f9025016a079c0bb8633203e148c36d82911e2e405c5718fd7023e131c10c81c7053e107c7d184851b362114425919b111e07cc15541e7863e4094813900902ee02d41c59009071a408c18f9025016a05dc08f901715c63f5c16f8caf0442484c77c88dd1c423c5c13081e71ce600141ca438da012047c0bb8631063e409405a9027065a0e2e80f8523043a0dd61108b1c863f078c9608177204e402405a84c70d3a0db480f901700623874276834b160a326443a42b3a582078a12dc52504b5047e05a901b201205dc813811f05ea0dd481284ef0566407c29183b501e62c1447c841f1e2e21b4811824911a218c40a342b3a04a409c0bb80b50c663ac418f90231bd6232c1598aba863f05dc31980b5204e0e2c110831e871705dc31980b50cc2107c66d901686eb409c08f901b06ea407c05a852305ea0e341c543ab83c602d49608975075313b4018438d816a148c0bb838d1e2e38440f180b5098e4b0434e80311c3a13b41318d87118d0e3605a852303c60b34425916903e6134436b85770e8e1c146d2902886eb078c0bb80c52581047e80d900902ee02d41ba8221023e40941c6901f076a03cc2128f170492408a1c6c177016a18cc18f411f816a406c08f9023071a407c1cdc52316fd0e36804901b06ea088405a81770c663be41c6901707363f5c18192ca873702d402b8395026213c408d4395824e44f4095438d853e05da08fc0b502ee205478b838d023e407a1c6c1e307ca02a49604375816a05dc657901f0a460dd41c5cb7f20450dd688a8176851715546e141e383c63bac145901a858b13c491d428b800202d481382c5016a409c0f1828b203e148c1ba8bb920450dd60bb80b50b42047c78b428b8002078c05a902702ee386478b828b204610bc59e911b09e20fb2145c17703c6386478b863307ca02d488b82f523d640a414583111fae0dce29382c2851705dc11f91171a0a0e9c80b83e50c6647ac81482f5051607f41b382d70f0643dc32e88130db2234452b43158a322b0478b41e3800202d48139009062a40941b99023114e1fdc36d81e306ea407c1488f1700220d221bac1771c423c5c118876686e7402418a9025016a409c0f1832d203e362c1b5d16d1b650cb60bb8631204a02d4624843d0a322c741108caf1d62198218ac001016a409c0f18315203e148c19690230d7a466c6188f1700222b1a1a4c523158d0cb618a901f204e405c05a81e30a4605dc1f1863123d640a4804832d05ea476c147868f090a0a7c7d14341802a11d4603432d816a148c16e80b514d243dc27688130062234476290288587))) (q (q (ReplayFast.packedGroup 6 0x16a42a784a50b15135626a8c148d030b7432ad26902e517d629d8d4e81af3b6406b45cf99263eda2deca2718e510c61f18668856b00f415a80b487830d8c417870718290ebe5f486551b490eb61b1878d105d0ad61028363105e3054090908d05720a8c1d680d6814f1a7439c83ae810f13c4104403d807a021c2188fc9045224047e640878b7a3eca01ec03d056a021c05380eb098e1a340389226810f1a0407586a1098e013415583c1100246a434780870b9e48d47f985f517e62012347c04d213a1a3c35b9226856b00f415a86bc8d9313b418542b5856a010c7e38fb305ba3f341228d18856b0134155881910021b2415a90a68d93013415588190fea000c55186c780ae21d44278005212a1b1630b90ac8d7b00f400286a90d7a3ef450e8fc08d7b01342e786a9009a0014155800307ae206443a87b70d7a28748678f41213a31ec27683a48d7b01341558801212a4b7c86446b78bc2068c14a92448d53015c86780bf214d1a9e2138003154e210c352c5191aa6295201ec03d014d01ee00886a1089a3b3c03d869989fe1692348c6a10ca214ec2c984e700c202dc6b683bd16991a060638fc08a6b1a84328853b0b2614d457245f59e8228d4789403d807a17d402686808d1f173c79a4681810e173c7a64639a326206c09a408787b643f496f403d8bea00f4043449b893618e4874403d8d0200f4346c04d00e21a3201ec03d0d011a2616e8214807b01341ed87a5090a00f221dc2dd08751a063408431809a0f6c87e84308d031a84344868115ee3fca346c6391ff91a2602683bb0f760f9c0808a350e5a0b747c1914709da139c3128bf28beb17d434480711fcd1a2602683db0f4a100448f803d852a3154026848515e6179c28c803c8beb17d42dec5bd215117d604385db818e42722dfc1a31d0d145685e8f811bda3cfa043c0870a2916ce489812e8a2b4b1c85382cb87760f6c89290fd056b04d48714087810e029a041cbc90105029e7e68de51f65021e053808681f7161409a90ec814f01341ed87a51b3a213c242829500e2179c5798d9b014e3ff417a85192305021e07d82b5258e021c7e182cb0b763f42165c3e5258e02a46f68fd31f6a17d478840dd801a1784402888d0bd6037424a4087856a03ec16585151bda021c2df45158b7a4362165c2050b664b1c84f83fb0b0a210c86d83270062118423a84ed07de42fa15ac2b501f6053428a8b1910160d2c1478fc11f923ecc6f68f0f013a30147e587ff224a0b2a28ac2050a2a2bdc7e042b581f60ad4026918f10322c642de834b215244ec87442b5856a08142d9caf70a2b0a1c58c880b1bd21c6415186970ce10ad6026918f1032427458c834b2276435207dc0fb1f8e03ec15a8f930bda3de2043c205044e021a15ad0a70bb6438a07dc0fb0d0e0ad47ad8f83231e1a3215ac0fb0d0e1a2415a868e896712cc65142b59f9a3ecc28a8f990d223f2c16f8e43056a08842d98f0e8d233f341f180a903063f22347cfc10d1303ec343868904261a3640c88010d1a10c621890a925be43a2346c3e319d202a42e78f351e96276c7a6468b851e49c2344c2131032053486a909d13b644ec869834b0c171a7470e45dd87ca02a207dc0fb1f0203ec7de80fb0426206484a82dd1a324322165c69d1c3a0d2c89d8fcc81f71a241f28687059617747bc82dd09360ad47c88f090c5e112440285e10bd647ac07d84948bbb1a1c1f290a70936182c2eb862f23d64382165c68905961a1c1dd916914b50b2e34383bb22d20f5c3db82ab10320b2c7bb84f1074b0b7457742cb8aee0f5c88d87b707ca13c41f78461081a0e9416580a91f66126c7e443a594f6451a165c3e50bba36945f487391a2619bc1d2875b0c0e0b2a344c68707ae1edc84e82dd1f06451c27684f109f600c486d4687809a4932341c3e51f1202a47c54681809a114233fc429045637ea33dcfbb07ad19d616f83c28133149417f80988cd714942b6466981d2461232fc2ff03c9197627882dd166510d618084348cb33adc0fd86191a29194e025804d1ead190e06a80408bfb1f1c562407580ea17f2320d19b144507361de81cc8a971fa400680d50e5a172c077826f03f205cc1a587f104da38cc87e828f027a152c105463d976248aa31dc3a9228d18e616e862586020852310c67b0fdd186e8cd916d0c2d1616155881905be16144234617960a30ec684461389da31ea305c3bb0f760b748a384ed09f600c487945dda3d6189c018873909da17742308d130cde09bc3248c2f081d17fe01884ed160917f63d582688bef012c22845bf809a16fa29ac535027e01822fac2df056917c617f84348983130426745ed809a177a06cc0d90c3248622f4c04b0bbd179e026822c8bbf0aac93a45dd809a2d822edc30103c9175e27d840c8bab012c2dd45cf844e16fe25988728b7b01342ddc2ab1c0916de23a81de8b6710fc0e345ad820a00c22c3c62722d222d226fc4df0ecd0da61d8858703350d561b483548b5704c408d45a581d63b022d0c3030989101e14a84068b3b0eac16e87eb0761161e8928a86878f357c903807f21ea038a132cd39053e0cc469783bf078e0b041b282648b0b2e54207457d853a09022bacb7b1892324425a8d808adf0c0c1b5456d917e2e820bbc6a102ed0a6e8b483b084870a6c121456b85be159e1ee8ad48acb) (ReplayFast.packedGroup 6 0xf5c40088190f6e08942c2813505ba3e3431d90ec844b0f5c3db8f770bae42ac0188739044a13b43248c2f228d014e0188d1309da2942003c007218602d401e80070182022c7618ebf05963d1c1138427144609e48cd879910820aac8268c190052009c52a83eb094617642ab85af00a648dc1548cd48597429c75b82cb00961a0c7c3422580621ce42768a510cdd06361558a2281f711843ba40c1800e03ec060818d2186031c85e418d800e02d40c683e5015208941e98103084108961f280a91e8e43841138e43044906367a08a23031a41347c1418da0c64352060c007007a063486190bd0c5e17842248805091603020c6c03d01f6001c05a818d07ca18bc2f08449100a37b4054848b05de0e240608f8721c2144c16f916e81831a8406083cf0b1a17140b5418da19e0f9c3968f83219e1a840b0830121a9058616e8acd21ee09bc40c826b0f7a1f6c1a591471ae645ca07dc0070bb6429a003c161000e02d41bc818d01f6012c771843b09870c04210c8f304de29146f982271e9503ee8c78801103203ea0c6c4210096063421dc8491f191086771918f1032200415c83d5826a3d321bcc63707aa012c2108ce918922124783851906f2089c58e4421a1aa418c7c143d588420f5467484ce88470c0453743d587c60f52210c6a30c6e1084025884906f1108634e83e311ea0f568c2843a86ef0d2c8998b5484671a7426380311c3a1354276834b18e107e60258f8082c30f5400380b5007a05840fc8f3f0572012c7c0880b04660a3c33a90c68467063486441f98dee16a402585cf0c262b6c33488131032204487e8841226622444818d551ab23d2c16f84c300fa108c68d81f90b0215ec21083770465184e7838f8b05be089c24b45a9898e463c3fa88011032162c51182d3108e0b5c26a8f4a82c3001c05a83d50efa00f40b08fed0b52012c3098f808b53463c3fa880110320b742c582d282c3001c05a83d5007a16a402586550d0219a41a581610c822c647c646818dee3adc3408683801a035414385ca8d032044448913310321ef47c582df054919a6169884714f5195601e80070b9f131c34e85cf06963872320c1350a461e12309c00d007d173e263803109aa13b416b82d303f2206413788411cd6344a2d4d18f1be9162e1a5826b04da09bc14788b289ab1a7439c8e1d0d820d7c3758658894b0b7c50743d5800e02d41ea84a5217a3cfc1f282270152431c72190c8894b129426a85158c5e4aa226acf831e82202c14783c385ba0f0a252c04b094a133e2c282b91e95129602585dd08770ae47a043d5800e131c05a801b07aa42f428a83e51bda02a486382ef0a260e2416f84f322f10f5601e8007016a018c1ea843b0c6e0de47c184ef0c5e48ec6fa443b8876001a241c003247910ee67980b487ab00346f6803f1fe50de63418f828313005450e4157a12a021e4248f76800f001c05a803d1fce021c84a83e3215a06244008d61044e461479a40879fce13c40ab909d1732021c614841f00963cd47bb874d0fd2095406c415787ca02a485581570bae089c7bb8ded1e690ae68c78a2284f319045d2409990d61edc89988910549001e01e80b5000e42541f18849230a3ddc79a90ad044e2f441589169215602a42ff909c800f13c404c800707ca4274043804b1eee00fc41e8f34814f210452a403f8fd203542e58279014e04f401f40a78fd22d747194087810e42b204cc4f1215a026484e83b3010e109c0258f350e5a3dda04cc4f10c5e48ec05487f51002232c855890305c61d9c3568f3504421b6441140878a46021a01ec03d016a0ad404c80a701d2173c16e82b905fe43dc40883d518290ae66498f9c814f026401e80b5056a03a407680a71f6a3e6c16e82ff105e0a3c7ea8ee518e5029e15a8057013200f405a80e9000a3ecc0538a1d09aa12947e240a79f2e0b7417f882f21ee0a3c40983791f7d026601e80b50242026401e80b5014e01246498f88814f0ad4155803d016a026421d80e9040a16ec4178c150b0a0ae415180a722b6400a21dc8fd0556200407485bb105e3fa41478c732171026601e80b5056a026490e80ed0b520aac40c880101d203b48ad81352001026601e80b5056a026421d8005143a120c26780491f05133e01e80b50906133a21dc8fd000a287400186c72139026601e80b5056a026421d861301da162a309c03d016a0ad40768c93216110ee07480570b7a184c649843b1fdd184e6499098813300f405a82b50132487407680990b17162c2d4c0491f0d162e15587f50d01026607480570b1616f415588191002015c2d481350132397a2dec0491f0116a600482ab0b0a200440c8135218202a4866458b9fc63dcc024882f051e16f484d44d5807a02d41f184d48b0f184c53444d586c620bc60a828f04de3f34180852321f629143ff8fcb0b0e47aa252c30105ba43dc40990fd1bf9120e241809907c63ff425286691e99129660a826f105e0a3c66a44838dee148c252919b22da084c6848d9b0c2e2c14268849f090600542a985a71b1a36242c544a590021292267c2ab1002135416f83e3094a435405490ec894b0c046fe42f986aa1fd2112c0c721c5088e16e84f106aa1fd440c833302e6089411182f886ab21048b683ef07da133425284ce85f343dc16982f906a9056e0d0815a8a9f1fd432a44a58ba2)) (q (ReplayFast.packedGroup 6 0x36209dc059007a021c09d822906661fc487e87f5029203ac105815788ae0a3c4058f60829308a41058457051e03664058f8680b3470c01ec007215201640a4803d041a03b405a85bb059638143cc80ed0452001408080d91e6a496477a85a3212903663f480d501b2172c1de826f2492414a012c1330049016602c822302ad0166111820d046606d40a4909d044608a402c8f77144606cc00a879924b24252111c20d036a28a42ea80b48293021c9138fe7029208340da822302ae08ce35083e71eee0de43968f3484470f9c01e80510baa02d4108c597044a36b2106c087214d069e35086510b1a14ec6df8698829306d40438149016a429c7f385f52139052691390a71fce4274350853b09ce42b427692ab1c0a210c62b845721560164283839d2129035e22680311c3a1ce40ef861f0a12142c7b481c50ae6098c05c408781ae00f4003808702920bfc08084c705ba470c07790f7105e204c14790fd18e643a20a4c009041a4a540a4814d041a0b742638df508ae152c7c440d7836a021c26380d70202324c07740d7836a021c02b9095244a42b411485bb0562012c21d90aa810f035c10680871dc6035c00381499e92089c16e81a70665021e06b8007010e08348624087810e052411484251c0a4aac8cd88af0c420eda0a4c0d7000e1bdc7658ec705ba13c46fa82230f7a45b488082aa810f035c10882290292014416e84f116e2021a0a4c21101ae08cc1088e0519260522108c0d7000e434410880071d8e3b2c06b86f705ba13c43ef8222810f24040434233845224047c6421187ca08cc113890121d1071e16e84f116e104d61d2835481af04d406b81b50b76324c05a804b212a071c1084255824202d2119cf890e5a3d22108cbd700b1035e09a80d7036a071e84a889909da13bc01890aa836b001c8544149a09a02d206bc0d7026b3b8c424800721523ddc09a8f3481af035c00390a9212a016495584f110860e7206bcfe7007a001c85481351e6a131c06b4135992602d402582b881af42b484a80a905f2315c85540a98d3a00c439c83ad1c3a0d7c32c813d1dba04ac00e816a813313b42798031218d021e86a8f4d1bda3e3202cc0871e6900fe3218c10805f107c3644007800e00fc01780591bca438c07581031681016602b805921da432416f8d7521aa026417f8e610a4a161c7a64099a1da0b7c1538df509e616143de916d18990166002830100b235d404c861b1139026626390d305be390c71d82211e8231ec22984ed038e4b9c7f9405980ae431c16f89db1c8638ec40c82211e7e45b402c8db3217901663178b7708920522017d0ad000e00f401f802f244e42ac171820500b235d484e83090a5638c485382ef05223cd462984d718f50166054813504a900be85686f700b235d484e8523215632cc04c886d005e489204cc2e3013232ca054d09d018e0aa201fc007000a00f406b803f250a06d487180eb01da02d408182dd1bde08841138f4d0152432410884571f1a1fa406a874d1bae03642e5841f0c9e0cfc1378a8909da35f2108c7f5100220642c590f8836b379406b412d883e39fa054cc7b0a0e438a01fc0d7000e1a7401e84c7007e02a40da873900620eb47ca850901de135411980cf0a5a15dc0b58e0d038a04b20dac00701ae00f401f80a918f613b428f8df5199e0eb41558f8d009602d2054c05721920c0444e916d0bfd00fe00480a9007e3d0411381b4807f015c00480a9217a43540028c7b09da0b7468c92e710323fcc48787bd01d200fc8a38f8281af001c00480d7015242741088f35244e42b451181330bf9095684a8f35244e42b429582788423001c06b80090152427401e813518f6141c8534135a43a053400290a7212a489c85680eb0a560c2409a804b1eee1fa406c83bd04aa37846eb828f026238d209ac135154e0f7c06a821085531aa486140d7800e0f3c15480d707aa3cd221dcf7708ea0c9a1eac0051446466c8b686c4879f0eb406b84c7000e001401e80b501de1b1c01f80030597012c7bb42a980b2001a06bc00701ae001c02b90bd0c5e4a1206bcd752139016602b9094800f001c60a882f05960164137828f19aa0aa202cc2cb000e00f41d682ef14523b8c1d6851306c620bc06b8c1504de053437b83cf00b2379487140599dc6053402c90c70e1e32746368fec80b30b74278865d1bea103c4df87bd0e5a03e407f822300b236321e7d0bd219e3aa475282228597001c51482cb1dc60eb48538f35215642b411382b08597001c60a826f105e0a3c1658cd51e690b2e00382cb00790be653984f121650b2e60a826f1452053437b90a7212a39c473a84f1059642ac17c8824859742541b18a2900620f3c51490a709e220bc14782cb1fce235485643cf971e164439d42cb837628f476c813d0c31035e2f08ded015e035a15ec849044b2cec2e38d66836b240486a40d383760af2043cf771bda4272003c0b5000e3b8c04380d3009606d41138def060210ea0dacee30595034e1558a23079d021e7718f351446115c04340c1836a3f9a003c0b5000e03041f39095044a3cfc11380d31bdd089684a872d1f02012c16e86252191030600380c1016a1a841bc822505950f3e155880110320f521bcca2304f2210435242cb9e6a0aa66f28f4c844b0f9c39681358d420b4409a804b1eee37947c641358556) (ReplayFast.packedGroup 6 0xfda050c6331ce239d48568005009a068c20983db07ae0aac42187a5238e44cc23690af0d4238bc28c84190aaa043417a830705ee11ec243847f195e087c7248221051e107c01a848903de02841f583ed1e6a0dbc06185af0aae1ed2032c0651f4e01940eb800502923f347cc81b70c5e18cc7e481831f5d05260328fcd060605242c084c51f9d05267e6855b079e3f3a032c1d700ca0524002905d20923f6429d81b70c4e18bc31984e720b240c427683011b2a116c78e905f010e05d429a4149a0ba0c0c0a490310bce02d404385fc829341741818101000a083482f86650c2610cc16a80b50a32088471785b10d3e052420f905b08c64162106c0050d42021c7178323016901960eb800500ca0ad414a81770cca116c06f8301020608a41c981b682ef3794878411586a60f82032c20d03ae00140bb908920ee3f8429d82912116199408a86270ca2139c2bb84ed07c201941a5841f04da105c147847b07ed0a4629d81d7000a1a846a785b682ef18cc31b817704663ffa0bbc63302ee021c05a804d0b0a03147fd420d841a422418184c52116021c05a804d0b4508360eb86210c660a4405a820d0c6f199412b43cf8cca15bc16a83b706960884532420d8202432c878820d21d60db434f90ef05be161436d804918f23e3c0068f4e841b18cc1f2820c8523075c1488519079e17ea310c0050d4238bc28c829105f7021c05a42918c6601340d183fb0aaa10641ed884308f6121c23f82f506060bec3d291c71c9232bc10f90c91dae3b4c086841f044200d414783ed07d612247a680a10b5e155c06182908c370c0422d4613809a0d4c23345f385a616a689283b0879f124423d83ce83af16a426381d7036603b407580b50be6489c83890af1f6617fe2ea90ac8be717cc7ec8f99255a388c7f645f38be63ebc7e78fa705fe13122f9c5f3206217f61ba905e8be701341ed83bb21fa44942f985f586a6053a2f9d2352115176e845865f1f1d176631790a88bab0c2422d45cf8606131633284c486eb0bfc22d41d78b52131c1ba85cf207e3d9c7d3905f009206cc07581d71fb206141a981a302e1173e1ba85a9036603b405a86870b9e03ac31983b90556088c878835305ba30b22e7d0af1f66172633285bb88260eda1dcd2ad04ad0dd631985a9098e06cc0758375244e4ab412b8fd886eb06cc69580b50b520dd481f8fa720be01341a982ab103234ec82e43758c660ee42fd847b06ea3ecc7e782dd02da3f321bac8a906e916de328859300c24814350853b09ce19442c681750a2d16ae5888f288b47168c2c045a98366156c07680b50b020134075857b0b470aac40085870b1740fc91a90308b0f001c844822320e116067d780071f4d15ee7ec80071fc1156e31982d08aab10645ba83748a970b8481a454186960daa28fc35306d5044e0c5811303d913861a9832c80030c0c00044d5801e3292267c6a10a7603ac3288d4f0b260184902817506522b920bac6a10e72078c350817481a3104406844bb84022dcc1014279802e0a046d791710ce20b2471f409580fe03ac29d8c4f240e02546af919d0be609e409444a389760fb2229c72909d615dc38641cd8a3210ca059d2af073102569038b8501d614ec03f8d5f012a018405981cd029510ee30686050a623aca20dc46b07f10f561718b70879f0a3c1ba43c7860610621d2c89b075508ce31992070a76313c0758495175613843198232870b1bf431983e5050218b48c486710ce617240c3910b0e890de60098d2a86ef118489f43298a7603ac03f8d4f0d2105d629d86510146353c48981750e4108fe16f846e8437459488b821b0c5e239c2aa92068437445c317823f04360e9c18c8335050207f2191c51908310c3600a85b685f30fa417c40698a7601a216dc50707090b2e17191ce80f703ac03d42b98c5e196a158c5e314c10aa62698540800f07a4003429186460c32144c4f3195509e65a58144819b0ca4066424787560ddc0f342338a7647dc20d8095078d01e63178078827318bc09c40738a7603ac039422386061a22106c62d0293239c317869f041a196c2ad83e701da002c0a485370b2a13820a4c259029200620dbc53b00e701cc8fb40958a7601fc6af809501c617cc0db41578c66055a106c6f119d6091c65741b78512163c5c14139989232442838537027212520c9c2ab08d9055e6248079992214dc8ce8eff092a12d403c8b7a829303b430181930b1e2cfa09dc571019100be8b68b91005e3dea06bc00720ae015c82480050c6e04ec0a492171fb205340ab904f036e3c7464d833109da41743138cd90602416c2f380d71f4d06de003905d0602328c400845717ca3d9a0abc00720ae015c824813b0292485c82e8c390602148c122886d07b631943fd4149800e415c09d80572092052482781571e3a326c0dac4ed11c241720abc22b052641720a4c2ff000e015c824852500b22e4420f830b09da474a09dc007207d00fe002803e80b3212c88187c5144100f616d81b6800f0164003803d1bca43a206cc1bb1db2477a043c0ed1451016609d8059007a021c35080d904520ccc3f8910303060b746f782f5029214645f98e65186a3d3477190c88293139c09584ed0b55036601e8a29016a08a419987f121fa1fd40ab8aea810f021c114803d06661fc487e87f515d6324c14780b508ae))))) (q (q (q (ReplayFast.packedGroup 6 0x51c1818a38828f0c0c063862f07ca321c31c88f311b20edc13792cd1be608842108805089214640a340d1812a068c0dc80d122c1068e04a81a30373000493c80c702a9068e18181ed012a068c31783610001068e0b18138833f4ab421a4175a3261fdc1148d1d0d1607ba04ac1750602025431c88f304de0a041db8acd259905d6000810d1fc2000404a830324f205540ba854122c105d60009279060607b40abc2dd20610556332908a821b18cc1b0404586a60112068c34b0add0256000927902ae05d4068857b02aa0252068c00124f23fe42bd8fed021a0b447fd821701a105d60038301010e23cc05a8be5050217dc7b34157800249e40ab8fe1000249e40438303016a05d48188a6b22c23dc41a5804b08cd05d684282dd159a43dc1378811059620748434157800249e47f0800124f2021c1819077210a02d4768908702ae3ca41708be71032204422b91331c3e319a0abc001087e3b8c64d850309fe135c0cf4155850220720a8c74902662ad209cc2dd0a95019e7ae806723ed043628381c901a3005c1fe8a7708720342056c2ff0a3d01ce18c81bf030100360568046800300347e68073001a3ecc000810d1f3208cc0a98fae821b00347d980010606043400681391f9e3ecc1818001043638640e68068827300347d983030002156c086ca391f5d023e6a78597075d003600680738002005c1f28e02804b0d4c047400d82720034012862f00e63ff2012c10d052a009409c800d0c5e00040a983f71a623f9a012c10d004a0004857815321e104e608681390bfe04e41ba810c82730004006821b004a043485782ff0a3a176a086c0250002003410d908b14d63dc4024819280cb004c13f8c36804b031c006c065021a003487880010cca00941cc82210796084c7c6410d80ca04340068205099e3ff2086c087016a04040268065001a42b4081822c812b3fec0e78ff880cb01940068001012a42a48578025044208ac8b880e5801e3cd204ac00d02a60002032c00d040a019404a84cf1fcd025600680870bda02d203cc3e51e261cb47b04065801a021c08680b4801b003403290c9000243c433290ad076e0e641fd91e7016a01241bc8f8c80cb00342ad9088808b1054877400d801a0004022853b00ca41dc842907121161d2423686650f7a100c8d18079210e11dc17a80eb0a7604ac098907109f6330203cc66520ee03ac29d80010d3e17e4273857709da1c340a8872906ed01963198ddb00d10116006804500ca3f848429071210e077484540698c664a4c2fd4065870a0002022c00d0d3e06e47f0907121161d243328303071a0ec42b7843303da23440aa83530a320b5c36980b50db203b422986c0801b0034022853b01d6353c29a8690808b156c7f0800d20ee0c6c8388303010e421484386db0d42000405a804d0346011479484fb175d011600785b517020d1c3f686ef049e0112006c087016a0134350800d06da41dc8428f2907522eba006c0b5009a000470c90770e7200c4276837716c10006032800d1f4e00043178ce9027202547e68f0f1f963e6417180691f5e089c6f84069801a055c000c065000216047e7800d1f9a3e9c7e48faf045219941db91931ac23e6403f8f0f19463eca000c0651f9a0194006863303923f2c7e48065001a18cc04a8f9903ae3f3c16a8665044200047d9406580ca4174006806900ca10f431780951fb205d418481e519ae3d9a034c06502ea40fc180806908b6417a034c17500ca4164102800d065215ec768905b0db640fc18082050b161ffc87e81f3071a021c36980b50d0a294a032c175001a01a485680790c5e33a404a8f4d0206019203cc00721e243a4114802480d300340348079189101a60ba8007001a0a4429d80eb00fe0254791862709ce140c27f80b700d2096407284b509623d0a148c007052202d407682db05ee3f9c30d8ffe85b707242838f2305b614c429b84110836096217bc5d5000e43ac8578f0121dd0a46003810d1fce3ffc18084c482eb05d482e8175001a40c431981d7012a055c82c86330392416c82f903f1fb2077618187490cca11da0ebc63303ba00320bac175001a075c8448157001a43c48568633039243b4874866509c638847a641d7801a42243508633187d05d60068175010e075c317843d170a055c838908b0b9e3f820ebc175010e03b400681d720e2422c84286650b9e3f8429d807f1e463ca4111c4e3210d075e04380ed001a08cc42481d7215e083647e829083af18cc1dc83cf044601247c74175816a013400681d702ea0bdc10685c92115083610680b485ef03ac350836d0b0e15ea0ebc04d0c5e055c04a81d682eb02d40068175062a0834838908b210e0ad633281b6841b0134006863304663884731828f041a42bc148c3dd08d9083631983b90c6601341818d2707b505d6026800d065205d419486a10c6638bc71081c90a3208347f3849d1e69083602683c70ad63fea0ebd07104463f820dbc35303cd05d62d1857a829310cc865410d8612179a050c26f1599023e2af913a80cb089c5cb400d80ca3ecc006806503ae00147f3903f036e18bc31990a9052241c411490af004b0a5433280de801b01940eb8005215a40fc0069071056a1754857400d83ae019481f90ad212a028405a8087215e0b54110846d055611b43cc88fd001a3cd40128091011e) (q (ReplayFast.packedGroup 6 0x4ae4022403ba0ee18cc1ec804507ca432401990c5007647ac72b90c682272334475403ba0ee053400084010076432c1a98112827713c41a9886e82734acc16b84f1228d0456000814d07ca18cc70c905d20b647ac884811520bd04963178564823b0d4c1d8916906d6338422f4117829a00043199089210204548454113a1960f8486440e797b60b4a06ecfe11c323f62006c00d006502be83b8e19209102ae27783e50e5a3d9c91e87bf2269023633290ca808f13bc24140458002429c0228e2121c6420c18080470cca43940038a3920ad011e0008e212106438c1808011008e044c82b4047800e0cb41a990e4808b000486190a7008a110c22490df011a420c02390e5000e415c0079171050229ac32b81170ce5011e3328046811b000486f90a7017e0f943198e1920ae023433290e523d61cb487190e11f0e078416f87bd24bd023670c8001017e05341db803508263f1a022c001214e430c05f83e5008a1994872872d011a420c00382af20ad023600090a7029a18cc70c85b11c920db406283d920ae17ac870919d21ea125477f82df0b3612d425b86730cde06748f891bd030e2c0a022c001008a429a033c1fb053a3ec2023c001017e0f941d591331dd2499c82b4045800202fc1f283990e5a41347c3403587ca002c3198d3911ba05a401a81250b61003640284490bc2003440a403990363222019c001100a11242f089cf102a0924708811d01ba458a000c001007202d2000c03300ce14ec0008a3d011a04ec2d8403980ce03ac1f280390a1a019c022862f118a481c019804700ce02bc0004045800200cc01c81a3008e0534140916104d22e8c14c83c506f6097c0fe40398066011c03380eb0a7600e47918c49008a42bc81f90ab21523cd4332823109bd011603380eb0a7631247918047015604e4022804721d23d340c5905c807300cc023800100ce00e4073862f240e2e1423d841f033e42bc856903f1e6a11b41fb82270f320a3c0138aaf017602c20cfc1ad008e067c82e90ed056a43c20cfc4c3259a138482f40e7808e00cc0d680e7215e42b484a903f215642a479a86650749039e01c8047006606b407381ab098643a47a6818ba1da43c433284e282db19947a740e7a196432403fc66509c100e60338047006606b401c862f240e11ec03f90af20e242b481f90ab05c605b203fc1ad008e02ac8458155206206dc8434039808e00cc0d6819f1e5242148388155044640c2019c00100ce14ec1f2803301c602d403380eb07ca3ba403380eb008e00e4019853b100a37b403f80a301ce062c856903f21563a44854418b8316011602292cd03631994094c18321d501161808045065900e61f2800100ce14ec075803301c600e2073d08b20e205541a981570be5028e8649077218a42540c19048811b0004033853b07ca06ec6468a3d165e0ce418b83bf074e0e7c05c80b1040e122c0734039808e1a7c2fc84e71436371c20b81c5164e028c09e8039011a0c5a071c1bb191a28f4597813d00560c5c1d380b0815f2abc071403380ce14ec2d885fb01d600041f2800b244200cc60780af025106b6023806701d614ec000869f0bf2139c1588dc7037602da0d1c0670a7600042fd819f118a341405780e28273019c29d8c49008e055409c83ab076244cc892805d0345069e51e8b2f06722b0c18b41a3a072424470f8f2e8273019c29d80eb1e4604e20cfc06701d614ec00086330bf616c44f2848d0c1a46942b88a3d113d02ae93c8000808f000403380eb0a760f9435083d31a9e332c71784e70aee13b40d380b5033e068c00380ab008e06ac5218ae5016e48142b4812b082e0bd4057826d069606b48548f8921ce0b843ea41ad9b2a3d347a58cd91e6906ae82e905920b640fc6428f1c808f02ac02341a387ca000403380eb07a614ec3508e2f09ce069c6a780b5033e13b4842908920e2068c84381ab1dd23ca417092508357019c29d80eb0d4238bc0d19087000242241e9908507ca139c0d38d4f016a067c2769031008e16aa0d1c00100ce03ac29d86a11c5e41c41e984e7034e13b4665858d0a02169433c8417088612fc25c916b0329067e8649077218a4254003904914863ba47c08f3f009612ca055c06701d6000429d86a109ce332c2c685010b4a19e420b84bf0972203a023c00100ce03ac29d86a109ce069c7178ae51ade04fc2238129082e070c0558317066e011a0cad0851e5240c483b815716e1062e82e90ed0bae3e320b1c04b0325054694c83ba828b13b425140d1832a05fa063c309086500361248e110362003204ac2e30955019e04a90ad018e0f9475e8001018e49e418d809520e2051c068862f08760b440a280671fce3cd4857830902a1034604a80c7000249e483881471fce0c24068414787ca0aba063c095215a025481f80c7000e051c04a8fe7215e3cd41848665023d051e04a903f018e025400381470c5e201422485191fce42bc33283b723260c246b081ad0aa1051e00390af2152043633284ac81a33cd484a91212151031e04a800124f241c204ac09501a2031c5cd8ffc818f034404a810d018e058c0a38fdd255a2a541b44147812a0344086816305fe41740d590ec821b3ff417f90e920ba001c11490f10cca062a068c095000204348444095828e034404a80c7033d051e068800124f23f82068c09501a2) (ReplayFast.packedGroup 6 0x4b3400f41ab81da02d20d4c52b0881067e212819e8347109c0cfc38d220610246ae84a2833b4b7c0d48116828b15dc0a2418b8c620b420c3c6a1199613a41d7816b0b8a2d9a0a2c14509d105f61f3822509d105d61f38210827f0334660402b824e04bc09f802b1d3614fa050c427014105a625e8d250931056615485470bde05ea0abc4ff1092034c26980c8814b46bc05240d381d20f8c11281bb199a359c1fc860f1812034a0a3c5231af2102a054c353015104e618182c28253148c7624117890a101a08ad00d03d63db2086c4851b35039e4ce85ad20b5038e27f869281bb21d430b40af80960eea055c457016902a62c181ea81472d7c7d340a189e2128a04fc429154d0206181837280e72c3c039407586ae2f1a022d23121ed010631785b90bba15d201fc633003b0b742b3400d89aa000401f90a7003a40fc0208007215e00349128057212a33a485490ad04521d242938eb48083000401f90a720e20034319805706624252006c03f07ca40fc00090a70016004484a84f1001a41c400390af008242a440285190cca1b9a020c03f207e001c08690ae801b00fc00690a9007e007405a8633207e000485390dd211a42b4248829d048207ec16a8af9215e3f9c0628ee7215500fe26a8021803a02d405180a90042000482b8011087e0f94218800b1fb206d418540218152001c10280a3002233a421f801d016a00041f284310016027c18580450082040c010803f01e2423487f80811cb202847b4403f807e01d2054c0a3002210fc00e80b507ca02a4218800b06163884276908902ae4b9c7f040a98002388484140a3815202ac051904920ba007405a83e5000202fc39680af20b218bc0e940af860213c47b3820516a6416c1d6905f259a079421992391f4e14640d38fd8814702a405580a31bca02bc28a90e8815f001c11490f10cca11ca051c0a90156432416e80a9000e432c10283011a32028c4098819100a23448b685190dae13443848705065902ae000905721c60b74000800721ca0c0433281ec815302a400e80ab2112417401990c8815702ac83b8e531c9e40c42788df50b3a19941aa40ab87ca18cc00680ab015e4164278923b0732078496691eb20b502ae006863307ca00cc86282dd04ae199456790cb119a47ac04c8c13218d02a600e80b50002420c82b80012186438c05492791f8d02a600083e5017e1cb47c3804905ba18cc2a68ff721ba423457c8da9092102061f28011001610fc18584ed013e01142e1803f0a12020430f86790382105c28c864d099a05f443a834b103644ec16982dd252d020621f85090c3e19e40e08417017219348468cdd21fe020203cc0f1008301041cb40458c2a12f41cb40398a32038a019c633257100961378b32803b00940198025007241c400e8011087e01140008007215e39b48ec84ed0cca228a01cce210039009600e801119d210fc022800107ca00940a3800b061613b403c8007007235ec0128001008a0074674814700220f94005843f061613b403c800722ae04a203cd05d20b2455c06b905e8073001c27688a30b0604a48784025803a0044674843f008a0f940a3800b013e0c2c710833109da42248188627022e1134012908701ce4212012c5c30a1215cc39c861f082e178c0b5401d803a0094019c147207d009600e8045212a015c1f2872d1eee00040129071000e39b4688887514b5009600e8033004a42ac06280358cca42ba012c01d008a425400690a90c6600948564033803a05340f48045212a015c00680350b763eca012c4ef1bd61b6c46582e30d590076019801d008a0f9401c8079022a0c04012862f100a4594055851923d61f4c82f4025803a00cc01c804500f2045400080bf07ca009477492cc804b011400e8033004a00e403c8001017e0f9406e8ee920b22d4c054905a81bb00740228033007201e41f28001017e1cb434380dd001e0c040228625231e0b5c4008c6a81bb0c042f38fa680f30f9400080bf0e5a001c03c862f25960c04878813b1f1901e61f28001017e1cb403c8f8d0096126a03cc007036100e606e801d0066011403c83e5000202fc39683b7023a003c01c8d111f1904760a6910920be047482e40dd808a0074019807901ba18bc8b285dd01550376022801d006601e406e8115828e417206ec3e5000202fc0a6832d06963ba482c8b530c16416a055c001017e02ac82d407987ca000405f872d000e01e431788050a320374878829b23c5037618092ca80f3001c1d883b70fb201e48788f8d06a6160c8b94079800e0cb41a5835302ea43aa012c04500c6000405f8205003601e47fe804b004a051c2bd4025804a3ffa019c01d008a432401990490077054c86440338602001c86583530fa644ec28c8813100a43f420e90c4803b0534000803b015e02fc022806301ba00cc818800f0496459408a8627022e45c414092b3003a093c69f8e44822b0f9400080bf001e1cb47b88f53027100ce01d8045015e18cc70c83d9022a00cc82e84ef1bd6416446582e1182500ee01d8169008a018c7f08001017e053484481870c4e18bc08b9085003a421c27780e785be1b6c6098fa101ce232c0ac87bd01fd007601887390152078c00e8da5075e16ca0c3c045030e422c27881e902ae1f320c3c3e50dee47ac84384ef05be37ac91e87f511961efc15241698c66))) (q (ReplayFast.packedGroup 6 0x3f640dd81a70146146429e85770b321704620861081472c3c0d3834b0a323b6a04fd27900e300e4827406b89e21b9c5c384a2805b34ac03581bb1cde056c01680db0c4e34e201cc039013e018c056903f01d6021c05181ab1fb240c40388fa720ba0bfc2ef86390a56456c0a2884f0f8e2e94204810f025a3c72051c6a11c2a18c482c842502d2028c0d5416981d608dc1a58fd920ba0c0c503852b06d605463428aac815b00e404f903f00c6021c0569031025204fe5f2813186024172094c1450bbe4172056c087016a02b47d39229009a3074212818b20b102b604386a10b720a7c82c8269084a02d41438f67028a34446288b2a807340fc056813f00c600e405680ed02f206b2056c0630072027c09881290cca018c07580ed016a3f6405690308253018c0a8806301d604a45f2903882a303ac0768151028a064a0a8cf6f2072403c2fb8fde82630a7c40580ed026205160dc80b4826303b4098847b07b218c474090588263272c82f80b51ece06841a98185009605c201cd03f007204c409fc80b051e417c91483f720b904c601c813120be3e9c818819d20b904c601c809f00c604c433292290952416482e838d07ee440c1478c191c223c72098c3e71f5a3dbc242804902623c943d68c1d103210948358631102a321c17a8be720d904c60248b6c81b7236c0dd817d0bca39bc06d848e807340fc01c813120be40c47ec905d05fe0732098c23706964b347ec856f20b900e604f803902624b340a2801b20be416c81882e109f60e6422c841504ea1ef46db813e8263018c04f83d90c4e417c9668130828b416c0918f1c8073018c1f3809f0d3e321c966905f026205143968f6720620f9c82e8749060218e42ef88d900961b5c01c80b4828b4b3403181a31e3904c611b863120ba0d2c82c8749084a051422f4115865e11d4069c28716322c84037409fa092034c0318087016a1a8482e903f013e48a47d385bf009a06dc7ec83bb0a3203ac3dd8ccb1e46139c2c9905b09da01840988cc0813f018c04380b520ba1a8420081691fb214ac181809f000a385408a804b1ece05448188635113a19f48cd87c703a24b6c20f8c111e3905467ec85b9053e08dc82c8a491ba23c7208ac45102a22bcc08a9030813f021c05a81691fb214ac7718f1d013e012c4248f66813f114404f90310b7241620b4c0eb1dc621247b3804b030a177c818823702b60d2c0d0817082b7272c73784b70e4501ae0dd83e7191a272c73784b700d6123c2ca8b3a82af08dc1ae829f04d20f341608319043104e61ba8fd8825340e417f8fde81a7018c824903f259a417c82e80d324523e9c5e7819d1fb240c407581290b7602d2094d08d086221240da8f1d1ece4164024884c81a7417481f80d31fb206a4295834b245a08dc46c86392061034e81f806301d621247b380d3016a0d4c05781eb224a15dc02e8da11505034e03180eb1092417481f8401025204e406981a70c6a137461f41398b1203b442480d3034e055c2ca858f0a660964225816907f104a6031840101da16244248f1d03623f64295813881cf39f40ad406381ce018c02b905680c7415c03181bf01ce48a482e85230252308a0dfc0631f4e417c0e28404836b43740af41798ca62ac47b1406380c6415a08ed0dd03f5018e81f80e7023a149403180b5036a20bc1478363046e40c417f8a2f102e38d40d0841f084e04c476c818102f23c7435c91d4836b039c08e8063016a4b346ef85250202075c82e829f03c611ec4e5905f20b206fc0e98cc9063104a627684ef0062416a08ec11d025206d482e90310a460c0431c884f11b22e4c20541b5a0ba10d481841299fb20a7c41780b50392202c0da411da59a3f6408e905f20ba40c4180863911b204a208ec29f046e0d2c1b5839905ea466c67c811d0169045623d81a11395039e073903e818f14ac06340e7a0920454073905682bf32fc318806681cf057c073905d0606091487b87fb06963e5454140e782be485c82e852306823d9c02580e682bf415c0af852520be41741818e7a82bf415c7ec80e9016a442482f835322ba4172041c01508ea335c1438083101502a60548f66828f1c8c24c4115822a073c82b904920ba149437b830303c6120423e92291c56389c77181dd1e3a40c431c8d47109e21d446c88131722051c7bd84d10daa34ec2ac8a2f02be3bca0f1ce671d0e281c0af834b016a056e733815b1d0d077614f8ee3109220bc0da80b4839f415c20081010a8a149482e8303039e0c6c0eb9109056e323a0ebc10106364174292905f03a70c0c20081010a8a1d240d48c9706962d920e7c1cf1f4e08dc1a581a920bd073e2428bcf20bd07362958ec50c72236208ac1152091072611b835f053e0df412082190622196208ac1150392073405a905d109240c42f48f66839b415c82e83631fb203641e085770efe160206cc84901b1072608a9057039202d41f19185229a06d60e281b50b723c747b390590096027a0e4c363046e415c42481b5038b148c82e41b5836a06de5808fa6822b41240db9057220e05341f1800b002a071483783530229071611781b980963d9a0dbc0b51fb206dc42483e3080206b40da81a70382359c30181b88383178c2cc81b98c1a14fa0dbcfd9080221240d681b1036b3e9c0248f6683630a7c06988db037602c46d58c82835b) (q (ReplayFast.packedGroup 6 0xac06a806304d209bc11b834b009e03dc853402b81aa018c015829f04d209bc11b835f105e0df42dc880b0cb2033c0588081021e42d485890b30db6425c80c819705f2144c22a8b38821f0a7c134826f046e0d2c07bc4a521c102061a58ee3028a1fcc892814f214d013e14f802b105e013c04040d581aa0a7c015826904de08dc1a580cf01ee00e485684a521d903de852810f20a9035601580d501ed056e02b90bc81ef0a7c134826f046e0d2c06780f6821f129486940cf819e020207bd04f21a6129484e40d5853e00ac417852301ee015c06a9095009e0a7c08740d580560a7c41780f70a46056c027829f105e02d401c880b04d209bc2dc808101a9056e015829f046e0d7c32c834b02b63bec17a816882b70a7c291810f807209a41378237069616e4040817081ef148c14f802b02f203dc087815b019f0a7c1ec8627046e0d7c1be85b90e72033a087c02b0a4605e408740f782f20a7c06d800b046e0d7c32c834b01ee3bec17a87fb103245b404c84cc81ef0a7c07b4179853e20bc05a8039101609a41378237069616e4771808102e203560a287f522da32cc06a4171894a439c2b68f4a81030a7c11b835f0cb202c41ec862706fa16e439c8edd0d82020410c410f853e036c0874169848a1fea067c2410432033c39a41678dae23441c6415d87ba1fd2096c52507321b9c8cd812c82b7425485690ab076a03cc2128f351c2242a20abc7390d3a3b741ad8cee813313c404c414583de207c0b9413f89da00c417c41298a46399206ac1291ef900ae93c802b214e00ac6378063008b0a7c11b8269069609bc06a402fa19e3fdc87182dd060614ac022922c805749e40158057005e4254017802b00ae04fc85e8139007104fe017802b00ae432a017c02f213a00f401790d7027319942ce402f805e04cc857866519fe42b2099c03d053e0b7411b834b05d609a2017c03d005600bc85780050cca0d24856402f805e02d407492ad0b3900be6b582dd05a6204c40c9103005d04b62768edf0615042e16e8303048a43da031c06320a1036e31483d881ab0eac610836a819317940ae40b1868a0cec10c40758a4e0c0c94c40738396272a015d279005501ae14f8631046e0df403a402b807a00ac8728665053e09a413790a705ba066a015c29f007a01cc33283d904d209bc035802b016101ae039829f04d209bc332803d00d602c685792ad19da43c2039c03d00e602c2015c29f0c5208dc1be800b06ca0ef41df839f0e5e070c01591dc816302d40588583046e16741a583e1215902c62ce90ae80eb0d941de83bf0e5e0e8c533407381b601d401e829f00e608dc134837d02ae0d2c1ae826f03f602c47718efb05ea032486490e921aa377c7fe40c98b3a042a058c0b121d243547fe866b1e9902c6058846d0b3a466c84e80d718623cd2058d0d1215206a47fc4075853e236c0dd8c09016212dc24786050bca17ac03a80d50191042e21985230a4e3f9206dc03d01b6167485d40db807a01ac85785a11ffd01ae14f90d700e602a44248ee300d5035e85685271fcd02b62fa8ea122e502a687590f10736432a039c10b0c62476c6ee8e110152035c7668c0901b601ca054c1bb011602a4056412980961eb2085c6310485036621284271e91035e5f780b8815b0604690817a815307042cc86050191022e301860d0a7e016a040c33d04c20bc417982c917b100f601c80a9010200f2027c1c901dd00f681f803d00e2013c06b80d920ae16040458f1d20b240c4824829509e20692045d0570b0240c482480ad01163d9a06cc0d920ae3c7482c904900d213c428c8609073903662ee8a7f1f4e3c7482490570bba416c1708633247a29f43df8003016a49740248363182a3f647b38b8d0506057a06bc03d00e2013c06c8581206202b406b40d99f4e0364020863313ae416c82c808320ba3d9c10981e081b33e9c00f804901af020c7b340bf8c66381c1649188807b40fc038804f24f2415c01e8f1d2062412405f84f10146022c82c88a90349022e31785dd20b60b846f5881915b60b4a01ed27920ae3c74818810b20b2035c424812901161bdc0a68363105e0364147803d1fb1042e93c90310bba312482d85190846417201ec2ff0266452c87d8e3510021ffc29087c7224a042c01e90f6821f002c07bc80b0031013e01c804f01530004827404fa07e02a4027905720be02d47d3804d06a6160c1fd918f077621d440c87d901ee469a054d03f20be1994027910920ae02a47dc90488153013c03880b52212417c09680a9021e04fc81840a9a0be013c05480b4825b0d4c0964131a2e623c45dd412d98921464308905c81ef03dc0b3410f8c66099207bc0f700b9013e0278081801a01c2035c1bb02b5013e0a6803900e2020482b903f259a38ac713905f1e3a412405f84f100d640c40518051076e1b9c45184a3003e464c2bc857f085610b4300887f009e21f41ba92df0a5d028e00c81b280d7415c0359048810340fc82b80a300e2020482f90311f4e02b47b38015118204e2056c13103c9020682f8f1d015a3f64040905c815b3e9c33280e910923d9c02480bd092607cc087905d0e9202b2087c47b233a11a40d0807501b717942cc407580ea0602056c3db11623924648841f20b20c1433d40a3a07e415c04f807120be3c74818814d20ba1d241808081242e) (ReplayFast.packedGroup 6 0x3d3c21390ca813f1f5c7fd401d8272007404f8fcf0147013405a409f9532002200ec09d00120b7404f801d0c623c3c7e68fc90852495c1188e650fe22e5c3668de6803b02d400e82d1258d027e05a82dd013a002404f86311e1e3f340948fc8813f0274004801d013e3f2c78789d71f7a13c40538df4813f0b742798df50f7a45b431e409d801202d441d8df4804304347fe4009807a0084004909c80cf160c1a980ac801304e4010800921ad0156332836880a32be4033402180423ecc0108001214e014402a86331f51015602a8021013a062484a409d80aa008484a802111fa10f46248c910a3217ac77f810507f101560108001214e0084028820d001a008402a8f352152199403bc4f101650156010800d01064252028c009215e008600480210c6618dc7e74033885e1e64420802700aa3c32010c0010012008487286330c6d00860108009006500fe118803e806700cc3198637219500fe0248050804300240108633007e012412b806d8cca020c7c74069802a2a2a030c01511dd016e4668e9900d9014605e867a808313bc1aa403785c223aa004c037213a010401b80090002013e84a8057214d010e79b80571e61002601b8fb3007a01046ba80370c6600248f580011c42010c85390a91e6a42ac62d9224808300dc84e803700823ecc00090a700a21774006805b016a20bc14e829700c232fc462815f17fe1bc402781bd05720962030c363105e18cc04e85fb189e46746b88efd17562d8a02dc14d001a018428c85fb0b6243d4222805b01ad0146006800100a2425c82b90b11e6e031409f83d521650146062805080c301340018875099a42ac277909480a300343198051016a20bc1b1806900ee02741888caf04420184821903b1e36411496e9046813b000444b81810562419c2a18615175501de4178297053a2ffc1308eaf195d018600680690a3230541b183e5014609bc0058077028a05fc6cf87f480a3010c81f4041806e00f47d9800d008218cc4eb8043016a3054424826f11fa05740a24043809a42a485590ad07ba078400f4037807a014401b8043013a3f0404380b5009a0b4431880b100c200c426c85051c1a181c68b8479101d027601b815b219d01ae7ca87391a6e0d7c131824103f63b7410c404380a2010c01b806b1f82021c05a804d1da202c2035c03703b6433c86a90d100d6434c18683ad1f0602d416e808080d70b7c69981128087014401b8fc10012034402480430c6247ac0584043a1ba033c00281df1a6e1184137838b1e8100de0048005000218cc6ec91eb00d6010c01b90c70b0a3e04026825480d7002431991eb000235d4710809d1f8e01ac02480831f0d02760048d750c6647ac04e8fcd1f92395c7e5409d801235d431991eb1c42027405a80e9182a09bc0a287f507ba01240418f8d1f163e247738f60813b013400e4051807a014431980010042027c02089d7013a3f2c7e38f0f1f9213cc62d823102363e6458e8e2d172d027616e863313ae0104000809d1e923d2c7a384f3159e23346098f4c813b18cc4eb804105ba00041f2803f0092013400580b5002a30547c38f8b1f1209bc6fa8ab709e6027464e87bd22da233407f86af099a17440c8409f80a2008404f80d50bba18cc0008fcb1f7a4af47e340d580023c3c7de8fc7038e3f2204fc05100420f9401f804d001602d4090801880a3014404f8ee301a3020c7c1409f80a23b8c7e082dd0092033c34e8a81013d033e02480b18b0a434a04fcf4108de4342047c04b0b090206018860b09da0d2c8da4051a17a014437b82dd0102433c7528ea91f8213c453e83551be9020616e82fb1f823d04026846f21a2161413890d280c3062c193828721ba38fc5ec4051a17a02040288061013e023c8678fc1177a37d204fc82105de3e1486d85130e5a13c44df406187ce1cb47c1405180a2020486990bd00c2023e1d680b480c3053486784f105ba451c3de88190eda182a028c08f217a014417d8687010e1a8403082d721aa15347f980310e72061c276806d0aee134c17a87d5025e0d2c489872080c3014417d8687010e1a8486a82dd0a9a3fcc168863100621ce40c386c10b26134c1a38060811f434c040c6a305de3f0404086a30a26023c85e8f8316d21cb2047c08105be1bdc86790bd1d4a3aa4278808f0c6243548688abb15b2232c408886b0f7a04d2047c049003902061f3872d1f060b7c17d90bd21aa13ec92f87bd0316232c60990d080d7437c870823f1e8d011675b811c806f18cc7de80490ad60314863402d805a04cc01b802b098e487481f829f1016033c1348f77215609bc02584f8806f00b409990ad006e00ac0c590a9053e09b440580cf06be42ac32c86db016242ac7bb80b5207e0bbc1c482e30089018e295838e808b06145864037805600b435080011a9e36b42cb808f02d61584031873d02b2145c42485cc805b00ac01680ed016a00dc857829f1016058c7bb4037805600b40758001013e08dc1a58044805b00ac0008081213a42b481f90af07ce199414f83d9001609a4318806b04de42a40168fe708da0eac295919b226610cc01b919903dd0206015800107ce01c41ec800b046e01ac1a5802d008b0114956866521e2435c503852b02a1018e1f38d4f1b5a165c0dd81750a7214cc15e8afa805749e4015404f8b220d6c068402b853e)))) (q (q (ReplayFast.packedGroup 6 0x3f1c01b869d0082205470883a70e723b740224041806e00c42768fc912ea3f3201bc0370c62205417a8fcb05be13bc567805a806f3f2c7e48425076a3f32017c0271f7a008602680410042002400e8401006e25a4017803518b900be0c5802e809b0084013909480830084004840112d201040139095214e43748468051009a00d2028c4a90f9e42a40af8fe6809b437484683ad182a20bc090826f053a23f420781fb005e1f5c65f8a9a80830084030402f983a109485440218042002400e8a99009a0102010c063001210041078027003a008431486311532013405a802f075a014409c90e480a304e4054402f8a260bbc01790e1090a0b7427d8c5e805f012402b84f10e5a37242428c5e8043018c00e800908020084036804d21ba02d4846806700a20bd40ab83b904b600bc872406d8f5a4b42010c06300120074036919b22da20ec05a90dd211a014401090e31d0a3fda010c4f11ef60082036c7f510322b5456e8a7a80c70024013806280cf08742be821e80c737d43d6883b0b7a02d409c8121219500de026803711f9010602480b5179a021c09c8f8e806f2f3405a4027804e3ecc013801d0012018c22681db07c610044b49185008223f404980370615018e0318027003a002405a840112d20134033803514f1019e60e841f0022476427f8cd7089a01ec078810680c7009c030c0090146429c58085232159009e00e80270b120024030801d004e02d40ed8fc91f9a018c7e58ed1007d018e03182b51f9d018e03d80631f310186013801d0b1202d400480a30802083c00881db089a006c10280cf14c602d400f83d70f6e20ec40c87f507f62334242866516be107c66b91d905de13b428184ff0332018416f8847187a1aac0b981f118c62c1c1a8834d064a0ab431f81d5046901868778a7b07922bf4630403780220f8c03c4027804e3f1c01b8027003a00241f18431230a3e640858fcc806f007403080271f8e009c00e81db001202d47e48f5b05ba019c7e780811f9a3f2c6d98c9f006d009e00e802700c3076c226804188ea0a1c68b8672804f002400e809d004e3e1c02484311fee0b742a690e2804f2a6402484311ec212146618df4803b009c7d9801d00c20104004802708023cd484a8427123e03144b3919b09da36b401a839880c3010401380091e6a018406b909480c3002484a842700c200d42008031123e13b44b340618802247c60c88452236034202ac84f01b9010600e8041004e021c02a4041804e0074004804100ab42bc04188fd032501068538401182a20bc09090dd211a3cd448f826f053a23f40fd8b450fae42a465f8fe6804f009c02a803f8b3a00a63328fce804f00fc014801d0012009c2428041040a1a7c0768665080a0ec41d583990a321eec89291332336139c3f784ed05ba03e40a7833302e643dc07e8391069e0ab419280231e7e35642548234804f121434f8041010e01847a786a304e2009c875406181da432c3538f4e808303b4791850700c214646d684051f1e012458040298012007402a802900823d1c1cc801f233601240628f870106430a020c029008201b40a68399003e12148cd80490f9e03147c682a710924322036c39923360432020cf4f080a148c7a6402998de35ec0b6908d0a4600a4024806d036a4ab4181804100ae0b34073884b013601d2020c04101060522036c09f07d201b204fc041010601b633280a8808301b47c040298a462c02013c049046210a402087ef04de21144258c0b04d61e4c899888f224a0c841a580270052387c32286470ff60764061855d05b21d94139880d239a47448f082fd0dc5015601f83ad003901065a28ba1046210a40488b58807f010401f801d1f96021c0568fce808301042c280490012121401f801d010e015405381e707320d2c58c809e814f199486580a709f6259a02ac03f003a021c16f806d048d010601f801d010e43bc7a58009003a03b4332838d003e440c02480c51f162124863403f801200fc7e38fcb1bea45b46d98fcc807f0154004801d007e02c402080d521863d1c63780d789b6031206ac20505be03543fa881915a1035624282df2336210408687ef176a029c3328da703ce07b48998391069e05cc0f882ad064a0c3c06a923f1d1e3a4c3c3404181ae466c24287ef0082430c0628f46808321048cd86f7029a2ed402086e508523fb486287e906c62e340af40419e7e35646aa8040816300fc8638f4b024243bc05880c4807f081401f80f30f5a035c07b40d581aa3cfc6ac8d551dda08d207bc3db220612143f7801f0cca029a079c0490b7a3c1c06a8f8681af0b7c2a7409f890a466c15587ef009216f42138f0680ab020c04f8009003a035c16f8585009201547c740d785be30542c2826f009205cc7c38f8d090a1fc48818d9a813f020c00e8009007f3d2c84690e11f16012401f90e7036a121404f40d5884e0b7c24b86e509de30ac07991950462210c41f851b1036225442384f51879034685590a70dca425200ec0b5003a3ecc00e800901aa03440678401123e429c6ce884f1b3642b206ac01d1e6a002441d87f5009a10042428b5f041e213417790ab083e42a431882e30ece088401186611c162a92068cf351b3a213c062909480fb12bc03e403f885200fa067c04d16be04dc58040c5890a3062058c66509b502b6332832a814f) (q (ReplayFast.packedGroup 6 0x2e60748aa080f323dc4858bf480d703a41408c1503fa0b9419a833f15420a040358078815302e405480bb02a902e60168281011202e2007cd8304a61ac43304009847a032c007820100120cd414f821880d71bf4140826904d613dc06488e3047607f4172806a81930a04061ce41227d02ee010802d0152055496680350cca02a40bb40b9815205b2058c6fd017102a605680b1015a1bf405480b9817a1872054c0ad047602e405d86fd05021aec897826b03fa300c27b8737195e391438d81871e7e3d347a080a91e8d02f61ac8b5c8177032c5358008817302b405c829f225d02e605680b1804202be26a8f28815b023c01240ab804640c2054cf4901b223ec1d983a91e95029635080e309cd02660108038811f001c01e4087830642ba040d0f1171642ba012c03d004707a4016907103d200b42ce8155004a0034844800121060b740118081210e13cc55b8875119a1334609851918924212040c001075a177405a830d01023dc2011cf290002420c0f490770132065431785dd247a421c3df831d19b6008c660402583d200b42ce907b211200947f08303010e204c5cf40878a56440c4688b9304b900960f4802d0b3a422483d8155004a420c55c8b051b6613b40189086804b07a4016859d02aa021c05a80251da20454843808f1ee100960f4802d0b3a055404380b501d61a841f382dd20f641dc0c3858d00163adc6bf8025210e0bbc0528f290032316458c81191085029683b908709f603ac1f382dd0e5a3dc40c2816116120bd46b78516804b00c458984ed0a0218d42d28695101e2f64230802481471a7c28380eb09ce368429980a308d607fa051c3f90896192c07087410cdd022e0dd808b1ace03242cc409b8e86199c174833d0cc502460038061804200f201dc6190171008604d815300420034535820500763bac14086bb0002429c84a84f10146024403088c50296029418b83a7073e099a052cf7702561464104805b00962a8405a406194d600ec0108eeb00f642bc00090a700ce026c03083731fcd028e0108eeb212a000485384f100ce0a0485487690349026e010800d00020f9401d8a6b050242b47c690e31e9a3bac03d90c921e213c409d80b5211a09a4135828f06ba0694874862f0c5a02440fd824d0d2e1e2c0fe409185ca09440fe408d86a604c202fc01304fe47941e582e71a060b1c2e5404d947613c484a402194d6008484e828104d209ac75d90d4806718d458940219dd600ec03d808d01360a0435d8033010a28e405482f5060209a41478f4d1f1a040c0258021016a3f348468aa1009a05041a1852d03f900ce140803b040a00cc054806d194a09a471b8299001e0f1412f836680670a04652826b04d2003c1a5828f147202a466e830121d2028c0b692ad180a19fc02f88010176024423d803309323d6a051c3b701be206c056408d9dd6023403d803a811b3bac04d808d03f202d42de8fbd00760a0435d8a39211a337417a804d1fda2a841728040811b3bac046409b9dd600ec03d8eeb212a3ddc01d80350502215402d804b194a09a413580b5001e0a3c150829906ae3cd40fd82e503fa0884128820b215200cc400407b850200c403d86bb050232dc0a191c91a2501f6140800d002e059476a80a3180501e6134826b07420a8c15d8dce80830d0c0fe403b94d600ec05790aa8077010401d84fb00f20b84140807c80f3026c0208079007613ec84e8f77214e019c14080a5009609ac13480b506c60a3c01a81a50bb213f2052c067000623a42ec92ba807700ec84a40798136010405884fb0502029403c82e100fb09ac1a58ad705a61ca440c8bb3227d01e614084fb1eee02f406180b5009601e403e82d7084e02aa061c281182a00d205ec12309aa3cd2052c28109f6429c7c382e1014a01e405a8c1518dd02c684a8f8121860b84279870f00f23fb405a8281015228e460a826b0b7a0bd4865834b1f7a2cbc56b88590a321bfc37340a9850202a416b81fd044228c413440a985022a14264409b813602a4057ca39060243b204dc0a905c23bac140826b04d20d2c14782d3059e206440888411122432404d84fb0e520ddc1f740ad84422f0c0fe40a994d642ac0208001050242747bb909509f602a405a804b148e01e442182d718b202ae07282028153000484e8ca5010e003c79a80350245010600b82811daa0104849910b05d9029e0558f76814b0b8427d83ab082a09d425181230f6e109406680fc8147340c1e68d430975027e1db8d11016902762c180b480f301e4057408d811a007a04dc4fb0d5d01ee03d8d12812718142b1859f0a21020e00b88ee80f70e0c2874033845600ca03cc7bb228d01d617f810880db1a1c05a406b9cba1a6c71f860f0a5244fa026c619009a09a2033c00d1e690086242802080c7012c42a4061820642b41848fe680b723f47d94051871a0ec48b491031d4d0136136827706ba07ea022c3e31acd010600b8464807f1a7c15f4009831e002201bc02b206500b60168008805700ac004402f830a02bc1708548804f005423a8b19050e0ffc03786770b8e0dfc3a240218092306405e80a4803b14ac4648d3a8013002401c80211f660074010803e803b00847d98009003a009c010802f1f7a1a840c58fc921ba3adc0358fcb15ce34cc4218db6805f00847d98021007e00bc010801d0012) (ReplayFast.packedGroup 6 0x3ff200ec3531e9a00747894027804200f4013807b044e3c5403f8f4480f7008401e875312023fd2013cfe51e664294184802680ef1a7c00083e30c6a18b2019c69f0a0e00040768da109ce178c2a38077006501e603c807b010600b203dc0790d3e141c00080050616339403d802d097237145f6845d011219b491186be80f7141c18580ed1da21834049407980060084047850700f201848788f4f18f6021c87540798102018203bc44f0dd20fe435f809b0d85019616b803105a5005600a84ac80bf00545384059802a025202ac015143d014600a8434809300540b34047802a04b2014c0150b39009e00a811e803700541a44017802a07b2009c01507e9000e00180170155000e0558a6b1ee23bac83b80130006421a009c01b0026420a00dc4c7004e006c83d4027802a049200dd08322ca00a2009c00120f6459403c400f802a0142001ceeb20ee0a040428f29000641ec0008af7001e004a00bc05f252202aa009c0b50d3a41c48459081011a4222007c01b0026003c841401380021a7c83d908700f201ea007d071098e05345358f71003618ac0078fe125b2004c843869d003e0194024808b1f5d004e0a6800f25b229ac3158627002641ec032800b008e005c83b4013801e3f8400d862b0052264c83b400f9dd641dc007807720f5003e2929089060601f4537908700aa40c400790850026009a02ac0150b424222007d0310a4a189c844830300b2342420f800f20621494794802925b641dc3e4801700a901f618185250ef6085407a83de80ef0054313839900020b148414065802a189c0009083004640c4013908502ca4a2c83b4031802a16a2001c0030052420a001c023002a3ca4818800300f2422c843869f03460edc076881b20e202d404f805d00ca3dc2014c0771e51000e818800300f2421a001c0970006420c00a869d0d463ca404881a28007000c014807d016a0fa47948057098e13c45a78fe1037600c405b8b8f1e42171c0bd4097802a0eda048c0ed016a01f44219087084e0ea41f6407d9a224a0203cc01502463ca202fd085004e007a014cfaf00924a0400a80792061004e00a802920f60034794801300be23047f0838d238e4b6c181908880bf00a483d800d00bd00a68428029051a41da026c04d0e5901de00a80a0804f009c8418077015d009e00a8f71009602d4775907707ce03b47748f29000241ec01380b31772374c34f84ed0a3211842729161162e44fa03bc07700f73bac83b4077802a01da026ca6b009901e6662907080e3008c01c902e809b005401e83b70fee206c551801507ce0f8c1f290ad213a0134853406b802a0e32031d13300a700541d54041802a0e6201fc015056500d600a8062805f00542f84029802a2ee2013c015033d007e00f8015804e00d4014903114d60a047b88015009602e405a4015806a00a4013903120e2009c1408155182a02d400a907700a600bc84340158502009c05480151fc20f5c3db83db0f2a0dc2014c03f005a0a0467a8a6b00da30540148049017500fe016828119ea1bf400a826904d60a741a584f701920e0411c81fd05ae1cdc59184c91fce42744b492b7215900d60118027804200f40038015255a385c0038034802b01c401380ab00e2009c01f815500d602d400a8a6b00f6421c838802f89f629ac0178f70804f00b4020802d050233d40358027002a02a405a80bb012e199486580290c46000c88180c521ae00043198f9f18dd010614086bb00d61bf4134826b053e02f41888041072901c6054802100d602d401e8007044e01c48998333006901c63fc83d7041622a404b403f802a41da013ca6b00590056775801508e211ac01f80710056009a038c0eb0b4a14cc0524027815600fc0138021000e01c201fc03f00d64b0201fc03f0042005423a8027019601c201fc155005a005c3688027002a11ac054801b22e209e435d8ed5094e0e1c1fe823908ba0c4c70040278002009c01f8155005637141b680bf04f20a0476a86b51cb900fe0358015004e4b0423a80970042030c966402781220f8c0118027007e3af4818403f80020a2c01540278046005400083f107e600c4013802b100e3b540fa8078804f01f48184015804e0ffc00a88ed00d600fc05692c102aa032c9664097809602ea01fc02711da00b2013c027007e055404b802c807f00fc0138daf005602aa01fced1000200fc04e8daf00e102760f4802c807f01ac05a802709da421c08a8daf1ee2103401e40278042023c010806b007e4b3496080270a16030c03592c10096034c05d4027804e030a01fc03f040a00042838f430c6a13fc28180eb007e189c054801b0d2a096429c828509d500fe010809d07c618b435092cd00d602d401f80cb8176012c061409d8122008403580b509da032c013809d0186415a04ec0210982030c88340278042009c025806b1f1e3e1c7b38f8b013a0a22065c3e3004201ac05a80a90d6619dc13792cd0942012c14380ba818706340544041867e010203cd09304061b446a182ed0e7e030a035c0cb04f60334054806b044e09bc63e87f121fa082c147801b050e01e40038873005101ae035803c819b01ac01240cb84d20a3c60a806b005a00f40548155078600d205dc6651f1d01ae03580bb0502302a05dc021050202e660a815480d701ac19b8343017208ec1e683bd0fc1))) (q (q (ReplayFast.packedGroup 5 0x4c8cd80a71fce2fc408b8fb3001e06ec28c802b0092102c17a847b003200ea017c0031e6a2a34029402780364252012c03500050036011800d000600a401f8f3480470184001401b80ba000a00cc0030042002c011813d0031002601f8003803e009453580030012009c37e806d01b6006c00540098012009c00183bd078a27ac1b2823700d90026013800301620ef411d83cb001201b467a829f04320c448298d2d0c0e12dc039402780060a0467a8a6b181609ac02d823b0696009a016c063104900160028ee28057001476c4023800a049a005c0050015006e67a81f704fa1cbc0fd4017800a0132007c02d034d00160028ca5004a00bc00b8057212a003c0028a1d008e4272007c023001e006c00690a08037008c00b8057006e4262007c023002e003c83a8a59208600c400d8f39052642e2007c023002e015c263801b000a00ac36890990066003c8504033802e015c0118005098e00ac36880432131008e0198017098e0014652802b0045010e00b84c70085011e00d8047002d00de023801a8063089c548401780ea008401e8075002e00c400d8001000e427485780c7215900c603a802f805e006a00bc0170d7600c48204017803600dc17f801700e100de35d803700d200a483940438056006c08080ef100e08ec0374039981a014a018c029214d006e0188021007a00a403c80eb0036429a018c07b0005008e011902a803701c401180310042006c81f8035807e019a018c01b001a008403c80050062287407480b5007a001c0198f49006a43aa018c079003600c40758021007a03a400680b5007200fc0214039801a015c010803d000e3cfc8658035844e0f42018c07b00ae008c35d902c8037006c01180310d7600e200dc031004200e4014807d006201e402780e9003600d40328f7e809f01e4075804e80fb01e407480b4806301ec03c80e90062404480a80210052401a018c07b0d76413c001909d000e0b7401890d680f701e4075806880f301e47f086bb005901e67f3805d804200a401e40318062017203bc16f00c901be265827d1591005e16e801680d31aec015406580d211d458c8287243601ba019c01500c1006e002801a804f01940fe401d803a009c03a8f22804f007434f85070066009c2f184e900eb008c038c6bb007900ce03c86f70a0e158c29983fd063e00b401940278d3e009c038846b04b101c6000860d0222378a013c01d0a0e0004476802d00e10076102801d00022c4c0518634803b081403c8507000200cc03b8c7b004e141c102807718f600cc010803d00f21bdc18f80b5083e00747f390ad035e089c79a401d86a6007411380751716) (ReplayFast.packedGroup 3 0x11ec4b480050182004a00ac019004a008a002c001000a01dc0a3860f0c0e166402240138002429c01090ad0026007485e90491d263a3c00a401d804200147a08d591aaa3c7400ac041002a148c8cd916d1a12102c58284d10aa6127c2e985a7086d00660288002802f0fa40064001800200740064001800200a400080172156016401680fb00a9005e0018001002e42ac84a8039044e001479a401780520006000809900050006000800fa13a000c0108029209d0036011800f001a005c0149094802f00a4009d09d00be42b2007c00d0036427401180270036000c0038021215e429c1f3802f002e42b43a4846d018e)) (q (ReplayFast.packedGroup 1 0x600d90ad001a0f8c00280190002004400540018002000c010904100123cda002c0030032008c003800d002a02d40078523000601ac88191c70816) (ReplayFast.packedGroup 0 0x18021007a00a400b9095003e000402580771eed)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43916 : (runProg 6 (evenMask 217) (s43916,get4 s43916 0) p43916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h37 h50 h51 h55 h57 h67 h69 h74 h85 h89 h101 h114 h117 h118 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s43916 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3505,(R Z7381 u123 123),(R u1 Z14 1)⟩,⟨(R (R Z933 u81 81) u114 114),Z4679,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1765,Z5413,Z1765,Z1765⟩,⟨(R u48 Z2471 48),(R Z6308 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3730,Z7604,(R Z295 u69 69)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4924,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u55 Z1994 55),Z5681,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 Z2796 55),(R Z6522 u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,⟨Z1375,Z5115,Z1375,Z1375⟩,⟨Z2165,Z5836,Z2165,Z2165⟩,⟨Z3114,(R Z6710 u123 123),Z3114,Z3114⟩⟩,⟨⟨(R Z670 u69 69),Z4207,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1549 96),Z5255,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2308,(R Z6060 u89 89),Z2308,Z2308⟩,⟨Z3326,(R (R Z6993 u37 37) u101 101),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z160,Z3579,(R (R Z7461 u37 37) u101 101),Z160⟩,⟨Z989,Z4745,Z989,Z989⟩,⟨Z1819,Z5526,Z1819,Z1819⟩,⟨(R u49 Z2500 49),(R Z6358 u89 89),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z321 u3 3),Z3769,(R Z7699 u89 89),(R Z321 u3 3)⟩,⟨(R u85 Z1188 85),Z4979,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2038 48),Z5704,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),Z6566,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z551,Z4011,Z551,Z551⟩,⟨Z1413,Z5139,Z1413,Z1413⟩,⟨Z2202,Z5867,Z2202,Z2202⟩,⟨(R Z3153 u117 117),Z6803,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z724,Z4311,Z724,Z724⟩,⟨(R u96 Z1600 96),Z5288,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2346 u101 101),Z6106,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3375,(R Z7071 u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3639,(R Z7515 u89 89),(R Z189 u67 67)⟩,⟨Z1021,Z4787,Z1021,Z1021⟩,⟨Z1850,Z5573,Z1850,Z1850⟩,⟨(R (R Z2649 u50 50) u51 51),Z6400,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z357,Z3830,(R Z7739 u123 123),Z357⟩,⟨(R u96 Z1238 96),Z5016,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z5743,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2994 u114 114),(R (R Z6602 u37 37) u101 101),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z601,Z4075,Z601,Z601⟩,⟨(R u96 Z1452 96),Z5184,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2237,Z5966,Z2237,Z2237⟩,⟨(R u118 Z3201 118),(R (R Z6848 u37 37) u101 101),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z765,Z4447,Z765,Z765⟩,⟨(R u96 Z1646 96),Z5336,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6146,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3422,(R (R Z7137 u37 37) u101 101),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z267,Z3677,Z7549,Z267⟩,⟨Z1041,Z4865,Z1041,Z1041⟩,⟨Z1924,Z5627,Z1924,Z1924⟩,⟨(R Z2678 u114 114),Z6440,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z401,Z3861,(R (R Z7800 u37 37) u101 101),Z401⟩,⟨(R u10 Z1317 10),Z5067,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2125,Z5781,Z2125,Z2125⟩,⟨Z3067,(R (R Z6628 u37 37) u101 101),Z3067,Z3067⟩⟩,⟨⟨Z638,Z4139,Z638,Z638⟩,⟨Z1508,Z5225,Z1508,Z1508⟩,⟨(R u112 Z2269 112),Z6008,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6924 u37 37) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4567,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5369,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2411 48),(R (R Z6262 u37 37) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,(R (R Z7324 u37 37) u101 101),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3515,(R (R Z7403 u37 37) u101 101),(R u65 Z32 65)⟩,⟨(R Z958 u51 51),Z4699,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5417,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2475 112),(R (R Z6318 u37 37) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z299,Z3738,(R (R (R Z7610 u37 37) u101 101) u123 123),Z299⟩,⟨(R u118 Z1134 118),Z4930,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1999 u37 37),Z5687,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u55 Z2803 55),(R Z6532 u89 89),(R u55 Z2803 55),(R u55 Z2803 55)⟩⟩,⟨⟨Z531,Z3894,Z531,Z531⟩,⟨Z1380,Z5120,Z1380,Z1380⟩,⟨Z2176,Z5851,Z2176,Z2176⟩,⟨Z3121,Z6724,Z3121,Z3121⟩⟩,⟨⟨(R u10 Z678 10),Z4239,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u96 Z1559 96),Z5261,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,(R (R Z6069 u37 37) u101 101),Z2318,Z2318⟩,⟨Z3333,(R (R Z7010 u37 37) u101 101),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3596,(R (R Z7467 u37 37) u101 101),(R (R Z165 u2 2) u3 3)⟩,⟨Z993,Z4757,Z993,Z993⟩,⟨Z1828,Z5531,Z1828,Z1828⟩,⟨(R u113 Z2513 113),(R (R Z6370 u37 37) u101 101),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z334,Z3793,(R (R (R Z7706 u37 37) u89 89) u101 101),Z334⟩,⟨(R u32 Z1209 32),Z4985,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z5713,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2962,(R (R Z6571 u37 37) u101 101),Z2962,Z2962⟩⟩,⟨⟨(R Z560 u67 67),Z4027,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1420 32),Z5144,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2208,Z5871,Z2208,Z2208⟩,⟨Z3158,(R (R Z6810 u37 37) u101 101),Z3158,Z3158⟩⟩,⟨⟨Z739,Z4375,Z739,Z739⟩,⟨(R u96 Z1604 96),Z5297,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z6116,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3388,Z7088,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3645,(R (R Z7523 u37 37) u101 101),(R u1 Z195 1)⟩,⟨Z1025,Z4816,Z1025,Z1025⟩,⟨Z1854,Z5581,Z1854,Z1854⟩,⟨Z2659,Z6412,Z2659,Z2659⟩⟩,⟨⟨Z372,Z3847,(R (R (R Z7746 u37 37) u101 101) u123 123),Z372⟩,⟨(R u96 Z1245 96),Z5042,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,Z5747,Z2084,Z2084⟩,⟨Z3005,(R (R Z6606 u37 37) u101 101),Z3005,Z3005⟩⟩,⟨⟨Z616,Z4091,Z616,Z616⟩,⟨Z1463,Z5191,Z1463,Z1463⟩,⟨(R Z2241 u123 123),Z5978,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u55 Z3222 55),(R (R Z6857 u37 37) u101 101),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z772,Z4467,Z772,Z772⟩,⟨(R u96 Z1650 96),Z5340,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),(R Z6162 u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3430,(R (R Z7146 u37 37) u101 101),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3686,(R Z7555 u123 123),(R Z272 u2 2)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4882,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1950 u54 54),Z5638,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2775 118),(R Z6494 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u65 Z443 65),Z3866,(R (R (R Z7806 u37 37) u101 101) u123 123),(R u65 Z443 65)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5071,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2134,Z5787,Z2134,Z2134⟩,⟨Z3092,Z6644,Z3092,Z3092⟩⟩,⟨⟨(R Z644 u9 9),Z4149,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1521 32),Z5236,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2279 112),(R Z6024 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6952,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z883,Z4587,Z883,Z883⟩,⟨Z1712,Z5375,Z1712,Z1712⟩,⟨(R u112 Z2431 112),Z6270,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3462,(R Z7347 u89 89),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3553,Z7414,(R u65 Z65 65)⟩,⟨Z967,Z4719,Z967,Z967⟩,⟨Z1799,Z5459,Z1799,Z1799⟩,⟨(R u112 Z2479 112),Z6326,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z304,Z3759,Z7622,Z304⟩,⟨(R u55 Z1155 55),Z4939,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R Z2025 u101 101),Z5694,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2840,(R (R Z6538 u37 37) u101 101),Z2840,Z2840⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3979,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1394,Z5127,Z1394,Z1394⟩,⟨(R Z2185 u74 74),Z5856,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3131 u57 57),Z6741,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z695,Z4263,Z695,Z695⟩,⟨(R u32 Z1573 32),Z5266,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2331,Z6076,Z2331,Z2331⟩,⟨Z3341,Z7016,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z181,Z3616,(R (R Z7493 u37 37) u101 101),Z181⟩,⟨Z1005,Z4772,Z1005,Z1005⟩,⟨Z1839,Z5548,Z1839,Z1839⟩,⟨(R u113 Z2605 113),Z6376,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3820,(R Z7712 u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1216 32),Z4994,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z5727,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2976,Z6578,Z2976,Z2976⟩⟩,⟨⟨Z565,Z4043,Z565,Z565⟩,⟨(R u32 Z1431 32),Z5152,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2217,Z5918,Z2217,Z2217⟩,⟨(R Z3180 u54 54),(R Z6829 u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z745,Z4407,Z745,Z745⟩,⟨(R u96 Z1608 96),Z5304,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),(R Z6128 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,(R Z7119 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z247,Z3652,Z7532,Z247⟩,⟨Z1030,Z4839,Z1030,Z1030⟩,⟨Z1859,Z5591,Z1859,Z1859⟩,⟨Z2664,(R (R Z6418 u37 37) u101 101),Z2664,Z2664⟩⟩,⟨⟨Z378,Z3852,(R (R Z7770 u37 37) u101 101),Z378⟩,⟨(R (R Z1278 u9 9) u57 57),Z5058,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5764,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6620 u37 37) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4107,Z621,Z621⟩,⟨Z1478,Z5198,Z1478,Z1478⟩,⟨(R u48 Z2248 48),Z5994,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3234,Z6863,Z3234,Z3234⟩⟩,⟨⟨Z777,Z4499,Z777,Z777⟩,⟨(R u96 Z1654 96),Z5355,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),Z6238,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3437,Z7152,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z287,Z3703,(R (R (R Z7580 u37 37) u89 89) u101 101),Z287⟩,⟨(R Z1116 u21 21),Z4904,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u118 Z1967 118),Z5652,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R (R Z6501 u37 37) u89 89) u101 101),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u10 Z471 10),Z3871,(R (R (R Z7817 u37 37) u101 101) u123 123),(R u10 Z471 10)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5083,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u10 Z2145 10),Z5824,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R Z3101 u123 123),Z6652,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z651,Z4167,Z651,Z651⟩,⟨(R u32 Z1531 32),Z5241,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),Z6038,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3318,(R (R Z6963 u37 37) u101 101),Z3318,Z3318⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4615,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1749,Z5393,Z1749,Z1749⟩,⟨(R u112 Z2435 112),(R Z6286 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3489,(R Z7360 u123 123),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3560,(R Z7437 u89 89),(R Z87 u74 74)⟩,⟨(R (R Z983 u67 67) u81 81),Z4732,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1814 u67 67),Z5520,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u112 Z2483 112),(R Z6342 u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z314,Z3763,(R Z7691 u89 89),Z314⟩,⟨(R u85 Z1177 85),Z4956,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2029 u101 101) u119 119),Z5698,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R u118 Z2882 118),Z6548,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z544,Z3999,Z544,Z544⟩,⟨(R (R Z1409 u89 89) u123 123),Z5134,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2189,Z5862,Z2189,Z2189⟩,⟨Z3138,Z6793,Z3138,Z3138⟩⟩,⟨⟨(R Z719 u74 74),Z4283,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1578 32),Z5272,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2342 u101 101),(R Z6094 u123 123),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3357,(R (R Z7060 u37 37) u101 101),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z185,Z3620,Z7500,Z185⟩,⟨Z1016,Z4778,Z1016,Z1016⟩,⟨Z1845,Z5562,Z1845,Z1845⟩,⟨Z2645,Z6392,Z2645,Z2645⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3825,(R (R Z7721 u89 89) u123 123),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1229 96),Z5007,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z5733,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2985,(R Z6594 u123 123),Z2985,Z2985⟩⟩,⟨⟨(R u10 Z580 10),Z4059,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u96 Z1445 96),Z5175,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,Z5954,Z2228,Z2228⟩,⟨(R u118 Z3189 118),(R Z6833 u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z749,Z4435,Z749,Z749⟩,⟨(R u32 Z1642 32),Z5311,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6136,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3413,(R Z7125 u89 89),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z256,Z3660,(R (R Z7540 u37 37) u101 101),Z256⟩,⟨Z1037,Z4860,Z1037,Z1037⟩,⟨Z1867,Z5603,Z1867,Z1867⟩,⟨Z2674,Z6424,Z2674,Z2674⟩⟩,⟨⟨Z385,Z3857,Z7776,Z385⟩,⟨Z1312,Z5063,Z1312,Z1312⟩,⟨Z2116,Z5775,Z2116,Z2116⟩,⟨Z3052,(R (R (R Z6624 u37 37) u101 101) u123 123),Z3052,Z3052⟩⟩,⟨⟨Z628,Z4123,Z628,Z628⟩,⟨(R u85 Z1501 85),Z5217,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2259 48),(R (R Z5999 u37 37) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3260 u123 123),(R Z6890 u89 89),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4519,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z5362,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),(R Z6250 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3446,(R (R Z7312 u37 37) u101 101),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z291,Z3710,(R Z7595 u123 123),Z291⟩,⟨(R u85 Z1124 85),Z4915,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1972 u101 101),Z5666,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u55 Z2789 55),(R Z6506 u89 89),(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z3875,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1371,Z5100,Z1371,Z1371⟩,⟨(R u10 Z2155 10),Z5830,(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨Z3107,(R Z6668 u123 123),Z3107,Z3107⟩⟩,⟨⟨(R Z665 u69 69),Z4179,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1535 32),Z5248,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2301,Z6048,Z2301,Z2301⟩,⟨Z3322,(R Z6985 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z923,Z4647,Z923,Z923⟩,⟨(R Z1759 u114 114),Z5404,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2457 48),Z6296,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3498,(R (R Z7371 u37 37) u101 101),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3506,Z7385,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R (R Z934 u81 81) u114 114),Z4683,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1770,Z5414,Z1770,Z1770⟩,⟨(R u112 Z2472 112),Z6310,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3733,(R (R Z7605 u37 37) u101 101),(R Z296 u69 69)⟩,⟨(R u85 Z1129 85),Z4926,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1995,Z5683,Z1995,Z1995⟩,⟨(R u55 Z2797 55),(R Z6524 u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z518,Z3880,Z518,Z518⟩,⟨Z1376,Z5116,Z1376,Z1376⟩,⟨Z2167,Z5837,Z2167,Z2167⟩,⟨Z3115,(R Z6712 u123 123),Z3115,Z3115⟩⟩,⟨⟨Z671,Z4219,Z671,Z671⟩,⟨(R u96 Z1556 96),Z5257,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,Z6062,Z2314,Z2314⟩,⟨Z3327,(R (R Z7001 u37 37) u101 101),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z161,Z3589,(R (R Z7462 u37 37) u101 101),Z161⟩,⟨Z990,Z4746,Z990,Z990⟩,⟨Z1820,Z5528,Z1820,Z1820⟩,⟨(R u49 Z2501 49),Z6362,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R Z322 u3 3),Z3771,(R Z7702 u89 89),(R Z322 u3 3)⟩,⟨(R Z1199 u119 119),Z4981,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2039 48),Z5706,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,Z6568,Z2946,Z2946⟩⟩,⟨⟨Z554,Z4015,Z554,Z554⟩,⟨(R u32 Z1414 32),Z5140,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2203,Z5868,Z2203,Z2203⟩,⟨(R Z3155 u117 117),(R Z6804 u123 123),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z735,Z4335,Z735,Z735⟩,⟨(R u96 Z1601 96),Z5289,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2347 u101 101),Z6108,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3378,(R (R Z7074 u37 37) u101 101),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3641,(R Z7516 u89 89),(R Z190 u67 67)⟩,⟨Z1022,Z4798,Z1022,Z1022⟩,⟨Z1851,Z5574,Z1851,Z1851⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6406 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z359,Z3831,(R (R Z7741 u37 37) u101 101),Z359⟩,⟨(R u96 Z1241 96),Z5030,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z5744,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2996 u114 114),(R (R Z6603 u37 37) u101 101),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z612 u74 74),Z4079,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1456 96),Z5185,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2238 u123 123),Z5968,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u118 Z3202 118),Z6853,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z767,Z4451,Z767,Z767⟩,⟨(R u96 Z1647 96),Z5337,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6148,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3424,Z7138,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3680,(R Z7550 u123 123),(R Z268 u2 2)⟩,⟨(R u85 Z1070 85),Z4866,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1945 u37 37) u54 54),Z5629,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R Z2680 u114 114),(R Z6442 u123 123),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z403,Z3862,(R (R (R Z7801 u37 37) u101 101) u123 123),Z403⟩,⟨(R u10 Z1327 10),Z5068,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2130,Z5782,Z2130,Z2130⟩,⟨Z3075,Z6630,Z3075,Z3075⟩⟩,⟨⟨(R Z639 u9 9),Z4143,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u85 Z1512 85),Z5227,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2273 112),Z6018,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6932,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4575,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5370,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2428 112),(R (R Z6264 u37 37) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,(R Z7343 u89 89),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3528,Z7408,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R (R Z959 u3 3) u51 51),Z4707,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5430,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2476 112),(R (R Z6320 u37 37) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z300,Z3741,(R (R Z7611 u37 37) u101 101),Z300⟩,⟨(R u118 Z1139 118),Z4931,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2010,Z5689,Z2010,Z2010⟩,⟨(R u55 Z2807 55),Z6534,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3973,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1381,Z5122,Z1381,Z1381⟩,⟨Z2179,Z5852,Z2179,Z2179⟩,⟨Z3125,Z6734,Z3125,Z3125⟩⟩,⟨⟨Z679,Z4243,Z679,Z679⟩,⟨(R u96 Z1560 96),Z5263,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2319 u37 37),(R (R Z6070 u37 37) u101 101),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3335,(R (R Z7013 u37 37) u101 101),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z178,Z3613,(R Z7490 u89 89),Z178⟩,⟨Z999,Z4758,Z999,Z999⟩,⟨Z1831,Z5537,Z1831,Z1831⟩,⟨(R u113 Z2518 113),(R (R Z6371 u37 37) u101 101),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z335,Z3794,(R (R (R Z7709 u37 37) u89 89) u101 101),Z335⟩,⟨(R u32 Z1210 32),Z4986,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z5715,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6572 u37 37) u101 101),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4031,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1425 32),Z5145,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,Z5872,Z2209,Z2209⟩,⟨Z3165,Z6811,Z3165,Z3165⟩⟩,⟨⟨Z740,Z4383,Z740,Z740⟩,⟨(R u96 Z1605 96),Z5298,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),Z6118,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3392,Z7092,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3647,Z7524,(R u1 Z199 1)⟩,⟨Z1027,Z4828,Z1027,Z1027⟩,⟨Z1856,Z5583,Z1856,Z1856⟩,⟨Z2660,Z6414,Z2660,Z2660⟩⟩,⟨⟨Z374,Z3848,(R (R Z7747 u37 37) u101 101),Z374⟩,⟨(R u96 Z1247 96),Z5053,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2105 u9 9),Z5749,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3006,(R (R Z6607 u37 37) u101 101),Z3006,Z3006⟩⟩,⟨⟨(R Z617 u74 74),Z4095,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1466,Z5192,Z1466,Z1466⟩,⟨Z2242,(R Z5986 u89 89),Z2242,Z2242⟩,⟨(R u55 Z3225 55),(R (R Z6860 u37 37) u101 101),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z773,Z4489,Z773,Z773⟩,⟨(R u96 Z1651 96),Z5342,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),(R Z6164 u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3433,(R (R Z7149 u37 37) u101 101),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z284,Z3697,Z7556,Z284⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4900,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u118 Z1962 118),Z5647,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2776 118),(R Z6496 u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R (R Z7807 u37 37) u101 101),(R u65 Z447 65)⟩,⟨(R Z1355 u89 89),Z5072,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2135,Z5788,Z2135,Z2135⟩,⟨Z3093,(R Z6646 u123 123),Z3093,Z3093⟩⟩,⟨⟨Z645,Z4151,Z645,Z645⟩,⟨(R u32 Z1522 32),Z5237,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),Z6026,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6956,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z894,Z4589,Z894,Z894⟩,⟨(R (R Z1735 u2 2) u50 50),Z5376,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2432 112),Z6272,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3465,(R (R Z7351 u89 89) u123 123),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3555,(R (R Z7415 u37 37) u101 101),(R u65 Z67 65)⟩,⟨Z969,Z4720,Z969,Z969⟩,⟨Z1808,Z5505,Z1808,Z1808⟩,⟨(R u112 Z2480 112),Z6328,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z308,Z3760,(R Z7688 u89 89),Z308⟩,⟨(R u55 Z1166 55),Z4940,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R (R Z2026 u101 101) u119 119),Z5695,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R Z2866 u54 54),(R (R Z6539 u37 37) u101 101),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z539,Z3985,Z539,Z539⟩,⟨Z1403,Z5128,Z1403,Z1403⟩,⟨(R Z2186 u74 74),Z5857,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3132,(R (R Z6771 u37 37) u101 101),Z3132,Z3132⟩⟩,⟨⟨Z706,Z4267,Z706,Z706⟩,⟨(R u32 Z1575 32),Z5267,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2333,Z6078,Z2333,Z2333⟩,⟨Z3351,(R Z7020 u123 123),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z182,Z3617,Z7494,Z182⟩,⟨Z1008,Z4773,Z1008,Z1008⟩,⟨Z1840,Z5550,Z1840,Z1840⟩,⟨(R u113 Z2617 113),Z6378,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3821,(R Z7715 u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1218 32),Z4999,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),Z5729,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2978,Z6580,Z2978,Z2978⟩⟩,⟨⟨(R u10 Z567 10),Z4047,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1432 32),Z5160,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2219,(R (R Z5923 u37 37) u101 101),Z2219,Z2219⟩,⟨Z3181,(R Z6830 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z746,Z4411,Z746,Z746⟩,⟨(R u32 Z1629 32),Z5305,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z6130,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,(R (R (R Z7120 u37 37) u89 89) u101 101),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z250,Z3653,Z7536,Z250⟩,⟨Z1031,Z4846,Z1031,Z1031⟩,⟨Z1860,Z5592,Z1860,Z1860⟩,⟨Z2671,(R (R Z6419 u37 37) u101 101),Z2671,Z2671⟩⟩,⟨⟨Z379,Z3854,(R (R Z7773 u37 37) u101 101),Z379⟩,⟨(R (R Z1279 u9 9) u57 57),Z5060,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2110,Z5765,Z2110,Z2110⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z6621 u37 37) u101 101) u123 123),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z4111,Z622,Z622⟩,⟨Z1485,Z5202,Z1485,Z1485⟩,⟨(R u48 Z2253 48),Z5996,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3253,Z6871,Z3253,Z3253⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4503,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z5357,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),Z6240,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3439,Z7155,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z288,Z3704,(R Z7581 u89 89),Z288⟩,⟨(R (R Z1119 u21 21) u54 54),Z4909,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1968,Z5657,Z1968,Z1968⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R (R Z6502 u37 37) u89 89) u101 101),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u10 Z472 10),Z3872,Z7820,(R u10 Z472 10)⟩,⟨(R Z1359 u74 74),Z5087,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u10 Z2146 10),Z5825,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R Z3103 u123 123),Z6662,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z656,Z4171,Z656,Z656⟩,⟨(R u32 Z1532 32),Z5242,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),Z6040,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3319,(R Z6982 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4619,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1751,Z5394,Z1751,Z1751⟩,⟨(R u112 Z2436 112),(R Z6288 u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3493,(R (R Z7362 u37 37) u101 101),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3561,(R (R Z7445 u37 37) u101 101),Z141⟩,⟨(R (R Z985 u67 67) u81 81),Z4735,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R Z1815 u67 67),Z5522,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u112 Z2484 112),(R Z6344 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z315,Z3764,(R (R Z7695 u89 89) u123 123),Z315⟩,⟨Z1180,Z4961,Z1180,Z1180⟩,⟨Z2030,Z5700,Z2030,Z2030⟩,⟨(R Z2891 u119 119),Z6558,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z545,Z4003,Z545,Z545⟩,⟨(R (R Z1410 u89 89) u123 123),Z5135,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨Z2191,Z5863,Z2191,Z2191⟩,⟨Z3141,(R Z6795 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R Z720 u74 74),Z4299,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1580 32),Z5280,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2343 u101 101),(R Z6096 u123 123),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3359,Z7061,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z186,Z3632,(R Z7512 u89 89),Z186⟩,⟨Z1017,Z4779,Z1017,Z1017⟩,⟨Z1846,Z5563,Z1846,Z1846⟩,⟨Z2646,(R Z6394 u123 123),Z2646,Z2646⟩⟩,⟨⟨Z353,Z3827,(R (R Z7732 u89 89) u123 123),Z353⟩,⟨(R u96 Z1232 96),Z5012,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z5738,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2988,(R Z6596 u123 123),Z2988,Z2988⟩⟩,⟨⟨Z590,Z4063,Z590,Z590⟩,⟨(R u96 Z1446 96),Z5178,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2230,Z5956,Z2230,Z2230⟩,⟨Z3190,(R Z6836 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z761,Z4439,Z761,Z761⟩,⟨(R u96 Z1643 96),Z5312,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),(R (R Z6138 u37 37) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3417,(R (R Z7126 u89 89) u123 123),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z261,Z3671,(R (R Z7543 u37 37) u101 101),Z261⟩,⟨Z1038,Z4861,Z1038,Z1038⟩,⟨Z1868,Z5610,Z1868,Z1868⟩,⟨(R Z2675 u114 114),Z6426,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z386,Z3858,Z7779,Z386⟩,⟨(R u10 Z1313 10),Z5064,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨Z2119,Z5776,Z2119,Z2119⟩,⟨Z3054,(R (R Z6625 u37 37) u101 101),Z3054,Z3054⟩⟩,⟨⟨Z632,Z4127,Z632,Z632⟩,⟨Z1502,Z5221,Z1502,Z1502⟩,⟨(R u48 Z2260 48),Z6002,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3262 u119 119) u123 123),(R (R Z6893 u37 37) u101 101),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4536,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1659,Z5363,Z1659,Z1659⟩,⟨(R u48 Z2407 48),(R Z6252 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3447,Z7317,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z292,Z3716,(R (R Z7597 u37 37) u101 101),Z292⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4916,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1977,Z5668,Z1977,Z1977⟩,⟨(R u55 Z2790 55),(R Z6508 u89 89),(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z3876,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨Z1372,Z5104,Z1372,Z1372⟩,⟨(R u10 Z2156 10),Z5831,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3108,Z6672,Z3108,Z3108⟩⟩,⟨⟨(R Z666 u69 69),Z4187,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1546 96),Z5250,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2302,Z6050,Z2302,Z2302⟩,⟨Z3323,(R Z6986 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z926,Z4663,Z926,Z926⟩,⟨(R Z1761 u114 114),Z5405,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2461 48),Z6298,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3500,(R (R Z7374 u37 37) u101 101),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R Z7395 u123 123),(R u65 Z21 65)⟩,⟨Z936,Z4691,Z936,Z936⟩,⟨(R Z1787 u3 3),Z5415,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2473 112),Z6312,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3735,(R (R Z7606 u37 37) u101 101),(R Z297 u69 69)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4927,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u55 Z1996 55),Z5684,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2801 55),(R (R Z6526 u89 89) u123 123),(R u55 Z2801 55),(R u55 Z2801 55)⟩⟩,⟨⟨Z519,Z3881,Z519,Z519⟩,⟨Z1377,Z5117,Z1377,Z1377⟩,⟨Z2168,Z5842,Z2168,Z2168⟩,⟨Z3119,(R Z6720 u89 89),Z3119,Z3119⟩⟩,⟨⟨(R u10 Z676 10),Z4231,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1557 96),Z5258,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2316 u37 37),Z6064,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3328,Z7006,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3591,(R (R Z7465 u37 37) u101 101),(R (R Z162 u2 2) u3 3)⟩,⟨Z991,Z4751,Z991,Z991⟩,⟨Z1821,Z5529,Z1821,Z1821⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6364,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R Z323 u3 3),Z3773,(R (R Z7703 u89 89) u123 123),(R Z323 u3 3)⟩,⟨(R u32 Z1203 32),Z4983,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),Z5707,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2958,(R (R Z6569 u37 37) u101 101),Z2958,Z2958⟩⟩,⟨⟨Z557,Z4021,Z557,Z557⟩,⟨(R u32 Z1418 32),Z5141,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2204,Z5869,Z2204,Z2204⟩,⟨(R Z3156 u117 117),Z6805,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z736,Z4347,Z736,Z736⟩,⟨(R u96 Z1602 96),Z5291,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2348,Z6110,Z2348,Z2348⟩,⟨Z3384,(R Z7084 u89 89),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3642,(R Z7519 u89 89),(R Z191 u67 67)⟩,⟨Z1023,Z4812,Z1023,Z1023⟩,⟨Z1852,Z5576,Z1852,Z1852⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6408 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z363,Z3832,(R (R Z7742 u37 37) u101 101),Z363⟩,⟨(R u96 Z1242 96),Z5031,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2079,Z5745,Z2079,Z2079⟩,⟨(R Z2997 u114 114),(R (R Z6604 u37 37) u101 101),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z613 u74 74),Z4083,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1457 96),Z5186,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2239 u123 123),Z5970,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3207,(R Z6854 u123 123),Z3207,Z3207⟩⟩,⟨⟨Z768,Z4455,Z768,Z768⟩,⟨(R u96 Z1648 96),Z5338,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6158,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3427,(R Z7143 u123 123),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3682,Z7551,(R Z269 u2 2)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4879,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1946 u37 37),Z5636,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z6444 u123 123),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z404,Z3863,(R (R Z7802 u37 37) u101 101),Z404⟩,⟨Z1348,Z5069,Z1348,Z1348⟩,⟨Z2131,Z5784,Z2131,Z2131⟩,⟨Z3077,Z6632,Z3077,Z3077⟩⟩,⟨⟨(R Z640 u9 9),Z4147,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R Z1515 u89 89),Z5229,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2274 112),Z6020,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6938 u37 37) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4577,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5372,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2429 112),Z6266,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,(R Z7344 u89 89),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3530,(R Z7409 u123 123),(R u65 Z62 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4711,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1796,Z5436,Z1796,Z1796⟩,⟨(R u112 Z2477 112),Z6322,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z302,Z3756,(R Z7616 u123 123),Z302⟩,⟨(R u118 Z1140 118),Z4932,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2021,Z5692,Z2021,Z2021⟩,⟨(R u55 (R Z2809 u51 51) 55),Z6536,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3975,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1382,Z5124,Z1382,Z1382⟩,⟨Z2183,Z5854,Z2183,Z2183⟩,⟨(R Z3126 u57 57),(R Z6737 u89 89),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z680,Z4251,Z680,Z680⟩,⟨(R u96 Z1561 96),Z5264,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2327,(R (R Z6071 u37 37) u101 101),Z2327,Z2327⟩,⟨Z3337,(R (R (R Z7014 u37 37) u101 101) u123 123),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z179,Z3614,Z7491,Z179⟩,⟨Z1001,Z4763,Z1001,Z1001⟩,⟨Z1833,Z5543,Z1833,Z1833⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R Z6372 u37 37) u101 101),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩⟩,⟨⟨Z336,Z3799,(R (R (R (R Z7710 u37 37) u89 89) u101 101) u123 123),Z336⟩,⟨(R u32 Z1212 32),Z4988,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),Z5716,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6574,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4035,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1426 32),Z5146,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2211,Z5875,Z2211,Z2211⟩,⟨Z3177,Z6815,Z3177,Z3177⟩⟩,⟨⟨Z741,Z4395,Z741,Z741⟩,⟨(R u96 Z1606 96),Z5302,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),Z6120,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,Z7094,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3649,Z7528,(R u1 Z205 1)⟩,⟨Z1028,Z4831,Z1028,Z1028⟩,⟨Z1857,Z5585,Z1857,Z1857⟩,⟨Z2661,Z6416,Z2661,Z2661⟩⟩,⟨⟨Z375,Z3849,(R Z7766 u123 123),Z375⟩,⟨Z1255,Z5056,Z1255,Z1255⟩,⟨(R (R Z2107 u9 9) u57 57),Z5751,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3009,(R (R Z6608 u37 37) u101 101),Z3009,Z3009⟩⟩,⟨⟨Z618,Z4099,Z618,Z618⟩,⟨Z1472,Z5196,Z1472,Z1472⟩,⟨(R u48 Z2243 48),Z5990,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u55 Z3226 55),(R (R (R Z6861 u37 37) u101 101) u123 123),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z774,Z4491,Z774,Z774⟩,⟨(R u96 Z1652 96),Z5349,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6168,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3434,(R (R (R Z7150 u37 37) u101 101) u123 123),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z285,Z3699,Z7565,Z285⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4902,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1963,Z5649,Z1963,Z1963⟩,⟨(R u118 Z2780 118),(R Z6498 u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3869,(R (R (R Z7815 u37 37) u101 101) u123 123),(R u65 Z450 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5077,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2136,Z5816,Z2136,Z2136⟩,⟨(R Z3099 u123 123),(R Z6648 u123 123),(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨Z648,Z4155,Z648,Z648⟩,⟨(R u32 Z1523 32),Z5239,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),Z6030,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6957 u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z905 u50 50),Z4603,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5381,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2433 112),Z6282,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3467,(R (R Z7354 u37 37) u101 101),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3557,(R Z7435 u89 89),(R u65 Z68 65)⟩,⟨Z971,Z4725,Z971,Z971⟩,⟨Z1812,Z5508,Z1812,Z1812⟩,⟨(R u112 Z2481 112),Z6338,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z309,Z3761,(R (R (R Z7689 u37 37) u89 89) u101 101),Z309⟩,⟨(R u55 Z1167 55),Z4942,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R Z2027 u101 101) u119 119),Z5696,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R u118 Z2878 118),Z6542,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z541,Z3987,Z541,Z541⟩,⟨(R Z1407 u89 89),Z5132,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2187 u74 74),Z5859,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3135,Z6784,Z3135,Z3135⟩⟩,⟨⟨Z707,Z4275,Z707,Z707⟩,⟨(R u32 Z1576 32),Z5269,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2334,Z6080,Z2334,Z2334⟩,⟨Z3352,Z7054,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z183,Z3618,Z7498,Z183⟩,⟨Z1014,Z4774,Z1014,Z1014⟩,⟨Z1843,Z5560,Z1843,Z1843⟩,⟨(R (R Z2626 u119 119) u123 123),Z6380,(R (R Z2626 u119 119) u123 123),(R (R Z2626 u119 119) u123 123)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3823,(R (R Z7716 u89 89) u123 123),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1219 32),Z5001,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z5730,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2979,Z6590,Z2979,Z2979⟩⟩,⟨⟨(R u10 Z568 10),Z4051,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u96 Z1440 96),Z5167,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2224,Z5943,Z2224,Z2224⟩,⟨(R Z3182 u54 54),(R (R (R Z6831 u37 37) u89 89) u101 101),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z747,Z4423,Z747,Z747⟩,⟨(R u32 Z1633 32),Z5306,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2362 48),Z6132,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,(R Z7121 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z251,Z3654,(R Z7537 u123 123),Z251⟩,⟨Z1035,Z4848,Z1035,Z1035⟩,⟨Z1865,Z5597,Z1865,Z1865⟩,⟨Z2672,(R (R Z6420 u37 37) u101 101),Z2672,Z2672⟩⟩,⟨⟨Z380,Z3855,(R (R (R Z7774 u37 37) u101 101) u123 123),Z380⟩,⟨(R (R Z1280 u9 9) u57 57),Z5061,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2112,Z5766,Z2112,Z2112⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z6622 u37 37) u101 101) u123 123),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z626,Z4115,Z626,Z626⟩,⟨(R Z1490 u21 21),Z5203,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2254 48),(R (R Z5997 u37 37) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z6872 u123 123),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4511,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z5359,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),Z6242,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3441,(R Z7156 u123 123),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z289,Z3706,(R Z7582 u89 89),Z289⟩,⟨(R (R Z1120 u21 21) u54 54),Z4910,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u118 Z1969 118),Z5658,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R (R Z6503 u37 37) u89 89) u101 101),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u10 Z475 10),Z3873,(R Z7840 u123 123),(R u10 Z475 10)⟩,⟨Z1360,Z5091,Z1360,Z1360⟩,⟨Z2150,Z5826,Z2150,Z2150⟩,⟨Z3104,Z6664,Z3104,Z3104⟩⟩,⟨⟨Z660,Z4172,Z660,Z660⟩,⟨(R u32 Z1533 32),Z5246,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2292,Z6042,Z2292,Z2292⟩,⟨Z3320,(R Z6983 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z920,Z4639,Z920,Z920⟩,⟨Z1753,Z5395,Z1753,Z1753⟩,⟨(R u112 Z2437 112),Z6292,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3495,(R Z7368 u123 123),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3572,(R Z7451 u123 123),Z158⟩,⟨(R (R Z986 u67 67) u81 81),Z4737,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R Z1817 u67 67),Z5524,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2485 112),Z6348,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z316,Z3765,(R (R (R Z7697 u37 37) u89 89) u101 101),Z316⟩,⟨(R u85 Z1185 85),Z4969,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2032 48),Z5702,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2924 113),Z6560,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z548,Z4007,Z548,Z548⟩,⟨(R Z1411 u123 123),Z5137,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2193,Z5864,Z2193,Z2193⟩,⟨Z3147,(R (R Z6798 u37 37) u101 101),Z3147,Z3147⟩⟩,⟨⟨Z721,Z4301,Z721,Z721⟩,⟨(R u32 Z1582 32),Z5286,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2344,Z6098,Z2344,Z2344⟩,⟨Z3370,Z7062,Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z187,Z3633,(R Z7513 u89 89),Z187⟩,⟨Z1018,Z4783,Z1018,Z1018⟩,⟨Z1847,Z5564,Z1847,Z1847⟩,⟨Z2647,(R Z6396 u123 123),Z2647,Z2647⟩⟩,⟨⟨Z354,Z3828,(R (R Z7733 u37 37) u101 101),Z354⟩,⟨(R u96 Z1235 96),Z5014,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z5741,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2991,Z6600,Z2991,Z2991⟩⟩,⟨⟨Z599,Z4067,Z599,Z599⟩,⟨(R u96 Z1450 96),Z5182,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2233,Z5958,Z2233,Z2233⟩,⟨(R u118 Z3192 118),(R (R Z6837 u89 89) u123 123),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z763,Z4443,Z763,Z763⟩,⟨(R u96 Z1644 96),Z5330,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),(R (R Z6140 u37 37) u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3418,(R (R Z7129 u37 37) u101 101),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z262,Z3672,(R (R (R Z7544 u37 37) u101 101) u123 123),Z262⟩,⟨Z1039,Z4862,Z1039,Z1039⟩,⟨Z1869,Z5614,Z1869,Z1869⟩,⟨(R Z2676 u114 114),Z6428,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z392,Z3859,(R Z7794 u123 123),Z392⟩,⟨(R u10 Z1315 10),Z5065,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨Z2121,Z5778,Z2121,Z2121⟩,⟨Z3055,(R (R Z6626 u37 37) u101 101),Z3055,Z3055⟩⟩,⟨⟨Z633,Z4131,Z633,Z633⟩,⟨(R u85 Z1506 85),Z5222,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2261 48),Z6004,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3264,Z6894,Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4543,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5365,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2408 48),Z6254,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3451,(R Z7318 u123 123),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z293,Z3719,Z7602,Z293⟩,⟨(R u85 Z1126 85),Z4921,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u55 Z1983 55),Z5669,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u55 Z2791 55),(R Z6510 u89 89),(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z3877,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z1373,Z5105,Z1373,Z1373⟩,⟨Z2157,Z5832,Z2157,Z2157⟩,⟨Z3109,(R Z6704 u123 123),Z3109,Z3109⟩⟩,⟨⟨(R Z668 u69 69),Z4199,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1547 96),Z5252,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2305,Z6052,Z2305,Z2305⟩,⟨Z3324,(R Z6989 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4671,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1762 u114 114),Z5409,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2462 48),Z6300,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3501,(R (R (R Z7375 u37 37) u101 101) u123 123),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3512,Z7402,(R u65 Z23 65)⟩,⟨Z941,Z4692,Z941,Z941⟩,⟨(R (R Z1788 u3 3) u51 51),Z5416,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2474 112),Z6314,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3737,(R (R Z7609 u37 37) u101 101),(R Z298 u69 69)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4929,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u55 Z1997 55),Z5686,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2802 55),(R (R Z6528 u89 89) u123 123),(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z522,Z3886,Z522,Z522⟩,⟨Z1379,Z5119,Z1379,Z1379⟩,⟨Z2170,Z5849,Z2170,Z2170⟩,⟨Z3120,(R (R Z6723 u37 37) u101 101),Z3120,Z3120⟩⟩,⟨⟨(R u10 Z677 10),Z4235,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u96 Z1558 96),Z5259,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2317 u37 37),Z6066,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3331,(R (R Z7009 u37 37) u101 101),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3595,(R (R (R Z7466 u37 37) u101 101) u123 123),(R (R Z164 u2 2) u3 3)⟩,⟨Z992,Z4755,Z992,Z992⟩,⟨Z1822,Z5530,Z1822,Z1822⟩,⟨(R u113 Z2512 113),(R (R Z6369 u37 37) u101 101),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3774,(R (R (R Z7705 u37 37) u89 89) u101 101),(R Z326 u3 3)⟩,⟨(R u32 Z1206 32),Z4984,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),Z5712,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2959,(R (R Z6570 u37 37) u101 101),Z2959,Z2959⟩⟩,⟨⟨(R Z559 u67 67),Z4023,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1419 32),Z5143,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2205,Z5870,Z2205,Z2205⟩,⟨(R Z3157 u117 117),(R Z6807 u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z738,Z4371,Z738,Z738⟩,⟨(R u96 Z1603 96),Z5293,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),Z6114,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,(R (R Z7087 u37 37) u101 101),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3644,(R (R Z7520 u89 89) u123 123),(R Z192 u67 67)⟩,⟨Z1024,Z4814,Z1024,Z1024⟩,⟨Z1853,Z5577,Z1853,Z1853⟩,⟨(R (R Z2652 u50 50) u51 51),Z6410,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z366,Z3842,(R (R Z7745 u37 37) u101 101),Z366⟩,⟨(R u96 Z1244 96),Z5037,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z5746,Z2083,Z2083⟩,⟨(R Z2998 u114 114),(R (R Z6605 u37 37) u101 101),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z614 u74 74),Z4087,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1458 96),Z5189,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2240 u123 123),Z5974,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3211,(R (R Z6856 u37 37) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z771,Z4459,Z771,Z771⟩,⟨(R u96 Z1649 96),Z5339,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z6160,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3428,(R (R Z7145 u37 37) u101 101),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3684,Z7554,(R Z270 u2 2)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4880,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5637,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 Z2774 118),Z6448,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z405,Z3864,(R (R Z7805 u37 37) u101 101),Z405⟩,⟨Z1351,Z5070,Z1351,Z1351⟩,⟨Z2133,Z5785,Z2133,Z2133⟩,⟨Z3078,Z6642,Z3078,Z3078⟩⟩,⟨⟨(R Z643 u9 9),Z4148,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1520 32),Z5235,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),(R Z6022 u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6951 u37 37) u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4579,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5374,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2430 112),Z6268,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3460,(R (R (R Z7345 u37 37) u89 89) u101 101),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3531,Z7410,(R u65 Z64 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z4717,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1797,Z5451,Z1797,Z1797⟩,⟨(R u112 Z2478 112),Z6324,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z303,Z3758,Z7617,Z303⟩,⟨Z1148,Z4938,Z1148,Z1148⟩,⟨(R (R Z2024 u101 101) u119 119),Z5693,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R (R Z6537 u37 37) u101 101),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3977,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1385,Z5126,Z1385,Z1385⟩,⟨(R Z2184 u74 74),Z5855,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3130 u57 57),(R (R Z6740 u37 37) u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u10 Z690 10),Z4259,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1572,Z5265,Z1572,Z1572⟩,⟨Z2328,Z6074,Z2328,Z2328⟩,⟨Z3339,(R (R Z7015 u37 37) u101 101),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z180,Z3615,Z7492,Z180⟩,⟨Z1003,Z4771,Z1003,Z1003⟩,⟨Z1834,Z5547,Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z6374,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z346,Z3800,(R (R (R Z7711 u37 37) u89 89) u101 101),Z346⟩,⟨(R u32 Z1215 32),Z4992,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z5720,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6576,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z564 u67 67),Z4039,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1430 32),Z5147,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2214,Z5879,Z2214,Z2214⟩,⟨(R Z3179 u54 54),Z6817,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z742,Z4399,Z742,Z742⟩,⟨(R u96 Z1607 96),Z5303,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),(R Z6126 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,(R (R Z7099 u37 37) u101 101),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z3651,(R (R Z7531 u37 37) u101 101),(R (R Z218 u21 21) u37 37)⟩,⟨Z1029,Z4837,Z1029,Z1029⟩,⟨Z1858,Z5586,Z1858,Z1858⟩,⟨Z2662,(R (R Z6417 u37 37) u101 101),Z2662,Z2662⟩⟩,⟨⟨Z377,Z3850,(R (R Z7769 u37 37) u101 101),Z377⟩,⟨(R Z1275 u9 9),Z5057,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5752,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3018,(R (R Z6618 u37 37) u101 101),Z3018,Z3018⟩⟩,⟨⟨Z620,Z4103,Z620,Z620⟩,⟨Z1473,Z5197,Z1473,Z1473⟩,⟨(R u48 Z2247 48),Z5992,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u55 Z3228 55),(R (R Z6862 u37 37) u101 101),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z775,Z4492,Z775,Z775⟩,⟨(R u96 Z1653 96),Z5353,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,Z6234,Z2401,Z2401⟩,⟨Z3436,(R (R Z7151 u37 37) u101 101),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z286,Z3701,(R Z7566 u123 123),Z286⟩,⟨Z1095,Z4903,Z1095,Z1095⟩,⟨(R u118 Z1966 118),Z5651,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z6500 u89 89),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3870,(R (R Z7816 u37 37) u101 101),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5078,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2144,Z5823,Z2144,Z2144⟩,⟨(R Z3100 u123 123),Z6650,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z650,Z4159,Z650,Z650⟩,⟨(R u32 Z1530 32),Z5240,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),Z6032,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3317,Z6958,Z3317,Z3317⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4611,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5391,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2434 112),Z6284,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3488,Z7356,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3559,(R (R (R Z7436 u37 37) u89 89) u101 101),(R u65 Z71 65)⟩,⟨Z980,Z4727,Z980,Z980⟩,⟨(R Z1813 u67 67),Z5511,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2482 112),Z6340,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z310,Z3762,(R Z7690 u89 89),Z310⟩,⟨(R u85 Z1175 85),Z4946,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2028 u119 119),Z5697,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u118 Z2879 118),Z6546,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z542,Z3991,Z542,Z542⟩,⟨(R (R Z1408 u89 89) u123 123),Z5133,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R Z2188 u74 74),Z5861,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3137,(R (R Z6785 u37 37) u101 101),Z3137,Z3137⟩⟩,⟨⟨(R Z718 u74 74),Z4279,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1577 32),Z5271,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2340,Z6092,Z2340,Z2340⟩,⟨Z3353,Z7058,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z184,Z3619,(R Z7499 u123 123),Z184⟩,⟨Z1015,Z4776,Z1015,Z1015⟩,⟨Z1844,Z5561,Z1844,Z1844⟩,⟨Z2628,Z6390,Z2628,Z2628⟩⟩,⟨⟨(R Z350 u69 69),Z3824,(R Z7720 u89 89),(R Z350 u69 69)⟩,⟨(R u32 Z1221 32),Z5002,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z5731,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,Z6592,Z2984,Z2984⟩⟩,⟨⟨(R u10 Z569 10),Z4055,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u96 Z1444 96),Z5173,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,Z5951,Z2226,Z2226⟩,⟨(R Z3184 u54 54),(R Z6832 u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z748,Z4431,Z748,Z748⟩,⟨(R u32 Z1636 32),Z5309,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),Z6134,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3412,(R Z7122 u89 89),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z255,Z3656,(R (R Z7539 u37 37) u101 101),Z255⟩,⟨Z1036,Z4854,Z1036,Z1036⟩,⟨Z1866,Z5601,Z1866,Z1866⟩,⟨Z2673,Z6422,Z2673,Z2673⟩⟩,⟨⟨Z382,Z3856,(R (R Z7775 u37 37) u101 101),Z382⟩,⟨Z1307,Z5062,Z1307,Z1307⟩,⟨Z2113,Z5767,Z2113,Z2113⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z6623 u37 37) u101 101) u123 123),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z627,Z4119,Z627,Z627⟩,⟨(R u85 Z1500 85),Z5211,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2255 48),(R (R Z5998 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3259 u119 119) u123 123),Z6887,(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4512,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z5360,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z6244,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3445,(R (R Z7299 u37 37) u101 101),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z290,Z3708,(R (R Z7589 u37 37) u101 101),Z290⟩,⟨(R u85 Z1122 85),Z4911,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u118 Z1970 118),Z5661,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R (R Z6504 u37 37) u89 89) u101 101),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u10 Z478 10),Z3874,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1370,Z5097,Z1370,Z1370⟩,⟨(R u10 Z2154 10),Z5827,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3105,(R Z6666 u123 123),Z3105,Z3105⟩⟩,⟨⟨Z663,Z4175,Z663,Z663⟩,⟨(R u32 Z1534 32),Z5247,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z6046,Z2295,Z2295⟩,⟨Z3321,(R (R (R Z6984 u37 37) u89 89) u101 101),Z3321,Z3321⟩⟩,⟨⟨Z921,Z4645,Z921,Z921⟩,⟨Z1756,Z5396,Z1756,Z1756⟩,⟨(R u48 Z2456 48),Z6294,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3496,(R (R Z7370 u37 37) u101 101),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3578,(R (R Z7453 u37 37) u101 101),Z159⟩,⟨(R (R Z988 u67 67) u81 81),Z4741,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1818,Z5525,Z1818,Z1818⟩,⟨(R u112 Z2487 112),Z6350,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z320,Z3767,(R Z7698 u89 89),Z320⟩,⟨(R u85 Z1186 85),Z4973,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2035 48),Z5703,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2927 113),(R Z6564 u123 123),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z550,Z4009,Z550,Z550⟩,⟨(R (R Z1412 u89 89) u123 123),Z5138,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2200,Z5865,Z2200,Z2200⟩,⟨(R Z3152 u117 117),Z6799,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z723 u74 74),Z4303,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1599 96),Z5287,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2345 u101 101),Z6100,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3373,Z7068,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3637,(R (R (R Z7514 u37 37) u89 89) u101 101),(R Z188 u67 67)⟩,⟨Z1019,Z4785,Z1019,Z1019⟩,⟨Z1848,Z5565,Z1848,Z1848⟩,⟨Z2648,Z6398,Z2648,Z2648⟩⟩,⟨⟨Z356,Z3829,Z7734,Z356⟩,⟨(R u96 Z1236 96),Z5015,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),Z5742,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2993 u114 114),(R (R Z6601 u37 37) u101 101),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z600,Z4071,Z600,Z600⟩,⟨(R u96 Z1451 96),Z5183,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2236 u123 123),Z5960,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u118 Z3193 118),(R (R Z6840 u37 37) u101 101),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z764,Z4444,Z764,Z764⟩,⟨(R u96 Z1645 96),Z5335,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6142,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3420,(R Z7135 u123 123),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z263,Z3675,(R (R Z7545 u37 37) u101 101),Z263⟩,⟨Z1040,Z4863,Z1040,Z1040⟩,⟨Z1870,Z5625,Z1870,Z1870⟩,⟨(R Z2677 u114 114),Z6438,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z400,Z3860,(R (R Z7797 u37 37) u101 101),Z400⟩,⟨Z1316,Z5066,Z1316,Z1316⟩,⟨Z2122,Z5780,Z2122,Z2122⟩,⟨Z3060,(R (R Z6627 u37 37) u101 101),Z3060,Z3060⟩⟩,⟨⟨Z634,Z4135,Z634,Z634⟩,⟨(R u85 Z1507 85),Z5223,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2266,Z6006,Z2266,Z2266⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6898,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4555,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5368,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2410 48),Z6260,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,Z7319,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3726,(R Z7603 u123 123),(R Z294 u69 69)⟩,⟨(R u85 Z1127 85),Z4923,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u55 Z1987 55),Z5671,(R u55 Z1987 55),(R u55 Z1987 55)⟩,⟨(R u55 Z2795 55),(R Z6512 u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z3878,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1374,Z5110,Z1374,Z1374⟩,⟨Z2164,Z5834,Z2164,Z2164⟩,⟨Z3113,Z6708,Z3113,Z3113⟩⟩,⟨⟨(R Z669 u69 69),Z4203,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1548 96),Z5253,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2307,(R Z6058 u89 89),Z2307,Z2307⟩,⟨Z3325,(R (R Z6990 u89 89) u123 123),Z3325,Z3325⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4675,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R Z1763 u114 114),Z5411,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2468 48),(R Z6306 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3503,(R (R Z7376 u37 37) u101 101),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43916 ok43916)
