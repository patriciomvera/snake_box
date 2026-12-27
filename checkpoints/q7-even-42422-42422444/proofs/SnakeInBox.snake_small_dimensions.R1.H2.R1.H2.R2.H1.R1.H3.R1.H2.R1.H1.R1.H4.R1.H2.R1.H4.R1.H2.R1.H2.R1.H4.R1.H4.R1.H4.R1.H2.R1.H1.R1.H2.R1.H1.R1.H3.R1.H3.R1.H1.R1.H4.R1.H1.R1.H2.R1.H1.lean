import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s42369 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3195205) (lf 882783599672721422) (lf 2113542)) (node (lf 100067236438178) (lf 7895909104260166680592) (lf 100067236438178) (lf 100067236438178)) (node (lf 1477229061188648968) (lf 8043699246124900122670) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16712081577) (lf 90170758905892) (lf 16712081577) (lf 16712081577))) (node (node (lf 112711552835723) (lf 3539321) (lf 115455969345558) (lf 112711552835723)) (node (lf 855780697969049742) (lf 7527046284777389129752) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972619) (lf 8855364999165921312826) (lf 14966972619) (lf 14966972619)) (node (lf 9150688575524852891828) (lf 141304022384748) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 151738242203676) (lf 1134996726765027356) (lf 9224119724561060380708) (lf 151738242203676)) (node (lf 135252682399910) (lf 7896026204447548293148) (lf 135252682399910) (lf 135252682399910)) (node (lf 65426915254355) (lf 88521021857818) (lf 65426915254355) (lf 65426915254355)) (node (lf 114852675792889672658419772) (lf 9002758780282980319240) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103364831715482) (lf 1144013272338382900) (lf 9076743947946906239044) (lf 103364831715482)) (node (lf 4228309039) (lf 9298140884738121613342) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 88520216379406) (lf 6241869853) (lf 6241869853)) (node (lf 3522833) (lf 9002758782482003574796) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543577607) (lf 3457357) (lf 1098956382189486094) (lf 1543577607)) (node (lf 11879653541) (lf 7600833256674315042832) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 7379517383576880857140) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868396) (lf 91270270533670) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1171471) (lf 3506559) (lf 7231862351899992031258) (lf 1171471)) (node (lf 16174686383) (lf 8043618169236979400728) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 9371864833728054919240) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672183) (lf 630578721870413832) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1677910025) (lf 774711505823563816) (lf 9076743930354720194596) (lf 1677910025)) (node (lf 12416622761) (lf 9298077833243826683932) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 882794046778015752) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711701987074490430) (lf 945830695786921992) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122606218076303) (lf 981886984287633466) (lf 111058057265226) (lf 122606218076303)) (node (lf 9371806279240076607646) (lf 6862999537914772619308) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523603999) (lf 107756703195158) (lf 8523603999) (lf 8523603999)) (node (lf 3293467) (lf 9076743917160580661260) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205143287027277830) (lf 3440993) (lf 1107970178647539734) (lf 9740205143287027277830)) (node (lf 3020201997) (lf 9371783738148436525072) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 7822347327737772490804) (lf 1679437) (lf 1679437)) (node (lf 62129856946225) (lf 1157559257807093828) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113811198828687) (lf 1144003925214478352) (lf 7453367395972985421850) (lf 113811198828687)) (node (lf 499765) (lf 6641539521041959993372) (lf 499765) (lf 499765)) (node (lf 120410953392339) (lf 9150666036628746534988) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130777) (lf 747672307484508168) (lf 16712130777) (lf 16712130777))) (node (node (lf 50031738724379) (lf 900814494413422636) (lf 9076680881059448520742) (lf 50031738724379)) (node (lf 104466222637210) (lf 8855220868584682405918) (lf 104466222637210) (lf 104466222637210)) (node (lf 1794139) (lf 725164211797442572) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 6051171644292049518604) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 1135023665269669972) (lf 9224480037820018114642) (lf 1351843)) (node (lf 1450145) (lf 8043681230626878980140) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 141303753916438) (lf 1827033) (lf 1827033)) (node (lf 3309861) (lf 1098956382188781582) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10403029131) (lf 3441009) (lf 1098969576328445974) (lf 10403029131)) (node (lf 3288719399) (lf 6346382606463792283672) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082885) (lf 8855355989767643299894) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528305913909) (lf 141301337915474) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114908697059465) (lf 1134996726496591896) (lf 84669778198554) (lf 114908697059465)) (node (lf 3825655847) (lf 7527046286976412385308) (lf 3825655847) (lf 3825655847)) (node (lf 7852433491) (lf 9298239993616737894484) (lf 7852433491) (lf 7852433491)) (node (lf 140204713140459) (lf 9076491713382424199176) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 120409073901723) (lf 963865988708352046) (lf 1125991174495895590) (lf 120409073901723)) (node (lf 8389107741) (lf 9150422816960100646942) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 1157560353560641548) (lf 138003676356819) (lf 138003676356819)) (node (lf 3424519) (lf 7748326142271943819276) (lf 3424519) (lf 3424519))) (node (node (lf 8412490009117514285188) (lf 6420151563962208682000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 9150666019036560490540) (lf 125908377247941) (lf 125908377247941)) (node (lf 133056612303010) (lf 1098966830100152346) (lf 133056612303010) (lf 133056612303010)) (node (lf 3195187) (lf 738668411462385678) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 7748542316153569624078) (lf 1204363)) (node (lf 26940786663433) (lf 9371648630159615164432) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270277) (lf 8043708253324154880046) (lf 14564270277) (lf 14564270277)) (node (lf 136355549839528) (lf 1157560355171254308) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 112710479126669) (lf 3277179) (lf 1126015363751493654) (lf 112710479126669)) (node (lf 3288719401) (lf 7527055291976643887128) (lf 3288719401) (lf 3288719401)) (node (lf 999913480378728590) (lf 9298113878533520130106) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 8523817079) (lf 137449758998638) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238247673863) (lf 783715955963707422) (lf 9002893903664964468772) (lf 30238247673863)) (node (lf 3825655833) (lf 7822257242551085383708) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856315822102) (lf 141304022384673) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 139105067245757) (lf 7748515291257270468616) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 17044242358287) (lf 954863187500105782) (lf 1107993268392394820) (lf 17044242358287)) (node (lf 8523341871) (lf 9372026940224896368670) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 141296774529038) (lf 8389369933) (lf 8389369933)) (node (lf 3326229) (lf 7748515293456293724172) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617434119) (lf 3162451) (lf 1107963581578461198) (lf 2617434119)) (node (lf 12416524425) (lf 9371720687753653223440) (lf 12416524425) (lf 12416524425)) (node (lf 181425459003467) (lf 8855256909476329340980) (lf 181425459003467) (lf 181425459003467)) (node (lf 7584211023) (lf 1157560355305472038) (lf 7584211023) (lf 7584211023))) (node (node (lf 43433863553039) (lf 734173610343907344) (lf 738675008666370074) (lf 43433863553039)) (node (lf 11879653521) (lf 9150503878454858579992) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 9150512914241415659596) (lf 14027432137) (lf 14027432137)) (node (lf 140204310192311) (lf 5682236760618164142088) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3825410057) (lf 837761900606865448) (lf 1107975676206350372) (lf 3825410057)) (node (lf 16711622825) (lf 9372026939125384740892) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 1157540562082611208) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099733975230) (lf 9224317867551502254088) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581619609754) (lf 1144016570873266234) (lf 1107996566927294538) (lf 999903581619609754)) (node (lf 1564861) (lf 9150395803058917769260) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 111061479538710) (lf 14967070879) (lf 14967070879)) (node (lf 3473693) (lf 1098955282677874700) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110510650499205) (lf 3539297) (lf 909817289648668694) (lf 110510650499205)) (node (lf 7315234829) (lf 9371864802941729341456) (lf 7315234829) (lf 7315234829)) (node (lf 59928551710789) (lf 9150566944242804670516) (lf 59928551710789) (lf 59928551710789)) (node (lf 16174948529) (lf 945866983227408458) (lf 16174948529) (lf 16174948529))) (node (node (lf 927837191354318991) (lf 774708756306296856) (lf 9002893898167406329882) (lf 927837191354318991)) (node (lf 958517) (lf 7526983236581629083676) (lf 958517) (lf 958517)) (node (lf 120410953375891) (lf 9372062994310682837068) (lf 120410953375891) (lf 120410953375891)) (node (lf 16711884985) (lf 74774038626312) (lf 16711884985) (lf 16711884985))) (node (node (lf 1270064576834273307) (lf 963864889196724268) (lf 909818391576526886) (lf 1270064576834273307)) (node (lf 137451571470490) (lf 6862999530218191224862) (lf 137451571470490) (lf 137451571470490)) (node (lf 51133398212635) (lf 1157516373094875148) (lf 51133398212635) (lf 51133398212635)) (node (lf 3252619) (lf 7748272099076415275020) (lf 3252619) (lf 3252619))) (node (node (lf 1315079681447624741) (lf 1117010366271782998) (lf 1126035154961088620) (lf 1315079681447624741)) (node (lf 1613893) (lf 8855355984270085161004) (lf 1613893) (lf 1613893)) (node (lf 1777873) (lf 1157515274522755098) (lf 1777873) (lf 1777873)) (node (lf 3424553) (lf 6125012664882062114830) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13624369291) (lf 3539313) (lf 945863679390810134) (lf 13624369291)) (node (lf 3154436111) (lf 7895909108658213191704) (lf 3154436111) (lf 3154436111)) (node (lf 114362968260804) (lf 9298122883533751631926) (lf 114362968260804) (lf 114362968260804)) (node (lf 1675407238955171892) (lf 141301337931858) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7674638256168252850316) (lf 774708756574732316) (lf 1098962979259269146) (lf 7674638256168252850316)) (node (lf 3691307031) (lf 9297933718055750565916) (lf 3691307031) (lf 3691307031)) (node (lf 64327672045637) (lf 9298239994716249522262) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067163835) (lf 7453223270889304653832) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 8043492070650799079562) (lf 1135002774548742190) (lf 9076897053841562697766) (lf 8043492070650799079562)) (node (lf 16980091067) (lf 7822338308443889827870) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 141296773808142) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178765) (lf 7453223273088327909388) (lf 3178765) (lf 3178765))) (node (node (lf 30239724216359) (lf 7600743184681767469072) (lf 30239724216359) (lf 30239724216359)) (node (lf 954875284611965060) (lf 9372062976718496792620) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16443547845) (lf 1125988427864424474) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 9224110705267177717774) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 9463472261) (lf 3539273) (lf 9076707889463073259534) (lf 9463472261)) (node (lf 10920724719606218129416) (lf 7600770206279531741200) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399305) (lf 9371873826633658515502) (lf 14027399305) (lf 14027399305)) (node (lf 1117024664285675688) (lf 909818389160312865) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 112711552835717) (lf 3391869) (lf 137447141638166) (lf 112711552835717)) (node (lf 3288702993) (lf 7527082313574408159256) (lf 3288702993) (lf 3288702993)) (node (lf 7583965263) (lf 9298140900131284402234) (lf 7583965263) (lf 7583965263)) (node (lf 8121147447) (lf 1157562559563251828) (lf 8121147447) (lf 8121147447))) (node (node (lf 47830836371463) (lf 927831144039825438) (lf 909817291930681380) (lf 47830836371463)) (node (lf 8120639541) (lf 9150422815860589019164) (lf 8120639541) (lf 8120639541)) (node (lf 14967038163) (lf 1157502079175065608) (lf 14967038163) (lf 14967038163)) (node (lf 2089087) (lf 9076680864566774104072) (lf 2089087) (lf 2089087))) (node (node (lf 52231030431771) (lf 1116992774085738550) (lf 1126007667170328644) (lf 52231030431771)) (node (lf 12819325087) (lf 8043618178033072422952) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 1157560353694859278) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 7748542315054057996300) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666164743) (lf 3342675) (lf 738675003700232214) (lf 22541666164743)) (node (lf 19998818348) (lf 7822230214356251344912) (lf 19998818348) (lf 19998818348)) (node (lf 113813212455051) (lf 7896044232040197341236) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129856700463) (lf 1157536168062566468) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863667727) (lf 810737552788455440) (lf 7231871359099246788634) (lf 43433863667727)) (node (lf 168229171806260) (lf 9298122867041077215256) (lf 168229171806260) (lf 168229171806260)) (node (lf 14027399313) (lf 9150539935839179931724) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371592886) (lf 7453124191697502322696) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 101165808427144) (lf 981877088682983464) (lf 9076897052742051069988) (lf 101165808427144)) (node (lf 516155) (lf 6862963501421172195358) (lf 516155) (lf 516155)) (node (lf 16711885015) (lf 1157559253780561928) (lf 16711885015) (lf 16711885015)) (node (lf 1056895) (lf 1125974681821478920) (lf 1056895) (lf 1056895))) (node (node (lf 270367) (lf 1080976071694614604) (lf 115456103776338) (lf 270367)) (node (lf 2105535) (lf 7379535393577343860780) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 17247862806) (lf 17114587343) (lf 17114587343)) (node (lf 3440927) (lf 693632409685639182) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110512261177481) (lf 3244397) (lf 1098968476816801814) (lf 110512261177481)) (node (lf 103915460010125) (lf 8855419019271705673744) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 9372026952319524274228) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662547) (lf 111061479833674) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854093) (lf 837759151089598488) (lf 909811794372542490) (lf 26939175854093)) (node (lf 134702859460773) (lf 8043492070646436053020) (lf 134702859460773) (lf 134702859460773)) (node (lf 981902380739747986) (lf 9371927887421373104206) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827377979451) (lf 1125974681820774408) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120407194837147) (lf 1144008874291871788) (lf 945847188461338662) (lf 120407194837147)) (node (lf 4094124077) (lf 9297978755151535980574) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 945844441829752844) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 9076437672385918910476) (lf 3326211) (lf 3326211))) (node (node (lf 160532187676709) (lf 1117024659922944112) (lf 9224480056511715786868) (lf 160532187676709)) (node (lf 178125984563269) (lf 8855364991469339918380) (lf 178125984563269) (lf 178125984563269)) (node (lf 1712289) (lf 882794047985975322) (lf 1712289) (lf 1712289)) (node (lf 3244331) (lf 693632415188598798) (lf 3244331) (lf 3244331)))) (node (node (node (lf 42333143965709) (lf 3342709) (lf 1107993268392067094) (lf 42333143965709)) (node (lf 61026049777679) (lf 6420178589958019465240) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 9298276005921082507318) (lf 1695823) (lf 1695823)) (node (lf 139104933028021) (lf 1157560358258262098) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14094123155) (lf 837759151358033948) (lf 9224480007033692536858) (lf 14094123155)) (node (lf 93696104730989123407757334) (lf 7600842270470639566876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319301) (lf 9298239996915272777818) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372081034555501134010) (lf 9002749773083725561864) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 8043618172539877081226) (lf 900818892459933748) (lf 909834884116725828) (lf 8043618172539877081226)) (node (lf 12684992669) (lf 9371864810638310735902) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967331868874) (lf 747686058359308302) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211535) (lf 9002749775282748817420) (lf 3211535) (lf 3211535))) (node (node (lf 2751782919) (lf 6346382602065745772560) (lf 2751782919) (lf 2751782919)) (node (lf 14430101705) (lf 9371765740242601426990) (lf 14430101705) (lf 14430101705)) (node (lf 909351) (lf 747687706754334756) (lf 909351) (lf 909351)) (node (lf 3375425) (lf 747675610717143054) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 13221601413) (lf 3260747) (lf 9002956941965119864846) (lf 13221601413)) (node (lf 11879653543) (lf 6420241635954756255760) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 9372026949020989390894) (lf 14027399365) (lf 14027399365)) (node (lf 68727060930605) (lf 945847192018108454) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 1108019656671526934) (lf 7527046280383705464964)) (node (lf 7583703057) (lf 9297969744653746339864) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 9372026955618059157562) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 6124949611188743929864) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256777031044749778950) (lf 1080953531370700830) (lf 9224281854147646013476) (lf 10256777031044749778950)) (node (lf 12416639157) (lf 7822338307344378200092) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101266) (lf 738678858701897736) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 115457138711704186634747998) (lf 909801898902110216) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 86441664369572614550798358) (lf 918836589504331834) (lf 945866979804856394) (lf 86441664369572614550798358)) (node (lf 17114325175) (lf 7600842279266732589100) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 90170758299670) (lf 8523604055) (lf 8523604055)) (node (lf 3522841) (lf 9224281840953506480140) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133852274697) (lf 3539291) (lf 945840589646282774) (lf 40133852274697)) (node (lf 3288703013) (lf 7600896307069098344464) (lf 3288703013) (lf 3288703013)) (node (lf 981897982156300426) (lf 7822338320538517733428) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438094895) (lf 141300398391364) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96217938927759) (lf 918823943845543952) (lf 747682207921127450) (lf 96217938927759)) (node (lf 1482805) (lf 9372080980121890029592) (lf 1482805) (lf 1482805)) (node (lf 1522266157846528083) (lf 9298122895628379537484) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13872528070710259286072) (lf 9002650693891923230728) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 972878685320454280) (lf 783720904101576748) (lf 7748515307749944885286) (lf 972878685320454280)) (node (lf 8254873627) (lf 9297933719155262193694) (lf 8254873627) (lf 8254873627)) (node (lf 14564368537) (lf 725157614727577612) (lf 14564368537) (lf 14564368537)) (node (lf 2105599) (lf 9224470989938833129480) (lf 2105599) (lf 2105599))) (node (node (lf 1319071) (lf 1135020366734786638) (lf 1098993765584846930) (lf 1319071)) (node (lf 2105533) (lf 8855274919476792344620) (lf 2105533) (lf 2105533)) (node (lf 761945) (lf 141303619682326) (lf 761945) (lf 761945)) (node (lf 3178789) (lf 909805195020648462) (lf 3178789) (lf 3178789)))) (node (node (node (lf 900812294115631236) (lf 3309935) (lf 909818389160312854) (lf 900812294115631236)) (node (lf 103365905588364) (lf 9298275985030361579536) (lf 103365905588364) (lf 103365905588364)) (node (lf 59928551661581) (lf 9297996782744185028662) (lf 59928551661581) (lf 59928551661581)) (node (lf 1126035163149394130) (lf 1157560357721391178) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 82209907429036952849072136) (lf 963859940656201752) (lf 9224281848650087874586) (lf 82209907429036952849072136)) (node (lf 134152768102564) (lf 9371657643955939688476) (lf 134152768102564) (lf 134152768102564)) (node (lf 1744981) (lf 9372062995410194464846) (lf 1744981) (lf 1744981)) (node (lf 13946306041455445753914) (lf 7453178234893030866952) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 120407060603019) (lf 900815593925050414) (lf 9224317884044176670758) (lf 120407060603019)) (node (lf 4094074909) (lf 7822257243650597011486) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 88520082178060) (lf 67626072629275) (lf 67626072629275)) (node (lf 3482023) (lf 76973061881868) (lf 3482023) (lf 3482023))) (node (node (lf 99517145063557) (lf 1144052854756982908) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840344261) (lf 9298113870836938735660) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 88521021685786) (lf 1876131) (lf 1876131)) (node (lf 3391789) (lf 6125057700878335901710) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1207006484530069517) (lf 3424633) (lf 111058056986646) (lf 1207006484530069517)) (node (lf 855780697969049742) (lf 8043492068447412797464) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12322920488879407095822) (lf 8855355991966666555450) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 139104664330421) (lf 17247879276) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5704687645) (lf 954852741669879836) (lf 747687705345048612) (lf 5704687645)) (node (lf 1107989974287311014) (lf 7822230220953321111580) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134154915848402) (lf 9372063014101892137072) (lf 134154915848402) (lf 134154915848402)) (node (lf 9372076526007534436538) (lf 7453232278088559411208) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 6241361947) (lf 963869287243235380) (lf 9224281871739832057924) (lf 6241361947)) (node (lf 4228341815) (lf 8043735266125826129950) (lf 4228341815) (lf 4228341815)) (node (lf 1126020317460381850) (lf 945833992576573454) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3408145) (lf 7453232280287582666764) (lf 3408145) (lf 3408145))) (node (node (lf 10846928735012546469894) (lf 6862891436130552741904) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1753294) (lf 8855274920576303972398) (lf 1753294) (lf 1753294)) (node (lf 16711983305) (lf 1157536165915082788) (lf 16711983305) (lf 16711983305)) (node (lf 3506497) (lf 9224119712466432475150) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1138821) (lf 3227973) (lf 9002893891570336563214) (lf 1138821)) (node (lf 1384489) (lf 8043483056850111528976) (lf 1384489) (lf 1384489)) (node (lf 1477229061658451976) (lf 8855355985369596788782) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16174882985) (lf 141298250924068) (lf 16174882985) (lf 16174882985))) (node (node (lf 86321394720901) (lf 3187075) (lf 115456103563286) (lf 86321394720901)) (node (lf 104465350049934) (lf 8043555118842196099096) (lf 104465350049934) (lf 104465350049934)) (node (lf 13893197967) (lf 9298086856935755857978) (lf 13893197967) (lf 13893197967)) (node (lf 9298262528114529304756) (lf 141303619682414) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 17044108140551) (lf 1144003926019784732) (lf 7453367401470543560740) (lf 17044108140551)) (node (lf 1515577) (lf 9371765730346996776988) (lf 1515577) (lf 1515577)) (node (lf 48934106587159) (lf 17247862817) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792889672658288700) (lf 9076545756577952743432) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 846764701413228684) (lf 837769597188259894) (lf 9224317900536851087428) (lf 846764701413228684)) (node (lf 4228309023) (lf 9371927861033094037534) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 141296774512654) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 9076545758776975998988) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 1107963581578444814) (lf 2617319431)) (node (lf 12416524453) (lf 7822194185559232315408) (lf 12416524453) (lf 12416524453)) (node (lf 50033081294923) (lf 7527091336166825705524) (lf 50033081294923) (lf 50033081294923)) (node (lf 1639371844329504812) (lf 91268123050022) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 17043571204103) (lf 3539327) (lf 7453223280784909303834) (lf 17043571204103)) (node (lf 11879686313) (lf 9371783742546483036184) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 9372026963314640552008) (lf 14027448521) (lf 14027448521)) (node (lf 136905775308983) (lf 630578722004631560) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3825410071) (lf 783718705078321192) (lf 9224317882944665042980) (lf 3825410071)) (node (lf 12416622745) (lf 9371864809538799108124) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 1157532865501102088) (lf 8120901717) (lf 8120901717)) (node (lf 140204578889951) (lf 945830695921139720) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 122608365592731) (lf 1080966176089964602) (lf 1098989367538319434) (lf 122608365592731)) (node (lf 516145) (lf 7527082324569524437036) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 107762944606230) (lf 14967070935) (lf 14967070935)) (node (lf 3326235) (lf 76973196804108) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205152083120300038) (lf 3473761) (lf 1125984577425457174) (lf 9740205152083120300038)) (node (lf 7315234853) (lf 7600977371862391160848) (lf 7315234853) (lf 7315234853)) (node (lf 44535388921925) (lf 8855392017465150701620) (lf 44535388921925) (lf 44535388921925)) (node (lf 111225898279995991998988336) (lf 1157560357318737988) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 783713206245908618) (lf 734172511369134104) (lf 7748515301152875118618) (lf 783713206245908618)) (node (lf 7852236853) (lf 6715326497336932417564) (lf 7852236853) (lf 7852236853)) (node (lf 118211795902611) (lf 9298239989218691383372) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130745) (lf 882780298318888968) (lf 16712130745) (lf 16712130745))) (node (node (lf 50031738740763) (lf 918828892922937388) (lf 9224254833649393369126) (lf 50031738740763)) (node (lf 137451705696443) (lf 9297942726354516951070) (lf 137451705696443) (lf 137451705696443)) (node (lf 51133398278219) (lf 738678858970333196) (lf 51133398278219) (lf 51133398278219)) (node (lf 3187075) (lf 6124958620587021942796) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 1144030864524427348) (lf 134148204118124) (lf 1368227)) (node (lf 2105521) (lf 7600977387255553949740) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 137449758998550) (lf 1827025) (lf 1827025)) (node (lf 3326245) (lf 1107963581577740302) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13624254603) (lf 3457393) (lf 1107976775717404694) (lf 13624254603)) (node (lf 3288719375) (lf 6715317487938654404632) (lf 3288719375) (lf 3288719375)) (node (lf 114912724082829) (lf 9298077847537477845046) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727329169461) (lf 115456103563297) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114910844559503) (lf 1144003925751349272) (lf 1098962979259252762) (lf 114910844559503)) (node (lf 3825655831) (lf 7600833263271384809500) (lf 3825655831) (lf 3825655831)) (node (lf 64327403610181) (lf 9372026969911710318676) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204713140443) (lf 9224065665972369047560) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 120409073868947) (lf 981880387217866798) (lf 1098969576329035814) (lf 120409073868947)) (node (lf 12685107381) (lf 9297996769550045495326) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 1125988426924900364) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 693631315676971020) (lf 3178761) (lf 3178761))) (node (node (lf 8412526037914533249156) (lf 6641512492847125954576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747289221) (lf 9298239971626505338924) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007269) (lf 1157559254988521498) (lf 2007269) (lf 2007269)) (node (lf 3227955) (lf 738668411596603406) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335435) (lf 3424585) (lf 909805197302775822) (lf 1335435)) (node (lf 31338833174537) (lf 6346391609265000529936) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646789) (lf 8855364992568851546158) (lf 1646789) (lf 1646789)) (node (lf 131956697792680) (lf 1125990077601628196) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 112711552868493) (lf 3309947) (lf 7382859798) (lf 112711552868493)) (node (lf 3288719377) (lf 7600842268271616311320) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 9371900854828492554298) (lf 1712209) (lf 1712209)) (node (lf 69827109511255) (lf 141304022384750) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830433718279) (lf 810737553727979550) (lf 9076680879959936892964) (lf 47830433718279)) (node (lf 8120639543) (lf 7896044218846057807900) (lf 8120639543) (lf 8120639543)) (node (lf 14564384979) (lf 137449759055994) (lf 14564384979) (lf 14564384979)) (node (lf 1153060609606975676) (lf 882780301003620360) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 34636696870935) (lf 963870386754863158) (lf 1126007667170312260) (lf 34636696870935)) (node (lf 8523341855) (lf 9298275992726942973982) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 1098966829294845966) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 882782500026875916) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9666265043505212620807) (lf 3227987) (lf 1125977980356378638) (lf 9666265043505212620807)) (node (lf 6789194545579406164104) (lf 6715398548333900709904) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181425459019851) (lf 9297978767246163886132) (lf 181425459019851) (lf 181425459019851)) (node (lf 7584210991) (lf 1125991177113255974) (lf 7584210991) (lf 7584210991))) (node (node (lf 25840603750407) (lf 756694357259911184) (lf 9002749782979330211866) (lf 25840603750407)) (node (lf 16174686377) (lf 9298077831044803428376) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 9298086866831360507980) (lf 16174948557) (lf 16174948557)) (node (lf 1144050661371822294) (lf 6051171642093026263048) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 5972893705) (lf 900812295390167080) (lf 1098968476817408036) (lf 5972893705)) (node (lf 16711622809) (lf 9372080982320913285148) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 141296371859464) (lf 8120901657) (lf 8120901657)) (node (lf 1153061709118423230) (lf 74774173548552) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 8191210140627843104910) (lf 927851485340483656) (lf 1126010965705211978) (lf 8191210140627843104910)) (node (lf 1564857) (lf 9297969755648862617644) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 115459526115350) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 1107962482066833420) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92919001325701) (lf 3359079) (lf 945846087204503574) (lf 92919001325701)) (node (lf 59926403915789) (lf 8043708236831480463376) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 9298140896832749518900) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753663295664) (lf 1157540566511796298) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 927837191354310794) (lf 783715955561054232) (lf 9076680874462378754074) (lf 927837191354310794)) (node (lf 4094074917) (lf 7600770212876601507868) (lf 4094074917) (lf 4094074917)) (node (lf 133605092909203) (lf 9372081008709192351820) (lf 133605092909203) (lf 133605092909203)) (node (lf 9445854497302812229816) (lf 74774172844040) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1270064576834289691) (lf 981879287706239020) (lf 9002920926362240368678) (lf 1270064576834289691)) (node (lf 137451705688218) (lf 7822230222052832739358) (lf 137451705688218) (lf 137451705688218)) (node (lf 52232909905995) (lf 882794047046451212) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260675) (lf 639588120148426764) (lf 3260675) (lf 3260675))) (node (node (lf 1315079681447624741) (lf 1135024764781297750) (lf 1108019656671527022) (lf 1315079681447624741)) (node (lf 46734412161093) (lf 9150503889449974857772) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105561) (lf 747682203089248282) (lf 2105561) (lf 2105561)) (node (lf 3522857) (lf 7231817309306648477710) (lf 3522857) (lf 3522857)))) (node (node (node (lf 909811796654784651) (lf 3178869) (lf 107759387836438) (lf 909811796654784651)) (node (lf 7449468967) (lf 8043483061248158040088) (lf 7449468967) (lf 7449468967)) (node (lf 936861435992506508) (lf 9371909859828724056118) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104664576213) (lf 1098993768604794962) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7674638256168252850312) (lf 783715955829489692) (lf 1107970178648227866) (lf 7674638256168252850312)) (node (lf 7986405415) (lf 9371720694350722990108) (lf 7986405415) (lf 7986405415)) (node (lf 7852433477) (lf 9372026971011221946454) (lf 7852433477) (lf 7852433477)) (node (lf 139105067032763) (lf 7748371176069194350600) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8043618172539944263826) (lf 1144009973803499566) (lf 9224471006431507546150) (lf 8043618172539944263826)) (node (lf 12685058221) (lf 8855355976573503766558) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 725164211931660302) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 7748371178268217606156) (lf 3244301) (lf 3244301))) (node (node (lf 3154452519) (lf 7822104113566684741648) (lf 3154452519) (lf 3154452519)) (node (lf 1026932878649892996) (lf 9372080991117006307372) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443547813) (lf 1157562553523453978) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 7231871352502177021966) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 11074084997) (lf 3162443) (lf 9224281842053018107918) (lf 11074084997)) (node (lf 101716168335525) (lf 8043492064049366286352) (lf 101716168335525) (lf 101716168335525)) (node (lf 1777865) (lf 9298140893534214635566) (lf 1777865) (lf 1777865)) (node (lf 16846250187) (lf 909818394999078950) (lf 16846250187) (lf 16846250187))) (node (node (lf 112711552966797) (lf 3416479) (lf 134148204118038) (lf 112711552966797)) (node (lf 7583703085) (lf 7822230218754297856024) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 9371927876426256826426) (lf 5436465169) (lf 5436465169)) (node (lf 66528440148023) (lf 1157562559697469558) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447049751) (lf 954852741804097566) (lf 909817292064899108) (lf 47832447049751)) (node (lf 3825541145) (lf 9297996768450533867548) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068499) (lf 725157614459142152) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243729007) (lf 9224254817156718952456) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 34636696838159) (lf 1135007172595253302) (lf 9076897070334237114436) (lf 34636696838159)) (node (lf 17114325179) (lf 9372026945722454507560) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 1125988427059118094) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 909804097791148044) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852209159) (lf 3359063) (lf 747682203089190934) (lf 40133852209159)) (node (lf 19998916652) (lf 7896017190651223769104) (lf 19998916652) (lf 19998916652)) (node (lf 129207314784459) (lf 8043618184630142189620) (lf 129207314784459) (lf 129207314784459)) (node (lf 8523735119) (lf 945863684692525124) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961593097067841052678) (lf 819744752043212816) (lf 7453232287984164061210) (lf 9961593097067841052678)) (node (lf 20535754804) (lf 9150666008041444212760) (lf 20535754804) (lf 20535754804)) (node (lf 16174948497) (lf 9298113888429124780108) (lf 16174948497) (lf 16174948497)) (node (lf 1144050111280234678) (lf 7748272096877392019464) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118757994471560) (lf 1080956280485314600) (lf 9224471005331995918372) (lf 118757994471560)) (node (lf 8254906427) (lf 7527046288075924013086) (lf 8254906427) (lf 8254906427)) (node (lf 14564384921) (lf 1107974028146950152) (lf 14564384921) (lf 14564384921)) (node (lf 1056893) (lf 1098953083654619144) (lf 1056893) (lf 1056893))) (node (node (lf 270365) (lf 1144026466477916236) (lf 1098993765584830546) (lf 270365)) (node (lf 1548473) (lf 7527109346167288709164) (lf 1548473) (lf 1548473)) (node (lf 14966972575) (lf 10805428246) (lf 14966972575) (lf 14966972575)) (node (lf 3473695) (lf 738668406630432782) (lf 3473695) (lf 3473695)))) (node (node (node (lf 110512261243017) (lf 3309933) (lf 1107975676205760534) (lf 110512261243017)) (node (lf 846773498580074636) (lf 9371927853336512643088) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388872717) (lf 9372080995515052818484) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846348531) (lf 141300801060938) (lf 16846348531) (lf 16846348531))) (node (node (lf 44531361898509) (lf 900809545872900120) (lf 909811794506760218) (lf 44531361898509)) (node (lf 103366442524836) (lf 8855148809891132719132) (lf 103366442524836) (lf 103366442524836)) (node (lf 1089988771796639890) (lf 9150666037728258162766) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727731871803) (lf 6051225685288554807304) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 102814874558611) (lf 810743601377476654) (lf 945847188595556390) (lf 102814874558611)) (node (lf 4094124061) (lf 9371765731446508404766) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 1157540562351046668) (lf 67626072694859) (lf 67626072694859)) (node (lf 3350935) (lf 9224011624975863758860) (lf 3350935) (lf 3350935))) (node (node (lf 99517413531813) (lf 1144046257687216240) (lf 99517413531813) (lf 99517413531813)) (node (lf 178126521434181) (lf 9371873825534146887724) (lf 178126521434181) (lf 178126521434181)) (node (lf 1153043564894748832) (lf 909815645750247450) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3260715) (lf 693632415322816526) (lf 3260715) (lf 3260715)))) (node (node (node (lf 42334217707533) (lf 3211639) (lf 1126007667169984534) (lf 42334217707533)) (node (lf 91277957943850287122137102) (lf 6641539518842936737816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556239) (lf 9372062982216054931510) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905641074869) (lf 1126015366369067090) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3557007385) (lf 900809546141335580) (lf 7231871364596804927524) (lf 3557007385)) (node (lf 135802102669479) (lf 7822203199355556839452) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 9372026973210245202010) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372081034555501002938) (lf 9076536749378697986056) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1286173) (lf 918833290969448500) (lf 909834884250943556) (lf 1286173)) (node (lf 16980091053) (lf 8855364983772758523934) (lf 16980091053) (lf 16980091053)) (node (lf 999919527894007962) (lf 1157516373229092878) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244303) (lf 9076536751577721241612) (lf 3244303) (lf 3244303))) (node (node (lf 3691372583) (lf 6420169578360718196752) (lf 3691372583) (lf 3691372583)) (node (lf 14362984648) (lf 7600896323561772761134) (lf 14362984648) (lf 14362984648)) (node (lf 974887) (lf 882795697723179044) (lf 974887) (lf 974887)) (node (lf 3408193) (lf 747675610851360782) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 13221798021) (lf 3293515) (lf 9076743918260092289038) (lf 13221798021)) (node (lf 101716168335497) (lf 6641602564839673528336) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270277) (lf 9298276001523035996206) (lf 14564270277) (lf 14564270277)) (node (lf 62129722466349) (lf 91270270517286) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980976582794) (lf 3408255) (lf 1126034055449444374) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 7896026202248525037592) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 9298276008120105762874) (lf 7583965257) (lf 7583965257)) (node (lf 13798732086666477617206) (lf 7231754255613330292744) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 10256777044238889312262) (lf 1116982328389730334) (lf 945846088949710884) (lf 10256777044238889312262)) (node (lf 12416639145) (lf 7896125283639350624284) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 747672307484598280) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634747966) (lf 9002920909869565952008) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572614550798350) (lf 927843788759089210) (lf 9002956974950468698186) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 8855220876281263800364) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 91270269943830) (lf 6376054815) (lf 6376054815)) (node (lf 3162395) (lf 945832894810177548) (lf 3162395) (lf 3162395)))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 84669643309078) (lf 40134926016521)) (node (lf 3288702989) (lf 7896044212248988041232) (lf 3288702989) (lf 3288702989)) (node (lf 1053955576194228362) (lf 8855355988668131672116) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 13503584177088541343790) (lf 107762944950340) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 113810124972175) (lf 927831143100301328) (lf 9002758790178584969242) (lf 113810124972175)) (node (lf 3825639461) (lf 6198817663272125448220) (lf 3825639461) (lf 3825639461)) (node (lf 185823237144659) (lf 8855419052257054507084) (lf 185823237144659) (lf 185823237144659)) (node (lf 13872528070710125068344) (lf 9076437670186895654920) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1269787) (lf 810742501865848876) (lf 882796793678037030) (lf 1269787)) (node (lf 8254873627) (lf 9371720695450234617886) (lf 8254873627) (lf 8254873627)) (node (lf 16711885001) (lf 1157503178955145228) (lf 16711885001) (lf 16711885001)) (node (lf 2105597) (lf 9224479997138087886856) (lf 2105597) (lf 2105597))) (node (node (lf 1319069) (lf 1144027565989544014) (lf 1108000964973805650) (lf 1319069)) (node (lf 1515697) (lf 9150422824656682041388) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 135247849332758) (lf 1056857) (lf 1056857)) (node (lf 3195173) (lf 945833992576483342) (lf 3195173) (lf 3195173)))) (node (node (node (lf 900812294652502148) (lf 3342703) (lf 945847186716147734) (lf 900812294652502148)) (node (lf 103365704188044) (lf 9372062961325334003728) (lf 103365704188044) (lf 103365704188044)) (node (lf 100344237589254090412032012) (lf 9371846809433940754486) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2007157) (lf 1126010968322555978) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849055752) (lf 981874339165716504) (lf 945840591391571994) (lf 82209907429036952849055752)) (node (lf 134153036538020) (lf 6862945485923151052828) (lf 134153036538020) (lf 134153036538020)) (node (lf 64327403610195) (lf 9372081009808703979598) (lf 64327403610195) (lf 64327403610195)) (node (lf 1702428837122097210) (lf 7748326140072920563720) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 120409073885339) (lf 918829992434565166) (lf 91266847965222) (lf 120409073885339)) (node (lf 8389107765) (lf 7896044219945569435678) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961242) (lf 141296640311308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 76973196099596) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 5756068777307456864272) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 9371900847131911159852) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 141297579819034) (lf 1990891) (lf 1990891)) (node (lf 3506477) (lf 7231862345302922264590) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1207006484530167821) (lf 3449251) (lf 1098989367538040854) (lf 1207006484530167821)) (node (lf 104465417232550) (lf 9297870665461944008728) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027448523) (lf 9298077849736501100602) (lf 14027448523) (lf 14027448523)) (node (lf 9298276040563618513108) (lf 141303619682412) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 151736094523416) (lf 963859940924637212) (lf 747687705479266340) (lf 151736094523416)) (node (lf 135252682408119) (lf 8855247889082935050268) (lf 135252682408119) (lf 135252682408119)) (node (lf 134154714497220) (lf 9372081028500401651824) (lf 134154714497220) (lf 134154714497220)) (node (lf 2072701) (lf 7748380183268449107976) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 1080962877555081268) (lf 945863681135755332) (lf 85837127663781805736280076)) (node (lf 4228341807) (lf 8855401012569777553438) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 945844441963970574) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 7748380185467472363532) (lf 3440913) (lf 3440913))) (node (node (lf 100617059377319) (lf 7526974222785304559632) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 9297996778346138517550) (lf 1646665) (lf 1646665)) (node (lf 16711983273) (lf 945846092506480676) (lf 16711983273) (lf 16711983273)) (node (lf 3522881) (lf 7453367389375915655182) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 1204357) (lf 3260741) (lf 9076680867865308987406) (lf 1204357)) (node (lf 26940786663461) (lf 8855139796094808195088) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039078920) (lf 9298077843139431333934) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16711753897) (lf 1098968479837356068) (lf 16711753897) (lf 16711753897))) (node (node (lf 112709673787525) (lf 3219847) (lf 1098993765584617494) (lf 112709673787525)) (node (lf 1450033) (lf 8855211858086892765208) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 9371873833230728282170) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298276040562678857908) (lf 135250735710318) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 30238650343447) (lf 756694358199435294) (lf 7748515306650433257508) (lf 30238650343447)) (node (lf 3825655861) (lf 7379535384781250838556) (lf 3825655861) (lf 3825655861)) (node (lf 52232641470487) (lf 17247879201) (lf 52232641470487) (lf 52232641470487)) (node (lf 114852675792889672121417788) (lf 9224119709167897591816) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103364831715468) (lf 918834390481076278) (lf 107759522381892) (lf 103364831715468)) (node (lf 8523341879) (lf 9150666011339979096094) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 78072707817486) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 9224119711366920847372) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543626759) (lf 3359055) (lf 1125977980356362254) (lf 1543626759)) (node (lf 11342749833) (lf 8043555114444149587984) (lf 11342749833) (lf 11342749833)) (node (lf 1486237360290627659) (lf 7822239241346715402292) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1639378441399271468) (lf 141298385141798) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 25840603766799) (lf 734170311808974864) (lf 7748371185964799000602) (lf 25840603766799)) (node (lf 11879686289) (lf 7822338305145354944536) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 9372081006510169096264) (lf 16174948559) (lf 16174948559)) (node (lf 140204310421719) (lf 9002641686692668473352) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5972893719) (lf 810740302842593320) (lf 90167336337444) (lf 5972893719)) (node (lf 16711622837) (lf 9298140883638609985564) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 909815644542287880) (lf 5973385241) (lf 5973385241)) (node (lf 140204578889919) (lf 9002956938666584981512) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 855771900802187406) (lf 1116994973108994106) (lf 1107996566927278154) (lf 855771900802187406)) (node (lf 499769) (lf 7822230229749414133804) (lf 499769) (lf 499769)) (node (lf 14967070927) (lf 107760797122582) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 1098955282677858316) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205152083657170950) (lf 3490145) (lf 747687700647411734) (lf 9740205152083657170950)) (node (lf 4094009357) (lf 7896125277042280857616) (lf 4094009357) (lf 4094009357)) (node (lf 59928820162635) (lf 9150539922645040398388) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577380161132323012656) (lf 1126007669787672644) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 927828394321764490) (lf 734173610880778264) (lf 882790196608270362) (lf 927828394321764490)) (node (lf 434213) (lf 6862900449926877265948) (lf 434213) (lf 434213)) (node (lf 120410819158163) (lf 9372026965513663807564) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114393) (lf 909801896485765128) (lf 16712114393) (lf 16712114393))) (node (node (lf 1270046982769180699) (lf 927836092177694764) (lf 7748542329347709157414) (lf 1270046982769180699)) (node (lf 1126004373065261210) (lf 9371729702649489375262) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626206978131) (lf 1157515273583230988) (lf 67626206978131) (lf 67626206978131)) (node (lf 3195139) (lf 7231763265011608305676) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 981902377450422358) (lf 135247849963628) (lf 1351717)) (node (lf 2105505) (lf 7896125292435443646508) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 141304022384662) (lf 2105567) (lf 2105567)) (node (lf 3211559) (lf 1125977980355657742) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10403045515) (lf 3482023) (lf 1125991174495322134) (lf 10403045515)) (node (lf 7449485359) (lf 6862891440528599253016) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 9371864823832450269238) (lf 112713566560397) (lf 112713566560397)) (node (lf 1675407239156768852) (lf 115459526344786) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 114908697043081) (lf 734173611149213724) (lf 1107970178648211482) (lf 114908697043081)) (node (lf 4228309031) (lf 8043555121041219354652) (lf 4228309031) (lf 4228309031)) (node (lf 5973385285) (lf 9372081013107238862932) (lf 5973385285) (lf 5973385285)) (node (lf 140204713140411) (lf 6125057697579801018376) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 120409073868939) (lf 1080959579020197934) (lf 1107976775717994534) (lf 120409073868939)) (node (lf 12685107373) (lf 9371783745845017919518) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 1157562552583929868) (lf 138003676356811) (lf 138003676356811)) (node (lf 3211529) (lf 693631315811188748) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113556504708) (lf 6862873421732043227152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 9372026947921477763116) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876165) (lf 1107974029354909722) (lf 1876165) (lf 1876165)) (node (lf 3277107) (lf 9002749776382260445198) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335443) (lf 3457353) (lf 909805197436993550) (lf 1335443)) (node (lf 10920724719606218145828) (lf 6862900443329807499280) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490495625) (lf 9150512897748741242926) (lf 13490495625) (lf 13490495625)) (node (lf 136354744303784) (lf 1157562554194542628) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 95118293049477) (lf 3342715) (lf 134148204101654) (lf 95118293049477)) (node (lf 7583703087) (lf 6715425574329711493144) (lf 7583703087) (lf 7583703087)) (node (lf 5436465229) (lf 8855419042361449857082) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511223) (lf 1157560360539963508) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447000599) (lf 819744752982736926) (lf 9224254832549881741348) (lf 47832447000599)) (node (lf 3825639465) (lf 8043618171436002656284) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415315) (lf 725156514947497992) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754468946108) (lf 882780301137838088) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 34636696870927) (lf 981884785264377910) (lf 1098986069003452484) (lf 34636696870927)) (node (lf 12819325111) (lf 9372080983420424912926) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 1157559254183215118) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 882782500161093644) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3277139) (lf 9076897040647423164430) (lf 1122313)) (node (lf 3959808045) (lf 7527055287578597376016) (lf 3959808045) (lf 3959808045)) (node (lf 120410416455883) (lf 9371765743541136310324) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574799) (lf 1157562554328760358) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43432789794823) (lf 774708755769425936) (lf 9076536759274302636058) (lf 43432789794823)) (node (lf 16174686353) (lf 9371864807339775852568) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 7896161338824648720460) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371822262) (lf 6124958618387998687240) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 5973155865) (lf 927833893154439208) (lf 1107975676206366756) (lf 5973155865)) (node (lf 1531963) (lf 6862945487022662680606) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 88519813742600) (lf 14564384981) (lf 14564384981)) (node (lf 1153061708849987774) (lf 1098953083654602760) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 999903581619609742) (lf 954873083104755784) (lf 9076897073632771997770) (lf 999903581619609742)) (node (lf 1564849) (lf 7527091331768779194412) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 141301337702422) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 1125976880844750860) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110511187370117) (lf 3178861) (lf 90167201529878) (lf 110511187370117)) (node (lf 90673421238059478307602444) (lf 8855364976076177129488) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59929625469003) (lf 9371927873127721943092) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577896691) (lf 111061479817290) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 810737553325326360) (lf 9224254827052323602458) (lf 1187857)) (node (lf 7852171301) (lf 7822131141761518780444) (lf 7852171301) (lf 7852171301)) (node (lf 133605361344659) (lf 8855392031758801862734) (lf 133605361344659) (lf 133605361344659)) (node (lf 2056315) (lf 1098953083653898248) (lf 2056315) (lf 2056315))) (node (node (lf 87421711769747) (lf 1080958479508570156) (lf 9076707902657212792870) (lf 87421711769747)) (node (lf 1548349) (lf 7896017198347805163550) (lf 1548349) (lf 1548349)) (node (lf 52232909905947) (lf 1157532865769537548) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293443) (lf 639588120282644492) (lf 3293443) (lf 3293443))) (node (node (lf 160531650773029) (lf 1144031964036055126) (lf 1126034055449444462) (lf 160531650773029)) (node (lf 1459212463857270853) (lf 9298077842039919706156) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777825) (lf 747686059164614682) (lf 1777825) (lf 1777825)) (node (lf 3162411) (lf 7453178238191565750286) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155085) (lf 3277173) (lf 107759522054166) (lf 1155085)) (node (lf 4228243471) (lf 9297861658262689251352) (lf 4228243471) (lf 4228243471)) (node (lf 114362968260748) (lf 9150666024534118629430) (lf 114362968260748) (lf 114362968260748)) (node (lf 139104933028069) (lf 1157559258746617938) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7674638256168252833928) (lf 810737553593761820) (lf 1125984577426145306) (lf 7674638256168252833928)) (node (lf 7986405399) (lf 6862972507520915324956) (lf 7986405399) (lf 7986405399)) (node (lf 119311307530437) (lf 9298276023513268551766) (lf 119311307530437) (lf 119311307530437)) (node (lf 138004481663163) (lf 738665112927502344) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 8043618172539944263818) (lf 819754099167117364) (lf 9224480013630762303526) (lf 8043618172539944263818)) (node (lf 12685058205) (lf 9150503881753393463326) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 693632416597884942) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293453) (lf 738667311950757900) (lf 3293453) (lf 3293453))) (node (node (lf 30239321546759) (lf 8043465042451602014224) (lf 30239321546759) (lf 30239321546759)) (node (lf 1026937276696404100) (lf 7822230230848925761582) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15369543845) (lf 747687700647411745) (lf 15369543845) (lf 15369543845)) (node (lf 3522871) (lf 7453232281387094294542) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 13221568645) (lf 3195211) (lf 945833994321805326) (lf 13221568645)) (node (lf 92919941079177) (lf 9297870661063897497616) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270217) (lf 9150666020136072118318) (lf 14564270217) (lf 14564270217)) (node (lf 16779141322) (lf 909818392851595302) (lf 16779141322) (lf 16779141322))) (node (node (lf 6346382602072256233604) (lf 3506557) (lf 135247849963542) (lf 6346382602072256233604)) (node (lf 3288670225) (lf 7896017195049270280216) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 9150666026733141884986) (lf 5436448841) (lf 5436448841)) (node (lf 8523800663) (lf 5239505895649074839560) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832446984199) (lf 963859941058854942) (lf 9002920925262728740900) (lf 47832446984199)) (node (lf 8120639529) (lf 9371783744745506291740) (lf 8120639529) (lf 8120639529)) (node (lf 16577650899) (lf 88519813021704) (lf 16577650899) (lf 16577650899)) (node (lf 69827243663455) (lf 7748542312855034740744) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 86440483642843358226989070) (lf 1144014371850010678) (lf 9224480030123436720196) (lf 86440483642843358226989070)) (node (lf 12819292335) (lf 9372080988917983051816) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 1157562552718147598) (lf 8523604059) (lf 8523604059)) (node (lf 3473689) (lf 909804097925365772) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134925950983) (lf 3359067) (lf 882790193923571734) (lf 40134925950983)) (node (lf 19998916654) (lf 9371765723749927010320) (lf 19998916654) (lf 19998916654)) (node (lf 129207314800843) (lf 9297996781644673400884) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523735087) (lf 1157540566109143108) (lf 8523735087) (lf 8523735087))) (node (node (lf 9961593105863934074886) (lf 837759150552727568) (lf 7748380193164053757978) (lf 9961593105863934074886)) (node (lf 20535787572) (lf 9372026936926361485336) (lf 20535787572) (lf 20535787572)) (node (lf 1728595) (lf 8855401037858544992332) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 639585921125171208) (lf 2039929) (lf 2039929))) (node (node (lf 118759605141657) (lf 1116985077504344104) (lf 9224480012531250675748) (lf 118759605141657)) (node (lf 483355) (lf 8043555122140730982430) (lf 483355) (lf 483355)) (node (lf 14564368585) (lf 1125988426656464904) (lf 14564368585) (lf 14564368585)) (node (lf 1056889) (lf 1107960283043577864) (lf 1056889) (lf 1056889))) (node (node (lf 270361) (lf 981897979403911246) (lf 1108000964973789266) (lf 270361)) (node (lf 1548465) (lf 7600896322462261133356) (lf 1548465) (lf 1548465)) (node (lf 17114587295) (lf 17247879190) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 747675606019391502) (lf 3490079) (lf 3490079)))) (node (node (node (lf 756688309946753156) (lf 3342701) (lf 1125990074983677974) (lf 756688309946753156)) (node (lf 103365905588388) (lf 9150666003643397701648) (lf 103365905588388) (lf 103365905588388)) (node (lf 59929625468997) (lf 8043618185729653817398) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880275) (lf 1157559258209747018) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175837705) (lf 927831143637172248) (lf 9002920919765170602010) (lf 26939175837705)) (node (lf 1098981675520925860) (lf 9150296715071022415900) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1089990970819895442) (lf 9298239990318203011150) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 69827243499579) (lf 6125012661583527231496) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120407060603027) (lf 819750800632234030) (lf 9002956955159259398182) (lf 120407060603027)) (node (lf 8389107771) (lf 7379535385880762466334) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 88520082161676) (lf 50033349713947) (lf 50033349713947)) (node (lf 3416479) (lf 738667307118805004) (lf 3416479) (lf 3416479))) (node (node (lf 95119098552453) (lf 1135043456478969976) (lf 95119098552453) (lf 95119098552453)) (node (lf 178126521466949) (lf 8855392013067104190508) (lf 178126521466949) (lf 178126521466949)) (node (lf 1925349) (lf 945844442769276954) (lf 1925349) (lf 1925349)) (node (lf 3309867) (lf 9002704740385986658318) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42334217805837) (lf 3252619) (lf 945866977925742614) (lf 42334217805837)) (node (lf 97318524477583) (lf 6862900447727854010392) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322848423588720623630) (lf 9372080996614564446262) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104664461525) (lf 1157562557281550418) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704491033) (lf 918823944650850332) (lf 7453232293481722200100) (lf 5704491033)) (node (lf 135802505322663) (lf 6862999529118679597084) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098997070630109380) (lf 9372081016405773746266) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9372081034554964132026) (lf 9224110701968642834440) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1946378253) (lf 927840490224205876) (lf 9002920942854914785348) (lf 1946378253)) (node (lf 16980091037) (lf 9298086841542593069086) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967331868826) (lf 882794047180668942) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293455) (lf 9224110704167666089996) (lf 3293455) (lf 3293455))) (node (node (lf 3154436103) (lf 6641530507245635469328) (lf 3154436103) (lf 3154436103)) (node (lf 1687752) (lf 7896044228741662457902) (lf 1687752) (lf 1687752)) (node (lf 196820501119014) (lf 1157532867380150308) (lf 196820501119014) (lf 196820501119014)) (node (lf 3440961) (lf 9002758783581515202574) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 882795696314450053) (lf 3342667) (lf 9224317870850037137422) (lf 882795696314450053)) (node (lf 12416524455) (lf 6862963493724590800912) (lf 12416524455) (lf 12416524455)) (node (lf 13490495625) (lf 9372062977818008420398) (lf 13490495625) (lf 13490495625)) (node (lf 68726792233005) (lf 141298385125414) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046286980775231620) (lf 3441023) (lf 1126035154961088534) (lf 7527046286980775231620)) (node (lf 11879702697) (lf 9297978751853001097240) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 9372062984415078187066) (lf 5436416017) (lf 5436416017)) (node (lf 136905775538391) (lf 7453115184498247565320) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10256777044239291965446) (lf 1134996726899245086) (lf 945846089083928612) (lf 10256777044239291965446)) (node (lf 12416639129) (lf 8043699236229295472668) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 747686057956655112) (lf 5973401673) (lf 5973401673)) (node (lf 115457138711704186634616894) (lf 9076707886164538376200) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550765582) (lf 954865386523361338) (lf 9076743951245441122378) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 9297942734051098345516) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 91268122460182) (lf 8523604047) (lf 8523604047)) (node (lf 3244315) (lf 945832894944395276) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 84669777526806) (lf 40134926082057)) (node (lf 7315267629) (lf 8043618164838932889616) (lf 7315267629) (lf 7315267629)) (node (lf 1053962173263995018) (lf 9298077846437966217268) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1974385) (lf 141300398407748) (lf 1974385) (lf 1974385))) (node (node (lf 113811198713999) (lf 963859940119330832) (lf 9076545766473557393434) (lf 113811198713999)) (node (lf 7852204085) (lf 6346391615862070296604) (lf 7852204085) (lf 7852204085)) (node (lf 185823505580115) (lf 9298140910026889052236) (lf 185823505580115) (lf 185823505580115)) (node (lf 16712130805) (lf 9224011622776840503304) (lf 16712130805) (lf 16712130805))) (node (node (lf 32437673631771) (lf 819749701120606252) (lf 882796793812254758) (lf 32437673631771)) (node (lf 138001394393243) (lf 6862972508620426952734) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564270233) (lf 88520081457164) (lf 14564270233) (lf 14564270233)) (node (lf 2105593) (lf 639588114377064460) (lf 2105593) (lf 2105593))) (node (node (lf 1319065) (lf 963886879429279828) (lf 1126015363751723090) (lf 1319065)) (node (lf 1515681) (lf 9297996777246626889772) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 135250735710230) (lf 729121) (lf 729121)) (node (lf 3227941) (lf 78072573509646) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900812294652559497) (lf 3375473) (lf 91266713174038) (lf 900812294652559497)) (node (lf 846773498580074636) (lf 9372080975723843518480) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114947084) (lf 7822338321638029361206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727597867093) (lf 1157562556744679498) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724190736521) (lf 1080953530968047640) (lf 945840591525789722) (lf 79724190736521)) (node (lf 1098981675520925860) (lf 6420241642551826022428) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135158341) (lf 9298140914424935563348) (lf 64327135158341) (lf 64327135158341)) (node (lf 1702429936633724986) (lf 693629116653715464) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 102815008776339) (lf 927837191689322542) (lf 1098969576329019430) (lf 102815008776339)) (node (lf 4094009373) (lf 8043618172535514284062) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357895706) (lf 1098966829160628236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 1107962482066112524) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 5829855753602429288464) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 8855419034664868462636) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 88521021702170) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 7453223274187839537166) (lf 3359023) (lf 3359023)))) (node (node (node (lf 95117487743115) (lf 3473785) (lf 1107996566926999574) (lf 95117487743115)) (node (lf 96768768655502) (lf 6420241640352802766872) (lf 96768768655502) (lf 96768768655502)) (node (lf 114912858300559) (lf 9371864826031473524794) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040563618513076) (lf 141303753916524) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 151738242007064) (lf 1080953531236483100) (lf 9002758795676143108132) (lf 151738242007064)) (node (lf 135252279746726) (lf 6863008536317934354460) (lf 135252279746726) (lf 135252279746726)) (node (lf 134154915848388) (lf 9372081032898448162936) (lf 134154915848388) (lf 134154915848388)) (node (lf 68727732084845) (lf 747672312182259720) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386186381) (lf 1116991674574110772) (lf 945863681269973060) (lf 103914386186381)) (node (lf 4228341791) (lf 9298122870339612098590) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 945833995731091470) (lf 6241869901) (lf 6241869901)) (node (lf 3457297) (lf 747674511205515276) (lf 3457297) (lf 3457297))) (node (node (lf 95668787273890) (lf 7600761199080276983824) (lf 95668787273890) (lf 95668787273890)) (node (lf 44535120437257) (lf 9371783754641110941742) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369576617) (lf 1157540563961659428) (lf 15369576617) (lf 15369576617)) (node (lf 3547567) (lf 7748515294555805351950) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1335429) (lf 3293509) (lf 9224254820455253835790) (lf 1335429)) (node (lf 22542605918217) (lf 9297861653864642740240) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399365) (lf 9371864819434403758126) (lf 14027399365) (lf 14027399365)) (node (lf 136355549839560) (lf 1157559255659610148) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 95118293082253) (lf 3244411) (lf 1108000964973576214) (lf 95118293082253)) (node (lf 3288719405) (lf 6862972505321892069400) (lf 3288719405) (lf 3288719405)) (node (lf 14966972559) (lf 8043735281518988918842) (lf 14966972559) (lf 14966972559)) (node (lf 2023543) (lf 141303753916526) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 774708756708950046) (lf 882795694300626980) (lf 47830836387863)) (node (lf 3825655849) (lf 7527109337371195686940) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003799) (lf 141303753916449) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792886373586534460) (lf 7453367386077380771848) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1302559) (lf 927841589735833654) (lf 1098986069003436100) (lf 1302559)) (node (lf 4228243487) (lf 9298239963929923944478) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 88520216395790) (lf 6241820701) (lf 6241820701)) (node (lf 3293461) (lf 7453367388276404027404) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 1098956382189502478) (lf 2617368583)) (node (lf 11879653513) (lf 9297933711458680799248) (lf 11879653513) (lf 11879653513)) (node (lf 181424653697099) (lf 7896026217641687826484) (lf 181424653697099) (lf 181424653697099)) (node (lf 8523751535) (lf 1157559255793827878) (lf 8523751535) (lf 8523751535))) (node (node (lf 43432789811215) (lf 734172510832263184) (lf 738675008532152346) (lf 43432789811215)) (node (lf 16174686381) (lf 8855355973274968883224) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 8855365009061525962828) (lf 14027448465) (lf 14027448465)) (node (lf 135805995245751) (lf 639585915353808904) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 48929945346057) (lf 819747502097350696) (lf 1098968476817391652) (lf 48929945346057)) (node (lf 12416524441) (lf 9371927859933582409756) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 945844441561317384) (lf 8120901705) (lf 8120901705)) (node (lf 1153061709118619870) (lf 9076743914961557405704) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 999887088878043278) (lf 1135009371618508858) (lf 1098989367538335818) (lf 999887088878043278)) (node (lf 96718788214909369626001440) (lf 8855247897879028072492) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 141300398063638) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 1107962482066817036) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454789) (lf 3514795) (lf 882795691481792534) (lf 92918464454789)) (node (lf 7315365933) (lf 8043699229632225706000) (lf 7315365933) (lf 7315365933)) (node (lf 51132458688581) (lf 9298113875234985246772) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132188794928) (lf 1157562556342026308) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 927837190414786698) (lf 756694357796782104) (lf 882790196742488090) (lf 927837190414786698)) (node (lf 7852171301) (lf 7379409283991684235292) (lf 7852171301) (lf 7852171301)) (node (lf 133605361377491) (lf 9298276018015710412876) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114361) (lf 945830694041600008) (lf 16712114361) (lf 16712114361))) (node (node (lf 1270064574955225115) (lf 954857689941966892) (lf 909818391442309158) (lf 1270064574955225115)) (node (lf 1126004373065261210) (lf 6715425577628246376478) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626206978123) (lf 747686058225090572) (lf 67626206978123) (lf 67626206978123)) (node (lf 3227907) (lf 7453124193896525578252) (lf 3227907) (lf 3227907))) (node (node (lf 29140078370853) (lf 1080981569252753494) (lf 1108019656671527020) (lf 29140078370853)) (node (lf 9445588753034933305504) (lf 8043699245025388494892) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 738678859909857306) (lf 1826977) (lf 1826977)) (node (lf 3309863) (lf 6051225688587089690638) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13624270987) (lf 3506545) (lf 909834881834975254) (lf 13624270987)) (node (lf 4228243495) (lf 7526974227183351070744) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 9371900852629469298742) (lf 114912724033677) (lf 114912724033677)) (node (lf 1675405039931916340) (lf 115457378861138) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7674566190327676371080) (lf 756694358065217564) (lf 1125984577426128922) (lf 7674566190327676371080)) (node (lf 4228309015) (lf 8855211860285916020764) (lf 4228309015) (lf 4228309015)) (node (lf 7852466261) (lf 9150666042126304673878) (lf 7852466261) (lf 7852466261)) (node (lf 139105067163867) (lf 7231862342004387381256) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 6862900449933387776138) (lf 1116988376039227438) (lf 1125991174495911974) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 7600977379558972555294) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 88520215674894) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 7231862344203410636812) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 7526956208386795044880) (lf 1368103) (lf 1368103)) (node (lf 1026937276964864197) (lf 9298276000423524368428) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1876133) (lf 1157560354500165658) (lf 1876133) (lf 1876133)) (node (lf 3309875) (lf 9076536752677232869390) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 89070240874628) (lf 3490121) (lf 9002920913168100835342) (lf 89070240874628)) (node (lf 10920724719606218145800) (lf 7526983229984559317008) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1712329) (lf 9298086850338686091310) (lf 1712329) (lf 1712329)) (node (lf 136355549610152) (lf 882796797234806822) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 112710479093893) (lf 3375485) (lf 135247849947158) (lf 112710479093893)) (node (lf 3288703017) (lf 6862999526919656341528) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 9150566947541339553850) (lf 5436465225) (lf 5436465225)) (node (lf 8121147479) (lf 1126034058066739316) (lf 8121147479) (lf 8121147479))) (node (node (lf 30238650327047) (lf 837759151492251678) (lf 7748542328248197529636) (lf 30238650327047)) (node (lf 3825639449) (lf 8855274910680699322396) (lf 3825639449) (lf 3825639449)) (node (lf 16577667287) (lf 630578723279699976) (lf 16577667287) (lf 16577667287)) (node (lf 140754468896956) (lf 9002893888271801679880) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 52228882915343) (lf 1080963977066709046) (lf 1107993268392411204) (lf 52228882915343)) (node (lf 12819325103) (lf 9371765736944066543656) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 1107974028549603342) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 9002893890470824935436) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271623) (lf 3293523) (lf 9224480000436622770190) (lf 13745036271623)) (node (lf 163831125229612) (lf 8855220860888101011472) (lf 163831125229612) (lf 163831125229612)) (node (lf 129206509478091) (lf 7822257255745224917044) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574767) (lf 909834887673495620) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43433863536647) (lf 783715955024183312) (lf 9224110711864247484442) (lf 43433863536647)) (node (lf 3959873589) (lf 8043735262827291246616) (lf 3959873589) (lf 3959873589)) (node (lf 16174948553) (lf 8855392030659290234956) (lf 16174948553) (lf 16174948553)) (node (lf 1117028513516011702) (lf 7231763262812585050120) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 84628054252200188107210760) (lf 963862690173468712) (lf 1125990074984284196) (lf 84628054252200188107210760)) (node (lf 499771) (lf 6641602572536254922782) (lf 499771) (lf 499771)) (node (lf 14564384969) (lf 141296371875848) (lf 14564384969) (lf 14564384969)) (node (lf 2105473) (lf 1107960283043561480) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 927853684363739212) (lf 9224480033421971603530) (lf 1318945)) (node (lf 1564833) (lf 9371765739143089799212) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 10805411862) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 9224479999337111142412) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110511187435657) (lf 3195245) (lf 90167335747606) (lf 110511187435657)) (node (lf 97318390243469) (lf 8043735258429244735504) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710733) (lf 9298239976024551850036) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846332147) (lf 141300801044554) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 819744752580083736) (lf 7748542322750639390746) (lf 9346855575561)) (node (lf 134702591025317) (lf 7895918118056491204636) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089990970954121427) (lf 9298140911126400680014) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69827377979483) (lf 1107960283042856968) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102815008792731) (lf 1135001675037114412) (lf 9224281855247157641254) (lf 102815008792731)) (node (lf 4094124085) (lf 8855256897381701435422) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195851) (lf 909815644810723340) (lf 67626341195851) (lf 67626341195851)) (node (lf 3318163) (lf 9002650696090946486284) (lf 3318163) (lf 3318163))) (node (node (lf 160532187643941) (lf 1144034163059310682) (lf 1126035154961088622) (lf 160532187643941)) (node (lf 1459212463857270853) (lf 9371864818334892130348) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105553) (lf 747682209196195866) (lf 2105553) (lf 2105553)) (node (lf 3195179) (lf 7748326143371455447054) (lf 3195179) (lf 3195179)))) (node (node (node (lf 24740957921293) (lf 3309941) (lf 1098986069003108374) (lf 24740957921293)) (node (lf 7449468943) (lf 6346391613663047041048) (lf 7449468943) (lf 7449468943)) (node (lf 114362968211596) (lf 9372026953419035902006) (lf 114362968211596) (lf 114362968211596)) (node (lf 139104933028053) (lf 1108000967859552338) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161240211) (lf 819744752848519196) (lf 9076897047244492931098) (lf 14161240211)) (node (lf 65424633159703) (lf 7527055294175667142684) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771155) (lf 9372081014206750490710) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372081034555501134042) (lf 738665113061720072) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 8043618171440365453450) (lf 837768497676632116) (lf 7748542345840383574084) (lf 8043618171440365453450)) (node (lf 16980091061) (lf 9298077834343338311710) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 738678859104550926) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326221) (lf 738667312084975628) (lf 3326221) (lf 3326221))) (node (node (lf 3691323431) (lf 5829873768000938803216) (lf 3691323431) (lf 3691323431)) (node (lf 1026937276964839556) (lf 7600878309163263246382) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 974959) (lf 747687708901818404) (lf 974959) (lf 974959)) (node (lf 3350935) (lf 7748380186566983991310) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 11074117765) (lf 3244363) (lf 945833994456023054) (lf 11074117765)) (node (lf 11342766245) (lf 9371657637358869921808) (lf 11342766245) (lf 11342766245)) (node (lf 1646729) (lf 9298239972726016966702) (lf 1646729) (lf 1646729)) (node (lf 68727060930637) (lf 1157536166049300518) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7526974222789667537028) (lf 3359103) (lf 137447141654550) (lf 7526974222789667537028)) (node (lf 7583703081) (lf 9150395792063801491480) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 9298239979323086733370) (lf 7583965261) (lf 7583965261)) (node (lf 8523800631) (lf 6051162634893771505672) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632915856673923078) (lf 981874339568369694) (lf 9076707901557701165092) (lf 10256632915856673923078)) (node (lf 8120639513) (lf 7600977378459460927516) (lf 8120639513) (lf 8120639513)) (node (lf 16577716439) (lf 725164211529007112) (lf 16577716439) (lf 16577716439)) (node (lf 69827243663423) (lf 909801898767892488) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 86441664234464075638292494) (lf 900822190994817082) (lf 945866979670638666) (lf 86441664234464075638292494)) (node (lf 12819292319) (lf 7527055302971760164908) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 88521021014038) (lf 6376087583) (lf 6376087583)) (node (lf 3490073) (lf 9076707888363561631756) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 909811792090447894) (lf 22541666230281)) (node (lf 1417261) (lf 7527109330774125920272) (lf 1417261) (lf 1417261)) (node (lf 1053962173398221003) (lf 9371783757939645825076) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7449731119) (lf 107762944933956) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961593105864873598982) (lf 900809545336029200) (lf 747682207786909722) (lf 9961593105864873598982)) (node (lf 20535787574) (lf 9298275989428408090648) (lf 20535787574) (lf 20535787574)) (node (lf 50033618231379) (lf 9150548943038434689100) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950812216) (lf 639585921259388936) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 972878685320454280) (lf 1144006675268616232) (lf 7453367402570055188518) (lf 972878685320454280)) (node (lf 1007675) (lf 8855211861385427648542) (lf 1007675) (lf 1007675)) (node (lf 16711885013) (lf 1157562552315494408) (lf 16711885013) (lf 16711885013)) (node (lf 1056881) (lf 1125974681821495304) (lf 1056881) (lf 1056881))) (node (node (lf 270353) (lf 1080977171206242382) (lf 1126015363751706706) (lf 270353)) (node (lf 1548449) (lf 8043618180232095678508) (lf 1548449) (lf 1548449)) (node (lf 9371950412022486253726) (lf 134151224066070) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522847) (lf 882783596853772302) (lf 3522847) (lf 3522847)))) (node (node (node (lf 900803498022609028) (lf 3285391) (lf 882796790993436694) (lf 900803498022609028)) (node (lf 96768634421388) (lf 9372026932528314974224) (lf 96768634421388) (lf 96768634421388)) (node (lf 51132458639373) (lf 8855274924974350483510) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315731) (lf 1107996569813041226) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072140) (lf 954852741401444376) (lf 9076707896060143026202) (lf 82209907429036952849072140)) (node (lf 134153036562613) (lf 9297870667660967264284) (lf 134153036562613) (lf 134153036562613)) (node (lf 1089990970954113170) (lf 9372026966613175435342) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1702429936701104186) (lf 7231817306008113594376) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 102814874558603) (lf 837765199141748782) (lf 9076743931454231822374) (lf 102814874558603)) (node (lf 4094074925) (lf 7527109338470707314718) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694811) (lf 141296640294924) (lf 67626072694811) (lf 67626072694811)) (node (lf 3449251) (lf 747674506507763724) (lf 3449251) (lf 3449251))) (node (node (lf 125905692598437) (lf 1144050655733727352) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 9150539918246993887276) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 1157540563290570778) (lf 1990885) (lf 1990885)) (node (lf 3326251) (lf 9224065669270903930894) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1206988891270283277) (lf 3408249) (lf 111057922768918) (lf 1206988891270283277)) (node (lf 105015105872015) (lf 7600770210677578252312) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 8043681238323460374586) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664461493) (lf 10805428332) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704687641) (lf 927831143905607708) (lf 7748380198661611896868) (lf 5704687641)) (node (lf 104465954168998) (lf 7527082315773431414812) (lf 104465954168998) (lf 104465954168998)) (node (lf 118761551708356) (lf 9298276037806919712880) (lf 118761551708356) (lf 118761551708356)) (node (lf 9298289549712696230074) (lf 7231871349203642138632) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4093878299) (lf 954862087988478004) (lf 9076707919149887209540) (lf 4093878299)) (node (lf 1564735) (lf 9371873817837565493278) (lf 1564735) (lf 1564735)) (node (lf 1126021967331803290) (lf 909815644944941070) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3375377) (lf 7231871351402665394188) (lf 3375377) (lf 3375377))) (node (node (lf 3691307015) (lf 6715317483540607893520) (lf 3691307015) (lf 3691307015)) (node (lf 1753288) (lf 8043618181331607306286) (lf 1753288) (lf 1753288)) (node (lf 16175112393) (lf 909817295487451172) (lf 16175112393) (lf 16175112393)) (node (lf 3473729) (lf 9076545759876487626766) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1006706695) (lf 3391821) (lf 78072708431886) (lf 1006706695)) (node (lf 11342766217) (lf 7527046280379342618640) (lf 11342766217) (lf 11342766217)) (node (lf 14564270217) (lf 9372080992216517935150) (lf 14564270217) (lf 14564270217)) (node (lf 1639378441600868428) (lf 91266847391777) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 7527046286980976582788) (lf 3473791) (lf 6125057707475405668378) (lf 7527046286980976582788)) (node (lf 11879702673) (lf 9371765728147973521432) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 9372080998813587701818) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672215) (lf 7748263089678137262088) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1253401) (lf 1144003926154002462) (lf 9002956954059747770404) (lf 1253401)) (node (lf 16711622839) (lf 8855355975473992138780) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 747672313591545864) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186097745982) (lf 9224281838754483224584) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 105014032031887) (lf 963872585778118714) (lf 9224317903835385970762) (lf 105014032031887)) (node (lf 17114325151) (lf 9371729710346070769708) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 141298384551958) (lf 6375989279) (lf 6375989279)) (node (lf 3277083) (lf 9002956940865608237068) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740061028098951421958) (lf 3408225) (lf 1098962979258581014) (lf 9740061028098951421958)) (node (lf 4094009381) (lf 9297996761853464100880) (lf 4094009381) (lf 4094009381)) (node (lf 1053962173398212746) (lf 9371864822732938641460) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856946257) (lf 1098986072023400516) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113811198697611) (lf 1080953530431176720) (lf 9224119719063502241818) (lf 113811198697611)) (node (lf 4094074917) (lf 6420178592157042720796) (lf 4094074917) (lf 4094074917)) (node (lf 185823505596499) (lf 9371927886321861476428) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775554777) (lf 738665108095549448) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50029859676187) (lf 837764099630121004) (lf 9002893904764476096550) (lf 50029859676187)) (node (lf 138001528610971) (lf 7600842271570151194654) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711884953) (lf 141296639590412) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 5682236762817187397644) (lf 2105585) (lf 2105585))) (node (node (lf 1319057) (lf 1117009266760155220) (lf 9224471030620763357266) (lf 1319057)) (node (lf 2105529) (lf 9371783753541599313964) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 135248588226582) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260709) (lf 78072707727374) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597722763) (lf 3408241) (lf 91266847391766) (lf 9597722763)) (node (lf 1433647) (lf 5829873772398985314328) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 7896125297933001785398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867061) (lf 115459526328402) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059469) (lf 1116982327987077144) (lf 9224317877447106904090) (lf 114908697059469)) (node (lf 1499191) (lf 6862963500321660567580) (lf 1499191) (lf 1499191)) (node (lf 5704933445) (lf 9371927890719907987540) (lf 5704933445) (lf 5704933445)) (node (lf 140204713140467) (lf 693629116787933192) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 120407194820755) (lf 954858789453594670) (lf 1107976775717978150) (lf 120407194820755)) (node (lf 8389107757) (lf 8855274911780210950174) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 1157559254048997388) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 7231817308207136849932) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113757855906) (lf 6346364587667236257808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111478853765) (lf 9298140892434703007788) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 141297579835418) (lf 1990819) (lf 1990819)) (node (lf 3162419) (lf 7748371179367729233934) (lf 3162419) (lf 3162419)))) (node (node (node (lf 112709673787531) (lf 3506553) (lf 1126010965704917014) (lf 112709673787531)) (node (lf 104465417232526) (lf 6862963498122637312024) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448463) (lf 8043708259921224646714) (lf 14027448463) (lf 14027448463)) (node (lf 9298276040563618382004) (lf 137449758998636) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 151738242203672) (lf 1116982328255512604) (lf 9076545771971115532324) (lf 151738242203672)) (node (lf 1107989974287311014) (lf 7527091322972686172188) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1761367) (lf 88520216551438) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 747672312316477448) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87971467575436) (lf 1135006073083625524) (lf 9002956971651933814852) (lf 87971467575436)) (node (lf 8523341883) (lf 8855419026968287068190) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 1157540562485264398) (lf 8389369947) (lf 8389369947)) (node (lf 3490065) (lf 747674511339733004) (lf 3490065) (lf 3490065))) (node (node (lf 100066833784994) (lf 7822122127965194256400) (lf 100066833784994) (lf 100066833784994)) (node (lf 48933166948361) (lf 7600977388355065577518) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712081609) (lf 141298250907684) (lf 16712081609) (lf 16712081609)) (node (lf 3178821) (lf 882783599538503694) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p42369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c0498a35160606dc14c858d06c24c243bc87550f4e05ec98684f70a3e14ac6358a9f098648fc98853198e721cf463985cb078a0efc18b9319263f04e454f53138e721cf46398c670a461cec63a865d0e7e31bc98d861718ca18645d7872f07860ee435d88790eae1dec98992fb1a6228d42f182990d0a4c2498ed2ef04b94c4e39c873d18e6319c291873b18ea197439786bb10f21d5c3bd873f18de4c6c30b8c650c322ebc2e7931326121074237530980da022c51a81b726114c6e20b8d2aa6330c5418b8b8f00a62a7a98bc6bb262b196c27e5313852e0a645c7805114694c462e583c5077e04e2987c7390e7e31bc39d8c7507ae319430b841d1a554c3609d87390e7a31cc39f8c6f0e7631d439785cf0b960f141dc84fd0302196c58186bb260205d443c86190c2e1d5c5d78c650ef611bc0458a3526170a64984c49f01b54c1e14c849f0c8d4c161ad8706a6072c0c0498184a6030d842c686bb0e0e4bfe43b92fd9126224297dc5cf078a0f0c04580eca5ef4bdc1ea52f98e7a1cfc30452f790121f0c0e852f58f82201e41d8806a5e719442f052f1814209fa977c1d30c114bb632f92eb858a381a974d25b10ed4b9e74685ef1d054b966ab82411bfd4b8e1e283b903094b869708de31abe1ce41dc83c5030605d458152e18e7226541e283bf0772061458192e1001e4b8c70382dd058a30b2971c7390b960f141df92150026319c09c80f5153d4b866af8739132a173c1e283c307724b8c03280e925c207fc51a821500de094c5d752e39c4e1ce41e183b100ca363413c826917e14b866c687390b9e0f141e18d3101d6033c51a52df866e487296ec06502e14b6e1a18170a5b312fc416c001105a215c3a552d7846a4b568ee882aa5a7048400080450e821d8e4418762a5a3156462a52cf81de019400752cd859a0742965c55309794b2639c85b10ba54b1e15181d304554b1694c87f4a5870ec42e281aaa58306ec0c052bf82ae054c00752bd8bce078295dc06101314ace2df92b310814ae62df871d112e20f295bc1bb02aa0602956c1bb25594ad61d387f525671d5c43c86b8a42f0e5490b51d387760eac8e952b18bce078a538c0a9014e29c2957c061001d4ab62d285d282db14d427c416b82da00240b552a78b4a4a9a6a6cd4b1a9a0f1a955c65305f529de53b80a515154aa63f983a6a54f128c20485d2a5274a4c1d352a58382070c11552a38c9a1ab2950c06101294a7e32986aaa53b0cdc15b529b8eba212290bc1fb05ed1e2e90b878aa5331d5c43c48458b7e1e9c449883e8eb71d6c42285be8fb7162430e824d08be1f6c411c84710454a5e1828699252b0e9c39092938fe2225e44c8896a52322143c5528f845608060e18200a51b448c2aa9118a51712f40a5928990561e7643a879ca50f37d46f983c6a50b17941f652838e4a1ab2933d2670f154a06151836b03a6350e6a28d43078d382e7058e0d078d49fe0de92690b960f1a93ec6530bc149ee0e9836b05a949e61b582a3078d49de2f68468826306f409841a58372069293ac38d068149ce21785e0a4e3215c3e9526fa22e17bc889526d8882109a935c4272407480c1194137837a14f409b5269837a04da933c885102949962149263902e20aa930c83b1115497e43a8772a4bb1cfc25582a70c951c863988720a4b7224c3d352598e6e191492bc3a710c621943fb52559126217a929c82b110f21d444352518b7e20d444c883ca49f17ac2f04833913220ca926c85d104b2264412484d91062132925c2310f9a1d0c4268624a4931d0c426861ea48f1454357478d90ae1e32922c73b173a3012921c5c5078a0ec40af81a8980f1cfc39d8739183e306430b8c06a4830f0c1d8827aa47f173c0078015247b0044237523b87860ee400d801904b948e6903842aa46f1d3c11a47478e8e000291ac269046948ce8f9879ca463017c61547538ea61f5a3a7c7d50e9b00043a7874ca45f10ac90fd20304691dc64428770a3ff0054007481790ea205a8f8c73b0e7247fc8f8921f0ddd1f462f18e828e931f440e687490f791f0e3a987c2a45b006423283eea4571ee43e65229a3f220a28f5c00123d607423cdc175029204043cd878391061e0a913c1750291489632f865d24470ad490d84bc905f20ec417522190ae20b28f8d1f1243f194c8ed51fd8816181a8f8d1fd0a8247fc39e873b0e721bc4196921f05be47c290fd1db0e7a1ce435584ff243a17c4734521d897e0adc90dc82f10761f9a90cce8d09ba390a8fec65723f9485e44287e0985700640074c2982ea0402611c73f0e76308c6148617185548562e5801b09f9484e1748dc0a4231f7c3dcc8830f71483e39e873b077e0ee4169867ca41b0b1c15a476991061da2905c8570fc9482621492078002205c8f9c8750e8d2e7639f873b23e62e72902d1fb07a1480e3ea92019076206a8ffc73b0e7217142ed861323c21bcc2b991fda3ee476a8fdc81323f3220c3ff51f78e7a1ce428a86aaa3eb0f5c23451f38e7e1cec30d861d182d2e765ce8617173547c635691daa3df073c8f6c00123d71ee44418740a3d3092c227817500f5479e00885dd23c547961218e02a3c7017c00751e187720ec41a051df8faa08d28eec8750fa1476e2f985f11d0d476630d861d19e11f1644287c4a3af09ac6da51d584d608d28e9c1c304f1) (q (ReplayFast.packedGroup 6 0x32623f5c8990fd54af632d865f05ae3142958c5cb078a0efc0088138908b06cc09f8597108a05ea3cbc87f108e1e5a92ac067001d484e32f93049c3b0c4435d47799c4e0efc1d88db905ee1de23bec5bf01ae210c3acc7590ef9332e3ae8838999322643d64873910a21ca662c5e30cf932fe39e873b0e72193435586ad0cfa13fc16f82b9194312ec90d82b298fb01849614b23877e0ec417b41dd8e7e1cec39c81dd164633ea639c55325bd319e0e492f507a5319673e83bf0762319a61fc1c10bd6078a616ce43089239625b8c73d0e761ce467e869319dd2c8e30d8bea83bb1cfc39c81dc955b1cfc39e860e953f484c71441dd8c2e18745f241d783ae1ce439f8cc50e76332c0ee861916062f3a0eec1d71bfe1ce40ee8a49877e0ee416949b3883a0faa3f9c3d50fb34bd40e7477985d20c52199c75d0f0109361e181d70e721cec665873f198a0ee412e8bcf0c324b920eec2c5187d075e39c89b3153e005c0eb92bd049a075c39e873f03b9093639c81d7153e005c4d992b083af2a7c03681c50e721cf439d8ccb0e7e331439783331942126c1268bcf03ae181a3abc73d0e76172c33e867f0ca213da126c2930c320d7c126864724aa1f62199ca9f00da071439c873b19961cfc6628757005a014452481b70532127c06d87790eaa1f641998c3f03a62f3c30c835f04990cce39c875700a62ab40288a490e7a332439d8ccb0cbe0cca3abc7390e7a332439d8ccb077e0ee43ab865b0cbe0b5c61f4757953e005c39c85cf0b960f141e183bf0eae2924075805f0fe62c8c04e81d3187e03cc63247f3878a2a7c39c873b19961cfc66285cb077e021c5e786191a5604e49888aac8eaf2a7c00b83c5077203343ab81d3013e026403081808eaf1ce42e583c5077e30fc63283338e7a1ce466483110e76332c1ad873f198a0a640db8a9f002e26cc39783c5077e0ee41d8852b01e62c8c0c080610fe61d544488333074e1fd43ab88790d6e1a1c95f8c7d055e0bec18a43338e721cec665872f185a2dc40a7815118fa32fc199857f0e0530b639c89b306fa30b23f9c73d0e723324188873b19960d6c39f8cc5053206dc4d9872f0fe60e9c95f800f18fa05341be8b7098df173c1e283c300a203b254fc7390bce1cf439f83c5077206145918a9f0c11319609c8aac953f1ce46328c3f0e76332c39f8cc50b9e0f141e181d303b208945e780ed153e2922635c5e70e7e1cf410b860898cf319c70e4c658e7a1ce466483110e76332c1ad82b90bce1cfc66285cf078a0f0c1df83b118ca19f43268609044a085c07682f914920c540db8299093e1a4471485f105ca4962632c7390e76332c39e8cc90cbe3192633c2f905d60c52632c5e70e7e1cf430482171c4e17c474141dd83ba182262dc3d125ea0732616d2bf18f9218e3ac886296a70f0c1dc8b5303b62ebe008825c96a70f0c1dc800f1606074c02c807d04b12c0e1e183b904a92a7e0b982370c3201bc04f8d56946b1cfc39e860900a6181a42fc73d0e721ab2406c0ef001d1a1643e8865101919fe34285d70cfd1846008800e862b1cfc39e873b0e721cbc2e58c7518de31cc6358c5b0936149c18a8b530c222ebc14986190c8e21843ab880b10be3194202485f90be01b439c8b8f153e31ac62d85cf078a0f0c016803901da28d242fc7390e7e31bc6358c5b09361cf4639873b18ea18445d786190e5e0a4c323885f0eaa1f645a98e7b0cbe30b41af83bf077209340e282dc8c231ce45a9873d18e631ac39d8c75077e0ee4581865f185a0b7439f873d03ba074c3084c65879213f23e5c75d0f952c0e39c873d18e62e3c54f831716a61cfc6378c6b18b6149c24d873b18ea1cbc2e78e7b0d76185c43e8c650eb22034633840516060f242374c678e722e3c54f8c6b18b600b401c92fb14692e3e2e583c5077e04d25a9c73f0e7a31ac98d4b0380da1ce439f8c6f0e7a31cc6358c5b0a4e126c39783170d7621e43ab8b53036a1dec5818087146a0a6406d4b5380da1ce439f8c6f0e7a31cc6358c5b0a4e1cec63a872f26022d4c30b8a350116319218ac7390e7a31cc635873b18ea319c32e8315250a001400c931f25c10c5639d873918ea1cf46398c670cba1cfc6378c6b18b6173c1df83b926323194237806d263e39ec30c8baf0116024c51a8b0326120c541889303171d4c7e39f873d2637178c30353198c2e0f2c71c53138e7a1cec1df83b90bd21a141f7801b05a54c0e61681d305b931ae635802d0b961ce439f8c6f0e7631d49818c650c2e4c4a98ac5e309f94c0e9818c6b005a1ce42e59313878a0efc09c8a9f262304846d8530f87ae13f2986c063001d4c0e635802d0e721cfc637873b18ea173c2e5861926322ebc97d8a35260611bc036809316064c24633930d262a2d4a986cc6b005a1ce439e8c730b960f141df852b263d2d4e39d873918ea0d842c6873f18de127c14c81b70e7a31cc39783c516a54c2639d873918ea0d842c6873f18de127c14c81b70e7a31cc39783c50cba148c5a9c6bb10ee21e43aa87570f4e1dec420817b01ae16fc09d818f01424b0c5a953038e721cfc637873b18ea18645d78c6b005a172c1e283bf07720f5c6338139153e03d4981523f80d2003a635c7390e7a31cc39f8c6f0e7631d44ca85cf0b964c6c30c8617175e319498c9313261e11a4237806300da) (ReplayFast.packedGroup 6 0x1f6c67187432486331427b8b890bd20414083831519d60bec35385e1086a10cc12c8cd7018a075c0ee80a71b051d0e39f87390fb6338c39c873f0e0e01a44e9800f09b21ce439f83c307620ee41df927f156a173c1e2867f01da295c383875f19e615ac5f28ca3007234446948071097a093441487910e86348c3ff83d497cb172c1ef84f68ebf1cfc39c875f0b8a164c66b83b1078a165c5c4848303591d7e39d87390e7e33ec5f28c990da61d7a5f2cbe525570ee41d883428ebf1c1c09d84210e761ce439f8cfb06c2163439e8cf90e5e0efc1dc855d106a1d7c44792bd0e052f962a084990e761ce439f85cb0b8a0f141df83b10c261bbc329865705f6146418a8ceb021a3062383c4990e7e1cec39c85c5078a0efc1d881a917121c1c679813f171e2ad4082831517ca37ac30992ab0ddd2f9639d87390e7e33ec1dc83b10d9a1b4c97047078e721cfc2e583c5077e306439c873f0762171424c83c503522e2439d85cb020e041467583150e0e03d467184c10aea146430986a70de11c1e39c873f0e0e2f9407a8ce2a4272e3c07a8ab49a872f9460cc13515692f9639c873f0762171424c83c503522e244e9873b19f61cf467c872f0b9614ac18b8107020a33ac18a84c10a3215d434386a70d9a1784448865b0cbe13d462885ed149122461b0858d0e064bfc35b47918e7e1ce400a83e30fb6338a383c3b90762184c1a34499893219fc39f873907860efc1dc83b104ba2f9438387910486350a3c8c7070e721cfc33f83b90786126412e824917c91c1e39c873f09321e443aa88910e7633ec1b0858d0e7a33e439792130e0e314432d9326955b196c16b4499955a126400987390e7e19fc4e985cf07860ee460c846f07ae17b467180f5156a014c12c81e09833075c97481d70cfe0f0c1dc8c191aad4ba633f873f0e7235261e183b900ea09645f24c1984b207725c9c5ed07d92ab624c82251559126639f87390fb6338c24c87390e7e0f141df85cb02722ad40798c510b9e0f0c33f80ed14ae328c5568b9303a601bc5f247db8e7e1ce42e583c5077e03d43ed4b938e721cfc2e783c3078a19fc0768a570b960efc68880390fb704e455a449998d61ce439f85cf07860f1433f80ed14ae1e443aa881f0f4e1cec67d83610b1a06cc2e287db07920f5c0eb8071093205ec6a4845b027647c42108d650aee4c023edc7390e7e173c1e183c50cfe03b452b8d3f00e211bc12647918e761ce439f8cfb06c206cc33f873d19f21cbc2e785cb078a0f0c3c88877183231445c78ab50a560c5c097802d01ea03b46718a57006e00e45c98ca325d207140e98be500de4c5c14883c907ae075c24c87daa5d31cbc1df83b905ba196c35d4c198e721cfc0798b8f15691de639786ba8cff1ce439f8b8f156a1de462893090cfe4ba439c873f18322e245c78ab5036a274c1e283b9030204ec03092bf2646003c64c888f02aa0df43af8cf30f5a165c0cc53238e761ce439f8cfb0e7a33e43bc8c510cbe0d6c97489d30e5e018495f800f19320554679857f0da61c0a33fc73b0e721cfc39e877918a24ba460c8b89171e2ad44e983bf0762041c0828ceb062a0bec35380f316524c8c030800f01de331433f85e90cf94c8e1e283b903011de63bc9321877e0ee463582d2a5471cf439c92a2a6371cf439d84f10ca219ea98cc3a7025e1fd43c9c87b0f254ba639c873f171e2ad41df83b9002e006497485e326230b4c3ab52e98e721cfc2e583bf07724c8a60cc3bf0762306417d8c7d0e721cfc5c78ab513a617141e283bf07720ec40d692e9001e48c400b82d30cfe47de32a91f68cff1cf439d85cb198a13dc33f52e98e721cfc1d885c5078a06a409d86870e7a33e45c78ab5062e14ac0da806d0e7633ec397885f01de2ca4662858d06c2196c0bd92e90d6d306639c873f171e2ad439e8c190d5a193432a8cc58e721cfc2e583bf07720b5c27c932098330c5463e87390e7e2e3c55a89d3078a0efc1dc8c19001e005c1698c51198a4c42981c7f5074d331639f873918fa274c60c800f07720efc00b82d318a22e3c55a80f31652053c1578c9898331ce439e873f19f2172c2e283c5076230643498ceb0a3203bc0d44c7d878a017c63e4c198e721cfc5c78ab50b96171460c80ef1b8214649944c198b8a0f141d881a890bf0f141dc814d03011de699287390e7e2e3c55a89d3077e0ee460c93192636003c662877905ae1cfc39e873b0e72172c2e283bf076217ac98182f70cf60c540868ceb0986217c28c47798e7e1cf439d873918a21de42f593030cf91de639d87390e7e33ec39e8cf90cbe1de2662c7390e7e1cec67d873d19f22924628865f0ef22e3c60c87390e7e2ad4524873d0e763314981c73f0e72172c2e283bf0762193432882ff0a324c0a994c10d19d54c9e1df83b905b94c9639c873f171e2ad439e85cb07860efc1dc80170022006411586090bc64c8e27e82dd2643338c07b8c50a6371cec39c873f19f617141dc83b100be01840318d7323e20d1c2bb8d9519321b4c679531998321ce439f8b8f156a17141e283bf076202840d68b89020a0bdc18a531183024c260798b28a3af17943034c199b3e1cfc39c924123ae3062962d2c5074d4c163c9887b0ef54c0e675810d06294c062ac8cf2a5f7179c30347ed91020bc43ae87eca5eb09bc71252e1868e))) (q (ReplayFast.packedGroup 6 0x1ce45e985cf084211b439f8bc317a22e643178c928ebf0f0c05083b104fe10842e283b9068e15dc3af8b7717e631fc1378c5096ef10842e28577078a0284961847318a22d740588bf68ebf10842e28577078a0284961873b0e72307c137847316ee30446078c090da21d7a64fc6cf177932666ad82491cf1324e6ad844f1cf131d65db86d117bd31be6b2844f1d01314e31c8631049931466ef85591d15307e6ef833b1d1528b65168a430162283a5bbc73f0e722ddc5b9862f167d306665e8cbb0c322f1a526c62d17861864655407f98fa1cfc39d8c0b16e633540528a4d00fe01f4653861d17a12d4e0c480250ee702dc00091f30ee51e665a987988cd719ac33a85e097d70a940744be58b4e1cb25cac17109ae16bc0d64b8f89660ab40754b2b86ea1c3255cc4a90ba5191639b8644936706f40d64879896203a242fc6790e1506160dd8184901f0d8438247b799921e3a3d6c0150bca26ca3d3c31d02711dde29785ab0946174a0eec1990ab6332c3db4181800248cc0a2415580c610e209cc5330269011e5c787a703ba017c050873b0e72276412683c50772011c01680dd001e297443c81b70532127c06c8b2b0eee060495f885f02aa226409d8c9f171a33d43d6837d0b2e066a023c047077e0ee439c873b0b96101427e8ce50e7a33f409c8661101d04e639c873b078a0efc2e581391572011c69881211b711e9e2028011002e1e9a5c7c73b0e724b8c43c8b2a946b194c3784879880a011c39d87390b960efc1dc84fd19ca03e4407c2d718a507760ee84058e7e1cf420591d683bb011c2028d8d03ba21e2202c1dd080a105c20587a7808e1cec39c83c50b960efc1dc82dd027213f46298ab901ee3392202c405049a1cec39c8ca509361cf467e85270806203c423887f03ba011c39f872f077e0ee430385e505ba21e470e8c52880b1cec39c8ca5078a173c1e1802d01d62974067840483bb1cec39c873d0e7e0f142e783c303ba2974075841725f507760ee841703ba004c066822500b107760ee80170e761ce40368405194a0f141df85cb02722ae40238a35165603d4672840b09f9101639c873b078a0efc2e581391572011c39e8cfd049a00e420287a71a61077639c873b078a0efc2e581391572071402383b9030a2cac07a80f319ca314c27e85ed03ba01bc5f581d325f107761e4873b0e721cf467e824d077e0ec46888405006e32945ca83d7250207723c0c46500c6025a202c52b093e0a640db803901b610143c08b538ffa204251ac0470e761ce44ec83c50b960efc1dc813903022ae4030800f01de05b416b8ce501ee314a3d3c0470e761ce42e583c909d61e9a43cc0470e761ce439e8cfd0b960efc1dc82dd09fa314c3308ce48f4f13f4672477f90ce0136423877e80970a6424f80d6808f178c32d873b0e721cf467e873f0e5e0f141dc87a7008e4c7c02581851656013455c83170a561aec43c887b0ef628d46378608946b06cc016824d0e761ce41e183b914ba015414c849f044a2e3a026c7a70bc628d2025c7a70bc61cec39c804b146a2ae2025c06d0f4e00b432d873b0e721cf467e824d0e5e06d418b852b0d7621e443d877b00964c2c52e404b8e7a1e9c98f85e30e7e014430440478f4e00b42f1865b0e761ce439e8cfd13b2093439f872f078a0ee4002801500221d5c0c28b2b03660134652860f0936149c02580471572297418b82990d7621e443d877b01b601bc5a98bea809b1cec39c83b9078a00440c28b2b0366004c016865b0e7a33f4126872f078601340248ab914ba0c5c2958299093e1aec43c887b0ef62e3e06d806f04ba2faa5b8c3db07be4c4a3d3d31f0e761ce439e8cfd0cb60f141df85cb02722ae418b872f0a561aec43c887b10c2178c20592f90f4e0fc466d824d0922178c3ab873b0e721cbc1df83b905a6085c0e98beb052619143189241183d1e9e39c873b078a0efc2e5813915721cf43d3864d0d551e9e39d8739077e0ec417d87a6901b01844064b298ca2483a3d3c7a718e92c9e3268b158bc617820eec1dd03ad2bae00a89b2956b17a498d47a78e761ce45b887a719dd2ab63268cbf09b219ea52bc8950f57211c3d54a298c9a17823ffc40d00b51f6e0ed801b0ead1e9e0868dc08f2317a42f047078e0e2c9c58a814315b11c1e3838b65027e324a3bcc3d708dd1d5619a87548ebf050c6f5475d8eba1eda3aac3371bd51d0e92b86468e0f050409e8b828d4f0ce490e467f867608ca24cc499141201d4514449980e201cc575424d8e7e1ce41e283b90cfe09340c28b28862b103402b41dd83ba355a126c3150cfe173c24c846d049912660d9873b0e721cfc67d858d06c2126467186a70e0e05ec33f8d488e0f1ce439f8b8f156a03cc62883bf07722ab43d3875510ee1ce439f8b8f156a1cf467c852b062e1de2353c3150e7e1ce42e585c5078a0efc1d8813b03522e2409e813f193233cc2bb86ed1a85126639c873f24250c5639c873f0b960f141df831519c603d460c43158e861c1c39f87390ebe33cc2b580690932172c18a84f70e7e1ce44e991fe862b15ac39f873913a6172c1e283bf07620014921813509ee13e45c48ab50bd20414083831519d60bec35385e1081a10cc1f547438e0e1cfc39c875f19e615ac03484990cfe274c2e785cb078a0f0c1df83b9076203b493f8a57156a) (q (ReplayFast.packedGroup 6 0x17cc98f85ef270f44f49c2c44927034e0493d53838ede202224dc37b0f7247e442681d1039a0f44311834f061a0a2424d9258a70313fc9bfc3f907ee11c41fd9205084d4c7e2f9931ea6fb1d4c118537b880e0fd237ac40b07e91bce37a85db0de54de6220844f07d600647b75377840e07329bac26f04614dce26c922109754dc62f7905ea6df0054942535d88da0f9a98fd31f0bde43ea98fd36b048617bc2f2840b07ea11c49ae87c110a64db4311863d263e182a9b6c441089e0fac00c8f7ea6d713fc9b253698f6a0e9a9b3d29911394d9620583f6a6c70064942852d0ba54d8629886caa6bf150425f535da40220bc21384411a620f9a9add22b04614d662f285e0a6af0b1c1595355a3f200029a9c25512a14d4612181d0a69f09a4118534d89fe141c1fc8471084e1124836534b85be4d2610181fea68f007c3a85345872a0f1a9a1c12100424d0608d878d0e954cfe00f874ca67b1d3499dc7e705654ce63a8881d084d4cde9058ceea66b0c6c17d433f867a0cfa999c2c9056522662f68898a66312b4075433f867e0f1a997c37503094cb6196823290ef21dc97e8702a65720fc3ef532988920f42993c0cf00f14c9619787faa647112426f83d4a63f080c0e6531b85be080298bc42b262713fc985c47107f14c262aa83f507ee11c427f92438856498c43651ffa48611c41fa83fb07a2200c40491dd0f8647fa983c55524ca21b2980c3f5105611c440b842aa5ff00843a652fb897620bc3e052f587ea0fec1e852e986e61c3a970c2c5249d328627082c919414b1e16f927f840207fc12f820324fd4b0e92781d105be1ef410091dd257b097c11852b18aaa21b419a882b243a477416f82352537097c100529787f64a0623883f4a4ff1d24118527b89be224a93cc01f019e1d1c3b58078a4e31d34930c7c10faa47fa92bc2c7249f0acc908d21103a1490e12184492426109a919c3351a85485e40188410c49484e409881d0f72483e3a991ff839a47ce11891d78406097c0fe4c2b80c230aa3c8c64f0f2133be19a8b95856a08cc53bc2b9046e0792538c4dd0975187e37d863d0c3d28be2f6801b07dd226600d81e4912712ec91483d491230704327924e910b0acc3c5c78b0235220e227842690f7155419a842b056e21d63f4881c90db155425f486b90c620f2432c0ef1729215e1c2929683bb06c40ee48518c7228ba425c733112121162c0884490930c6c90b484794e229da41dc06919dd1f6e2f587da8fff00543ff480f8e66203a3f7c32124f11aee39a86ba8d731cd435c417b836605ea38ec7310e391c7e398871e8e331cc438c471b8e621c6a35bc7350d6d1c06399870081b706dc06d40d7836e035a323c7370c8d04be0da812e8e071ccc38147058e661c12321c7370c851ed642387b48ea31fbc3a847e98fde1fa23d1c7ef0f451e263f787888edf1fbc3b747678fde1d9a3d0c83b0f411e1e41d87868edb20ec3b6482790ca209a410c865104100ae43d802a901721ec4054837912620da40fc893103d17d644c85f4906b226441a484390ae21b23cfc8570f3d1e1642b8784908321d4428476b90ea1daa3b2c8850ec920fe441886a8beb212c2fa45bf909216fa41ec8430b7d1fe642085be8fef20fc2df4761907a16fa1d3c7f9074d1d063fb83a680571d8401540018e8200023a8c75100011d163a28000832f06c40cb4199836206620cdc1b1033506560d8819481b306dc06c419d83620672679c61319e526ce2d789b297cb1ce45f2485f8e76217a595c73b16552fae0df8bea90f306fc43c478180321e0209cc1bd02712e4e00d8b92809706dc0254e1d8e6e4c1a6cfc321258d3526190927a81db06fc07640e7837e039a075c1bf01d503a60df80e882ff06ec0bf41838376060a0d6c1b9035906a60dc81a88c971cfc3254133837a04ca09ac1bd026907f60e181fc8e1f1cec38741ff838607fa396c7390e591b2e39e86ca83c307040f041e38382078a0efc1c103bd07960e081e4834f06e40d341ab837206aa395c7390e551ca639c87288e4f1ce4393470d8e761c32385c73b0e152e3e0df8b8e8f4f06f43d347f5841e0e9c3fa87c990f61f226a1c2b70fca08ca3fdc3a70b7e4a6c3fd4d3189b212ea3f8c7f1074d1ff61d387fd0ff534a615b82350fcb49c43f24cfd80be037404c428381ba030a13ec27d075a0a0a67cccf91c491f7644c87dc99f707ec3044c1185be0ada40dc6dd24c2206a3a5c74b000128d639d873914692e6e5cd8c5118213206126873f0e763202608c73b0e723042640cc810da2335267cc2eb1d0d33d606780b499e71cec39c856f0ca61bba3bac83b0ee932f665e8e2c99e30f142e783c301d6004407446b189fe0b7c3584cef8ad610fa675c73b0e7215a4377488990ae2222672c56f0ddd338e39f873b19b7302c30c8c0e99af09a497a4cd18b8a15dc0778570999f1cfc39d824d19e21b446464ccb8c2e075a662c559085532fe95892e2997b0ba46e24c0d99b230343178cd2994b13dc33d4a9f994a367c1768a9e990b1b7492984be911b314c39f8739190218bc64247d78fae1b743f7888c994b0bac54f4ca397f21b4460b4c7f8da21b3c9174c518daa1b4c0234c11973633443688cce97371cec39c8c7f190a1b3c6414a2f8c5a28bc0538b4097332e6c3168b9898132b7c0388a1c96ef) (ReplayFast.packedGroup 6 0x2bc73294230be64d149b9c21727d207fc9b6c25f05be34a29a2d36d084250849a293f903824dcca0d53f9849250929b9d36d284e0ae42f393f9084e0ad423893730fcd509e2f381e5046e50969db8232a8470cd405785e71cca070421085f326da50849a29423284a085c63593e903c207fc1ca836b05360c6413f83c7259e3772a12c33521724b3c7f9921320bd508e19a85e7038207940f18237042e089485c8eff259e20347f992791efd4d162f38e3d227a085c0f0934503c550862f381c10dea4d9420585ab17260fac26184a108da507e9188488a6db179c220844926da085c63581e103c6387c9a2536d889244f4205936ca83b0e441a0541ba17220347bf54138bce1782a03c4d9099d4ec62b680ef27414eae1b18340a42700949d941478e961e7c0a34e65815e4eac9098e6527614e1e1b5829b078d39962f38217282639a47328421270e501c8be5413846e09240f080171f39501e2249412a70f4fa410b81ff072a179c00d940703c20a6c13f534d9aa635441e34dd79bae37541e352f9a49a1912909d3ab0be602bc90992f9002e4d341248231270e1f5410b8807264644f29a6cf8d08924c8c93d8803102e4d329c3c0af25f2004c90982310faa48049a6938708924eda9c3d13d1e1a07fc16f93d0a5f3484c97c8217270d4be690985e725f207840f1823704621f544039323268b0dac71d913d27d207fc14d83192689506632786790ded505e3a78230a82b137433453a7889e11247bb43cd879a200c40b842708e24e9c1fc5413a76e08c2a08c00123f24f72a07c53902695036153864aa8174a6435d5251a4a2156aa04c6ff0afe1feaa03c5e700361bd49b2840b08fe121c1f5936308d9501625283f4a807008c3a85373900e0fd41fd9328a427006c9b29213081613fc40c937317254a4e949871ea6ab205c2144c3f89fe0fe2167d3552645088e11182cf187d50062a084bca7d7141c9b753ab84be02bc9f485f322a64fac2f993ab227a1124213847107f24ffe27f927aa7fb005c8f153fb89d64f729d5c81323f24c8c9d553f9903a1d4c99b8818879b0f341fd83f7274f13fc9d353f7849201e29fac5e7044a105c30553f389764fc61fd84ff07ed4fae057801b0bda17cc20286f526ca484c20584ff0b5620645c983eb2442136429684a1097638642e953e9842e07f29e9c4a109114df69be881c98233044100536f85da4d0a711c3351a5102be2f780ae8d3710749b740afa7a61a6c05786871c4603bc854904f05da0cd469482b704be482c0fe93a5279b087c7774e239c063804711910708924f349f485d527d63bbc20b821f07ea07f49f7c60b27db0a849af53eb89b24f9c82753e99c02380c71193cd09b2413c883865703864e4c9f48eef082e087c1fa83f703fa07fc2d584c1072a1cb49e453e988924f9e01087dca79b3804701904f27aa4f34207881d07ea11fc9f2cfe327c700943a84e238bca4d94205850b07ea4f8c2788e23094a182c303821d0d954f8e9ea84a107cd4f8640383d4a7bf00843a353dd88920f529edc02127671d1c9ce881727654f6615b93d7a4161d2a98fd3a505da0cd498f409f813e000c04d53d58cae1354269850b0ac14f4e9cd80aea7a34d0c83653cf872a09fa9e6c65709a613542858541085210ac22484711c7638f41fa840f0ac14f2e16f9342a7931be437793c786d21c3a9e2c1fb0c1d4f0e10f801100b54f0619a82b6a77f0c7c36553b9a772025a936c40f07e947fe17682b68d3702bc34d91ff2239484e2f2840b24da0fd28ffc243242645f422491fea427484c9df91b8a42717a4121840b07ea11c490984270882113c1f580191f394efe121927f05be495a9dec7bd23ba08ca9ddc02123d90c0620683f685fb0c041d582fca7730dc412a40af8be602ba9d6c40f0826388e2b093a10a22174a0eec59703b9387e20583ea815f02bc87d47dda6aa0f5224dc5e909e20fba057d3ad0be611240578273a76a1f02057c449276e090c0e68231051208cc1bd81d1069e0c342248e1f1c461fc424d87dd102609cc21380af00014ede3ea93b5900e48041e893b3a52e109a2b0c5610ba54eb69d682430d364ec432b850b27561a1c2f2840b07ea11c49d985f326d94ece2f2842710261ee442686250c461bec31e860b0c0e080c19481cb0d960ae42788682a76317cc8a9526d88e249b41f553af8dee1c3c1d4872ca75b4d949d5c5f322794e8e27884d3000a0fba9d0c65709ad1a6e9d193a124f61a6a9d4d1f907a14e9e25d882b1052205c8fc8427252e0f32932d265097d4e769aa83d08d3717bc34d939d220d4e96010874aa7474e8434d939d09fe0fe42388427102647e41fb83fb0a0e4ca482353a18bde4e7434d8449220d1a6e2f7869aa6f312ac325535f894a192a439c42b24c612f234dc69b0d0e4e741248872a63f482c15b4873896a102c202936507ea16ac7008f6f26c6172428c469ba6d64c7c9ce840b07ea11c49bc842724d620544098819103a0cb4439884d24421d4c118825f04020b7c2f286230c4a18f437d86070d6a1a6c388935f0de54de620585e526f14e7e10c81fca73b4c7c9cdc24327194e6600f8fb6a72f05a40dd85d2a72b138425d53938c9e2c529c8c2c524160ad2921c55524851dd63ba87d4a71f0bb4970538da58e4b829c5c2ed26ad4e2641684baa63f)))) (q (q (ReplayFast.packedGroup 6 0xf142eb85d50e761ce42e283b9076222342ba83410de12236642888d28a932162a083c50bae1cf439c86ab0d5a13fc16f8c851cea12fc41887e9056638b470685e3058e3a42642c5d51469153e6d8854f183d22362eb85d50e761ce4672454f911a376c2eb83c51cc21cf439c86ad19e60b7c74083370bae153c15b87e7105e17942f184bb1c72137473d488d8bae0f14730854f0baa1cf439d8739183e1ab416f888d190a3a043778541243932167308557243922362eb85d50e761ce419686f106723a023e8c7131909153e39e873909fe141c3558e7c878b175439c85c507720ec4675854f078a22346d88e81257e06a41a38ddb067647dc2418e7d0fa21c4c0c48b64911b17542eb85cb111a15ac077886509aa0f8498a488da5b6175467583b107720d1c44683c50a9e1ce41e191f7090609fc3e8826f0c4e2ff26c6c7b903a122366c681870a9e175467583b90762377c1a38d91085a1d5444652db8baa33ac3aa488d8e7e1cec1e183b9192e31e430e888d177136462ea8ceb07620ee40c38ddf068e093439f873b0eaa4b0464b8c8d161e1b3c09f8dea9b1b36342ea8ceb0e760f0c1dc8d91257e37ac2f185e71bc609546e486fd04862ce295fcd911bbf175467583b9076201a42b580ef25b536462ec85d70baa172c2e283b1035a06a42b580ef10ca4b3c26a83e5262936362ea8ceb07620ee409d83470b8a06a41e2854f078647dc241827f0fa209bc59e833b28a9307e2f78e7c8fa3360c6ca8d910e26011c37e85e31b190f162a783c5090636221e2cc1f257e15042ea83c510ca33ac73c8db51d16377c0c4814b0f42222c36d86fd0fa1307e2ea83c510ca33ac60f52bf8baa0f144328ceb07720ec421e8067068e17141d881a91b6a377c6c4818929412196034856b08790f162a794a30906173c2eb854f085a03bc26a83e108de10c42ec83c50b8a0ec40d6886502d2023c95f47758eea02daa52c24318b5528e2e283b10352153c21685d519d60ee42418db51bbe36240c4834529433a2c39d8739183e2d745b18bf38d9e2d925d0c3c3077222362f382548a9f175467583b9076220ec1a285d5107633ac2a785d5107633ac3aa85c50762175441d81a90bb2173c1e18ba1111a09fc03380c5087e10ec2378085176a003a5d0c4b5292e179c5d04bb589920fe25d0ce791c06090c39e873907860ee412a8bbf0d122eea446c88d17e5153e2f685e9293e35141dc83c304aa0ec41a3873f0e7a1cec39c83bf0eaa0b545da8bbf17722eec5de8ba10c5a153aa4fc06308ca10eaa4ec61b0c3231eaa4dc5cf07860ec413f85c50912526c671d46519c5526e2e7844107860ec413f85c509120ee45cc825526fa31ac66b4b7787860ee412c8b7719c609241378d5aa9330f0c1dc825908e6326450f80a9172d525e74391f71cd1344669f93431a21525630e8230a927070c2f0549188822baca4552e587860efc1dc83b11d02090c7054d45a5ca090c1248d44a8ff004ca3f548f830a059aa46c73b0e7217141dc857324ea1bcaa45ce5d0892391aa44c7131d05521e92d817aa90b1d742df548389fe12faa40c73b0e72520290fd21f084d520637786f10a820cb4917547f842a0782912c2cd039d31365fc8e41189713ac2708e3498931cf439d87391892312c9128c4ca8fb0cdc6e293431a6d51ee2e284c10ae14df69be8426946b0ee41d88a3519e60d02a3cc337246d33ae32b8cea8faf1f5c11a547785f607faa3ac48304fd12e6417880709ba0f4c9f884b8a8e7189c605546792d618b44b24e2d8be231ac71647498e9208ca651c1cd0f82519c3de4c138e7e1cec6514bf78e76333c3178c1317ed33c62e783c301d233c49575471892251be97e87f6a8db38743bf804a982718bc609546b98d60bda606c44109b228ba5e9cbd30e7e1cf439c8c0ca8d3154c25f5467a40247742158c510465519631a862b0499518e2f78e8ca8c317c47144c138da2304aa2fc42d0ae12fe627584df1cd92fce5f9873f0e722fe45fe545d87f6181aa2dc5ef1ce1516639f873d07860efc94784170c0d515e73887131ce951562f78e9297f318b45fc5311877e0ee49885453858e1fca42ec85d112e1c82912c6d12449514674385f31c49305639e83f10c0d1d7e3af8d9497331cfc39c8b98913f218c44f4c03a3ba08d25e9cc530e7e1cf439c8c150c5a30725cfc62d18052e665e88b99173d2f46629873f0e722f443178bd28b130cdc6a1454f8cbe3a0a22fc5890e5e1b3c2a7824d092e117c3ad85270a460f4a522c06d0e7e32d439d8cb90b9e2f140378619148a03b411292e4a89f006c1f5544d8baa104c1fb85310c0d512e10e81fea8930a84325544796de04f4590544584fa09fc14e81fea887014c1939268a88314d429683f2a87f195c2b680ef09a950f606580c5053e03b2a1dc25f263550e608f805aa86f085c9f481ff03c60c641ca82faa86b0fec1fb5433833e09dc06554318a0e4d0a3b7c76f103950be2f79422a85b1c0ca15d2fd2551508e0578e650036004c00b85f3285611249db9423049208c412f93e91dfe4f6c82f542b9f1a3c3489e824927d2097c8368231285300843a7542788920f5421484d90a821352a12c2df03fd508e75193db1eb550863a78232a837085c0ff53f980f61dac3a353458bce089420b93f503c20fd4153935e9ccb) (q (ReplayFast.packedGroup 6 0x23c2364b25992204f45924c198be2394a5f4c3371a512f8e2ac833b245d2f56a458e8097972f646604a719966186465748238c322e922a7c73f0e7630621ecc3c3077e0ee41d8854f089e3534224854e878b0f642fe83c48a9f38e42258d56878b179c1e2445f8b9e17141e183b1091209fc5cc43e5802233f21e2c3c507ca393c6fc82431ca60f6410185e50bc638c472a81cd0f821efc417920b07ee13fc2f78e5923ee29c464f43e587b2080c1e285cf0bca178c2f3846907ca117c1dc83c304aa1cf439d8e831c0638f42248243179a313c5e5445f8bce0f942f183d90406208c22483f508e2117c703854f039a109c52dd2010f81117e22485e707720f0c12a85cf078a17942348c170b9e0f142e284890bca11a40eb85e707720f0c12a83d90bae1cf439d87390762351402f845f0c5e2f6430c924504f6030405e81fb16de027c04c86ad18c632fc3468aab020a3702411c5e707720f0c12a83e50b9e0f142f284690bc60efc1d892870486305c5ed83bf07720f0c1d892870486390439f873b17c61bf46428bd51c8d117e2e783c50bca11a42f385e3077e0ee416e885c87cb179c1e183b904aa4a0473c85e30bca117c0238e391cf60f1439d85cb0b8a0f9474087131cfa47dc27a8e610ae213742a98cdc88bf0f1473c83d90406179c2e785e508d2178c73d8e3917d2332c6ff8cb500da519473c8c7f0886340c1ec82030bae1754a408e81194608e43238867009a208c52d865f039e1f04403920108be10aa52dc73d0e720f0c1d88c1d19b209fc05080bd0096296a63fc5d70baa18bc3168c7f194d332e73c824d0c6651941f28c7f1d0132d639f873d0e76075c3138cc3189e3302653d4811d01313e32f865d0fe5305e0eb873f0c4e2f225f4cdff0e7a1cec6a28d57039a112c3e08bcd1796201c32e83d497b31cf439d8cc70c322f2a42ec73f0e7a1cec6618cc10cbe30ea2a7c2431cf50f862aa84bc87b321745f480470c4e2fa41f085d70e7e1cf439d873919aa0f642a786aa87b31cec39f8be907c233545ec873f0e760f6466185e50e761cf439f8cf7008e0f14616860f0d160fc467443d9878a173c1ec4be987c22f6442e83c50bae1cfc39e85cf0bca11a45f485e30c1e305c1268c4f190a330465383f1196a1a2c74686fd07ca3a4a642c3c50bde30b2627c73f0e7a1ce42e586ab23ee0fc427a8cd3194e3334224865d1c81305e2e783c508d2185c31381d697d32f641e28c1717d2397437e85e31ca9305e42e83c50bde39625f4c7390e7617542eb86f1065a1bbc2a083c50e7a1aac35691f709fe0b7c90e8e4a87cb17542eb946529010f862f285cf078a11a45ec885d17d20f941f04be98c66011a1f2c62d19950f86319824c87b311a41f283d907c24a125ecc85d183e0f1472785d70e7e1cf439c86ab0d5a47dc27f82df1cc22f647408553097e20a48fc85e50bc6183c71c8e7b07f613741e94bd99cc2175c2ea873b0e721bbc3788541065a48725ebd20b05652f5639c873b0baa175c378832d0dde150439e86ab0d5a47dc27f82df243a38d25d0d203085121762f28e3d0e7e1cf430783fb078a394c73c844907a2201491085e31d06173c23485d710ba13fc5d0868714e2525a5d0c5e50e7e1cf42e783c508d2394c73c8e3d0892075c2f3873b07860ee47438689198e330430c8255179521760eb873d0e721aac74386890d2a32da2a7c3f10c1d0f165d08bd517d221742a783c50e7a172c2f285e31c7a13d474184dd17ad2f5642e854f17aa2fa41e2873b0b9617942f185e71c7a13d47418e0309ba12ec5ec88290cbe36325f4c54f17d239e25eac54f1cf22f545f4c2430bce380a5eac54f09fe175c39c873d0d563a1c34784ff0a9e175c39c873d0d563a1c34a8be8911b39f41218e0890bb153c1e28e688c432174322454f878a153c4468bd51bb6011c3138bd5078a178c73686210a9e1cfc39d85cb048637f42f684f51c6a13ac6704bd5911a18842a785d70e7a1ce42f285e317aa186437e861d049a39043898e8d27fe1aaa5eac5e30b960f142f284f50bce22342eb873f0e7a1cec39c80470e2617c4a3286270c66305c6708cd524321aac3568bd519ca0fc49e24bd58e761cf439f8cf7077e0ee433082d5189d188644683c50a9e188402386fd190a2f6c2eb87390e7a2f5435584ff0bca178c6c8d27b1c811a9e2ab86a6990b178c736462197aa22342a783c5190a364431386211bb7178c37e8e6c9b230f1442a87e9193d33ce12f80ca993f1cf439c85d70d5a0b7c2f185e7056639b41638dfc990b2f54446854f190a327c62886cf0c4a21543a99465045d33962f18e26993f175c39c873d0d5613fc25f882b1082327c3124c85911a175c39c873d17aa1aac27f854f0baa11046428541097e20ac4208c9f0c4e188264fc73d0e72175c35682df0d5613fc368921c97c7189c5f14c858d9a1cec1e183b9076210f40348063068e096463a8c51193d2f56446854f078a1b345ea8bdb28ae1c4c39f873b0b96178c74686fd0bca390c27a84dd0c4e33825edc24d0c2e011a5eac5ef1ce22f542f18e8c97ab1bf43128853100e179472184dd07a9223644683c3077232142f282550e721cec2eb85d5111a1bbc1e28c8525ca178c7238e750e7e1ce42e58e9109ea13745ed862717a9321639c873b0bae17543778e2c911b) (ReplayFast.packedGroup 6 0xa0454881a900ca29140038c41077e0ee457d84d90cba50fc5fc8e412476006400d8d5f05ba209257dcc0718764bb457d4c418b9e11b4918846895f7151c603873f077e0ee461d82dd15f6185c57b4c3b802e006c90a83d916311ea6140887d0f5247dc5d3c6891d251ea61408e910cbe19742a385c5076206a40d68065152229142b88ba70fce2f440b7808f0772061400b808d0f512f4619682b4974f1e1c0804a918b8a0ec40d483bf07720534077815d1cea2e9c55682d715212e9e73a85cb0b8a0efc1d882fb0a323a4c176850716012a462e584f91d22197432f8af8948b151c39f873d0e720efc1d8800f17be070c2ef82f70d5a2a7c49e8619131d026e2e583bf026a16342e283b1035204ec2a38281180e0f1439f873d0b9e0f0c1dc809b08da291432e8703112a1eac0bd80f501f2113c5538a910c324c745404a458b8a0ec40d481ad0136173c2368c07078a172c5e88a45174e006c3ab83d909fa30e4608c0f315492e9e0e085cf08da01941408c07078a003c967815d18de2e9c2e58e9109f2301632f8c38948b2f442e283b1035206b4032809b0b9e11b41e2873f0e7a30149778a44980b070414083c50e7e1cf46b2815d1802003a522c3c50e7e1cf46008c070a8e113c0e085c5076206a40d6806505020f142e583c3077e0ee400792cf03c2057473a82d7155a14647498507148930060ec860882bb1cec39c815f02ba1bca5e8c5c5076206a404d85cf08da163409d854705020f0c1df83b904ba1ea438188950f5605ec1698825878a20945d3c4050ead20966038547089e381c12592eb17451ea639f83bf0772196c32f82dd0f522e9c30e8c3a8f53185c30c8ba2813716340b985c5076206a409d887d050201b40bd87a50f521eac4128759112a1c0c32d865d0cbe17141d881a9035a01942a3873f0b9e0efc1dc8bd1013611a400c809501760fd41eb82d71047208c621409b81421cfc2e583bf0772027404d8019002e02ec27e82dd1882310c2ce84910c5a11e25e8c5c5076206a40d680650a8e0a0439f85cb077e0ee45e88c0117be006400b84fd05ba30e430b8c4297bf2f7c0074c018b8a0ec40d481ad00ca1cec39c85cb077e0ee4002815f02ba03bc04b86f305ae13e406e8a9317ef048469b4bd180da028439f85cb077e0ee40458bf701de2f4416b84f90096310a5fbc5cf08d248c45efc1c116052f462e583bf077203bc16b84f914612dbe0bd804b0eb21ea2591c3170a56212a43ec5cf0a8e075c38bc40508d11c5612f8c108a8f151c73e85ef1cf1151e1408e810e7a1ce41df83b10ca61ab4a3587390e760a0474086530a8e47dc379854107720f0c12a8e611b62301c39e86ad05be1aac27f8e79097e4994415844123ba205c215847108e62f446c18d4507ca4d0c6954547a3ee39841408e810ca61cf439c86ab09fe39e42a384051c71151e19685470976519496b4547878a1cf439d84d909ba19ec73d4281850221f436685c50a8e1c542b84547980e0a0443e85470aa6398438ad1f7183d151e140887d077e0ee42a38c6b1bfe17bc73e91f71cc22ab46248e7a8a8f0a0443e85471cfa1c4c6324547850247dc7308aad193d0a0643e85cf080a11a41e186cd180e17141d881d70e262c8c1408c2d23ee15c4642855304f64aac5fb4281964621f42e7840508d2075c38986cd0b8a0a045ef857123ee5182140cb2310fa173c202846903ae1c5c38a83c50e7e1cf43038c070e761cbc1e183b10a8e15643678cc3198e18bc31f862d180a32ac14080c107e202845b78cb90362066c28f948497bf075c39f83c3076232ec317827b18012c8e43e85cf080a11a40eb87130e7e1b3460385c518d62c8c7048df523ee11242b88dfd0aa6189c65d41d797b6075a591cc6b0b9e101423483c50e7e1cf430383fb0c12080c36685c507860ee4591825517ba15c48fb8c2d294a390a5eec73f0e76153c5e38bdf0c2e2f72624c2d5058e3122591c87d0b9e1014234873f180e1cec2a98c4f23ee32145914c4f90fa173c20284690e7e1cec6168b2383ae1b3c3138cc28a9f08dc39f873b23b2153a43ec5cf080a11a41e2873f0e7a181c1fd860904061b3460385c51cf221f45918c4f0892380ca4b8c5b096a154c11b85710a9d313e2028e3c9647101471e873d1cf2173c2028469180e1cec22481d7189e173c2028469180e39e422481d70e7a1cfc1e286090c0e21f41fd82031c06316c30c8689198121f66038405078a1cfc39e8607082e182410183fb0b9e11a473c8c6b164621f2431c3170a56218a43ec73f0e7a1cec7418e3d1a5e389437e844900464ca46618cc710021d9402280430be60c5c295849f0532218e35c864510c621f2591cc6b16464a8ca284bad87b2318463186191759327e6038e610aa61b342e28571080a38e439d87390b9639ec27a84dd19be337436892ab190d2ab61e2873d0e762ab2642ce61089238d263fc42b08e2520c1fc4c4f8d12331a60ec33b04692f465e88230981f0ba41594c0b8e7e1cec607937d0c2e302a60cce7d04923582603ce531832393c39d85cb077e0ee463584051bf238c460385ef1cb247dc329864d1c9613d472e8e5505aa1bf416384dd188d301e2e7840508d20f1439f873d0c0e18247298c191c9e1ce42f794651cb21ab435581fb07e2301c31994729833306470b408f8b9e))) (q (ReplayFast.packedGroup 6 0x26c6688c070a9e13fc1fc847110f5153e60385550a8e0a041e285cf078612fc9219307105611c4220949123ba025c2a780eb19e608c2536c2811cea301c2e585c50a323a4c1fc868b08e2490a3aad2ab050247dc749868d0ea9026e522809a8eab47dc2a3873f0e760efc1d880ef0eaa0bec62c8c570c32350a425c2c9184d1ea6047807f0b9e11b43d4808d10963344955816b1531212e1e183b904b2023c03f85cf08da1ea40468281078a0efc5368b0310962b9c6a2864f05ae0792581c5cf08da151c60383c5089e0f646a983ef07d650bc0b68aad1ac12b9e1e2808f00fe173c23687a9011a29b41e183b904b20a0439e873b0b960efc4258d4503ca0b5c33d840509ed212e2e583bf026a1cec2e283b915c22f345998a81062e14ac0838bc50a321a1c425865b0cba197c27c82d717492a161dc873b0e7217141d8875e94db195c22f8a6d02b11ea652287a894db0f0c1dc82590b9e11b42a38c07078a1cf439d83bf076213141a0867b07de0b5c1ec81e515f637246a282c51745056639d873907720ec40ac445f81de15b40b4407f8016002443e808d011e01fc5368a9100ca33c454283c3077209642a385cf0b8a0ec4244827f15ce34ec6c4824908bd2b9e2e7846d0a8e301ca4c8b76950b0f0c1dc82590b9e11b42a38c070b8a0ec42278d3b091209fc5bb8a8519252a461e183b904b2173c2368547180e1cec39c85c523c21bcc2b991f715222bec2278d610d162b9a57dc73f0e762bdc57d949d18f12bee39f873b288e18645b5813d163d2bde5d98ae1027a2cca548d1f715212b9e2e7846d0a8e301c1e2844f07b23584575868d1a212aae6038547285e39c2536ca6d15330a046b28c0718de17142bb8deb0b9e11b42a383c307720ec412c834717ba09240ab81431765055e55e8b3502822cc203fc05f00c2301c2a38157155601fc54c4aab82ae171439d873907720ec425a875f8ae605661a086f282af173c2e2848905021d7c603407f80c247c403f4153898215ca03fc05f07860ec413f85cf0b8a122443e8547180e054c11b8b030c66055c03f862f1815055e6358d7282a70f0c1d8827f0b9e171424485471732054c38b8a8482a70f0c1d8827f0b9e17142448ce30a8d023e1dc808f02a6055c0ac92c0950b314c5ce8a84954f301c54c854682af1cec39c83b90de6055c9604a99a846525a542c73f18a62e7a0a9c08f0e761ce454286f31532054c0074a998e761ce42ee85df0ddd054e1dc815325812a463448de6950b0ee454292b7001d2a1639d873907720ec42ee85df0de2056c1a0408f87724b040478547150a186430e8237050202345368a4501de39d42e583bf026a4b8c60383c50e7e2a640448b6b15222a9a54cc5cf0e2e4aea542c281011e02345368a4501de39d49718173078a0f0c1df83b907622a140498a991c162aac6a18ae70fce0acc15c865f1d221d5c5568aeb1d26141ca3e4ae78a8e0a0460383c5100e4bfc69b8aeb2646391a555c28105be32f410081ff04be085411894291a6d2a6616292e103a21f043c3874d021203ea542c08f0b960efc0468a6d148a04d41408a8501de39d42e7871715312a162a38281078a1cfc30b949117ee2a1254cc5470502301c1e28b3315022a460818121059e34dc5758e4694db151c1408c070b9e0f0c1dc806100ca096423680e918de35946ca890184922ccc50f814d814e02949be408f90fa151c1408c070e76173c1e183b9011e026c030825908da31bc6b282491799026e140873b1201023e39d85cb077e0ee40778e75011e2ab474882d709f20b242708c46811f39d439d85cb0b8a0efc1d885191d260bec283868d18d10236140873b0e7217141d881ad03520194046809b029a053c0a886f3011e24060078bdf03824b944a7408f85021cec1dc808f197e223c5ea8aab030a04840088d36911f0ee400c81848137101404d48258bba177c37781610de1156e06e80568137026c04685c5076206a40d6806505021cec2e785cb077e11a42ad87a901de057409a84f717aa2aac07a8cb28f531cec0078bdf0382253c04e8d448ab7172c1df81350b9e11a404683c50e7e1cf439d81db1556156c0798c011879156e39d83bf077203cc1698c3c83b7172c1df81350a8e301c1e2873b077211241ec8017002237d4691812126220b5c1628a98813702342e283b1035206b403285470502301c39d85cf0b960efc480840508d22c845ea844907b205740078135002229b40908d22811b17141d881a9035a01942a382810e7e026c1ad835f06c22a443d48a45011a001c62081db24762b8430b8ae683b70a0460383c50ab62f545708af703b64c422adc3c50e7a1cec1df83b90c9e19f416980170fb60f64570409b8b8a0ec40d481ad00ca21f41408c07078a1cf439d85cb077e0ee404d8a91148a001c62087a9011a156c327867d0cf6101427b91f705f60b4c00b81d907b207fc54f8afe8ab7196c412840502760a042e58bd51c8e2c742ca857f0e06223c41a855b096a13dc26f8b18904b0a041e2873d0e7617142b891f7156a19447498bd50cf61a2ca3d8b1a811b17141d881ad0352019452280071882151c140873f0e761ce41dc8cbf029e05440c286f3246200440468bd51a6e0484553861915011ea62e283b103521cec39c87a9104a053c0a886f2904b1ea42e283b1035a) (q (ReplayFast.packedGroup 6 0x194c356875f155a0b7c27f8ca11b7101f62a38281180e1cfc39e873b0e5e172c2e283c3077e0ee403f81db17b611142268503111e153c6768cf713aa186c5f3825904aa005c0ae8b8b036201f43588159101a146409a868710fa049444d407d80fe153c39e873b02ba2e2c1e183b90a8e076c39f8cf70c362f9c12c83b100be01f43d4827f14b236240528c1a82bb223c39d873d00fe153c1e183b90a8e076c39f8cf70c362f9c12c8255002e17141d881a918fa0574358454f8a8e076c03f873f0e7a0f0c1dc86170c3a2f8412a93f5111e1cf403f85030e7e076c2a3861719ce0f0c1dc861d17c2096412a83c513a2301c22484410b960efc1d8926910fa04846918d2f289e153c3d483f1170a017c5e9810504f61eac636489b8b420e2c95c488f83b601fc2a38281078a172c1df949124d234dc090887d8e7e1cf439d8ab30c2e2ada42ec38b0e3d140e2a381db17b6140c34c868700fe1cf439d83bf0762217430b82fb18e121762a381db17b6140c34c868700fe1cfc39e873b07860efc1dc83b119ee31b430e82ff17c2212e63582548a0713fc0ed85470502212c281885d23ee1014616485d9cea1d7c738484b850213fc42583f90a8e076c5ed8599180e1134227844500fe1cf439d872f0b9e17143ad883d11421d6438e83a307160e2424480a101ae217430b8c1b017a296242ec73f0e7a2e1405d8a5490973424683875f8e7a1ce494f4717896a2a9a0edc5cf0e2e076a0acc73b0e7217141dc83b10ebe13240ac47a980fe173c2e283c30762122413f8bd28e3711cca4d454f8b8a0ec40d681a902ba48c20edc07f0a8e1cfc39e81d71982076c654862d0e7a01fc2e583bf078a1ea457592691552048469741db8e7a01fc2e583bf078a1ea457592691552076ca2785470e7e33045ec83c307721c6c12c81c10b8a0ec42a783f1196e041c5b6815d03511f6e316862f26f91ea603f873f0e7a33042a381d70f52189c71e47a980fe1cfc39e871b078a181c2a3873f0e7a330439d8cc70c320fec603873b0e724edc1e88803102e10a42a0932d0de51c6e03f854705021cfc39e85cf080a11a40eb8cc10c4e3a2a38cd3a50f1a045a376c73f0e7a1cec64d86191929076e2e7871703b5153e2e785c5283d0c2e005800d0d61076e03f85470e7e1cf41e183b9198209545ec41d989ba224a04dc689011f0f0c1dc8e87011e005c12c8c19182d023e1e183b904aa223460b408d815e30b203fc07f10fa0a042e785cb0b8a0efc1d8808f011a076423481db0c9a193c28c82fb1d262f5404d41db878a1cf439d85cb194907661e2873d0e76172c2e283bf0772006c5b882d307ee19f43268518811b076403f808f03b6001c0028003011a0f1439e87390ca61ab42f0948d0616223c0b486ed02cd0c2e04781db0ca61ce439e86ab09fe1ab416f8547180e0c2c2248c8519423902185c08f03b6194c39c873d0d5613fc1858d911cd90c2e2e584f50b9e11a439d83bf07720b5c6258c051965076e140873b0b9e172c1df83b91d2239d4202846909ea391c5ea84dd1966197c16b8c3883b310141d883bf05f6023c046887d0a8e173c23481d90d1230b20ecc5cb09ea171428c809b1ce248645b48cad0226317204dc68b0d1a317a047c87d050247dc0478657174d023e1d883bf23ee0bec03f8547180e0f1439f873b0b9e023c54f809b156a2ca423480170fb62eb204dd1f7011e2a7c1d883bf05f601fc2a38c070b9e0ee416b809b002e006c90a846d030a0f6462e8c2301f22bfa04dd1f7011e0ec41df82fb078a1cfc39e83c3076209eca2c8608811f0ec41df91f705f601fc0ff808f078a1cf439d867d03b22ca2047c07f07620efc8fb82fb03fe101410183c505021cfc39e83b905ae023c3038c6b07e2026c7488e0d17aa391c16484eb0fe5026e03f80050b9613f426a85cf08d20f1400385e1096a023443e85470e760f0c1dc943f0dda2a9c12a92c10136293457d885d1bc5026e2e584fd00fe151c603873f0892076c720865f0cba208a047c0050b960fdc26983df09f901fe046887d078a1cf439d85cf0b8a0efc1d8808f00fe1ea404d86b1061647dc22f865705f605648f884c5099219ec1fc84890a9e0efc1dc82d707620bec7148a9f1c4e1a2c42546b18e7a1cec39c83bf0762291400781c30bbe0bdc4c986ad153d0c2e43e808d011e01fc3d4809b180e151c39f873d0e720f0c1df83b10d6204eca17830b0ca61ab435582df05ee13fc38c871b07ea1eac13f889b08e609bca39489b9afe2ab46509343082e3ae23d5c3c50e7e1cf467d80ca8e370f1439f8c148e3339a45568ca11d050c2e2e583bf026a21f4046808f00fe1ea404d806d05021cec2e283b10a322aac17d8d070e320e14185889b0f561c6c558810516f91eae567810514d11c6e2a382810e7e1cbc1b0858d02f61e943d58897074e1c7438d85a10c822dea44dc3850b32044c086871d14f6297c44d83610b1a521a38cc7a900da023c046887d05021cec536851f0b32298c38c8b51020e2a72531cac3020e298a38cc54705021cfc39783610b1a05ec3d2925b112e1fdc38e8719071618fc5a74a6d98d22c0454d8ca116451d5627f8ca08d6321f4046808f00fe1ea4542809a8a9f080405e8717012d026e140873d0e72026c9558cd102d637ac3aa8e7514da153c35882811cea) (ReplayFast.packedGroup 6 0x1cf403e80470c2628d430383fb0c12080c8ed81d5011e193c2f78e831c4a10146358e3d1c061374121809a83ab01f4023861319d628d4185409b858e319a047c07d008e184c39d873907720ec437786f10ade0d0203fc24324fd011e047807f0e720f0c1dc83b10136093402381d50c9a0d0c1408e791d0e186419b85f307b22efa140c3b90762023c0ea83430c9a026c023824d00fe1ce41e185f10bde39f47148619066e31ac12a8bbe83ab0ee41d8834300fe026c0238281066e0752140c2bd1cf1075604d8047049a1ce41e183b90762075473d8619177e0954635827b1c4e09ac5fe41d58e7a1ce404d8c9d008e075425a85cb0cba13e4645409b85020ee41d8834300fe01f41e182c328ca18cc04d947519010b0e313828187720ec40478281068619340ea84b500fe0f1439f873d0e76172c73c8e830dfa0cdc30482c31912101427a42c38e761cf464d8e8300fa0f1426c84dd0cc238f461a922d1a9232645de428185023a1c34482c305023a1c73c873d07860ee41d883430dda2eec2f983d984aa31ac71242c3866e01fa140d46500fe0ee41d887130686189c1e1809b04f60a04635888c85030f0c1d8807f066e189c1dc8343013609ec39f884b17710756047807f05860754328865507b20a0473c87131cf90f66a448e8c850301fc19b86fd07720ec404781d506861954161873f0e760f0c1df8c97050231ac13d82f917f631643178cf885030ee41d8808f03aa0d0c161865500fe1cec1e18255177a090c44687131c050756161807f011e0ee41d88e611cd20a0432681d51cd90b0e047807f008e0b0c32686551cda1bf473042c385860c2ea2d8e688587011c047807f0e7a1ce41df83b9076219441a182c31cf6319419b8c6b193a0b5432f8c368587023c328804700fe1bf497342bd8dfa3a0a140d4571cd108be5928b8083af04fc589408f811e39e4a32808f00fe0cdc39e87391a520b7c3568c1e811f023c03f83c50e761ce41e183b907620d0c0eb822f0bc2070412a893f12a21b444a7422f80fe023c1dc83b10686075c1e2873f0e7a1cec1e18337045e1bf4741867d057a0a045dc42bd811e01f403f822f0dfa3a0c19b83b907620d0c0eb87390c2e0af45df8bb30d9e10cc5db42bd8e7a0f1439d867d0e7e0f0c1dc8281a5de0952117c08f00fa01fc19b83b907620d0c0eb873f0e760f0c64b8bbd04aa09641178c91086a320c2488280845f1cec03f8337177a1cfc64b822f18f6125c140c73b0e7e325c0238d05078a1cf43048c6b03a64904712867d186a2fec1308e83057a0b0c1c49258845f011c2ca85410e762ef439e8c9b0e7e325c03e807f088210bc0458b9b147e124414c862510aa1d4c1178689071218820edc89f0c89075e03e873f0e76075c8f28337047a076c64b949d085e10cc5cd8c910b2631ac39d873f192e124403e842124822fec66b92f908ed076e03e873f0c3218741268c790d9e10cc66741d7878a17840e091e4811f01fc1e2873f0e760f0c1dc83b1011e31440eb85e1038209541a1893f134618644d341d780fe023c2a0807d07720ec40ed86cf049a075c21783430c522e6a0edc07f011e314439f873b07720ec40ed8343192d076e3138046811f01fc04783b9076207561a183370dfa011c39f873b0c4e325a047c3c50e7a1cec39c808f0d560752047c3c50e7a1cec04781d5a8c619ec33e84d9057205761e2873f0e7a17c42f78e290c12181c2028c6b04060fec7218e09111a319a047c4ff00fe1cf439c86ad05be023c96f91f71cd9023e39e87390d5a0ec41df808f05ed026e609824c811f1cf41e2873b264219f2046c7d907a501fe1e2873f0e7a18241e2873f0e7a181c20b8e8b1c5a0f0c1df820304560f1439f873d0c0e101463583fb1c8e383497281cd0f82201c1e9807f26223a4203fc40509d6391a03ec07d05023714603854700fe076c0ea91f702ba026c00b808d0a8e01fc0ed81d50136005c8fb8c07015e023a04dc15d00fe076c0ea91f70a8e075c60383c3077209641ec809b0a9d057603f81db03aa151c0eb807d180e1cfc91d80190e2e006c6a28d3f089e05720edc5cf08da006423441d580fe075400c85cb09ee005c2a38c07078a1cfc39d8a490eae31340ed84491c820b246218617188d076e39e873b196632c49768c3883ab01fc1e2873f0e7a0f0c1dc81db04ba075430441db83b6151c18582490a05153e39f873d1795140e2a3873f1792075c03e8c070fb636d2185c07f03b6151c0eb8c070e7e0c2c0ae8d5a86170ec41e183bf07724d3439f873b0b96351400d8d4d09ee137c53841db980e10141ec415d8fb62f220acc249046101fe03f807d0a8e301c1858db502ba0564620871b1ad1057603e8547180e11242028da682b301f403f86b11b6a301c2e785c507860ec40ac805f1ad2122413f847304de2ffa0acc54703ae17141d8807f06161ac40ac81a90e7e1cf41e183b904b2060c5488bca82b301f42a38c070b9e17141e183b907620184032846d1a7e09640d68cf11ad2113c480407f80fa301c2a383c50b9e172c03f846d1a7e056422780ef1b5a05741f784f9155a50bc6e0415d80fa36b42a381d70e7a172c27b8da724f6137c27f8cb10ebe1a2c6e0407f801a01fc0acc07d180e151c0ac875f1b8217bc732407f80fa301c2a3873d0e7220346d6942f1b82))))) (q (q (q (ReplayFast.packedGroup 6 0x315461986010d423234383849f0b42161c38786cb0c0a2c943438c770b1a14a444d4587837a2a840dd8b0d03722d740d7865b0ce619c46438b250b0e149452643d9866a26840dc8b5d045e06ec1db87310e66342c3838b250dc20f625dbc33518c6314462c81bd154206ec58681bf147a06e45ae822f035e0edc1e083a725524c0c0268c5f25fa1f2463b8c61172200dc07a8c8718ba1c3c59285ff0b1a203c1088c8d038a127c30c80db176e01b412e4c61866a318c6288c5918c1318e0dc8b5d03760e2c1c187070d423152628c1bb066a2c340dc8b5d076e0d641b08c3318a22c92630c1bd154206ec58681bf147a06bc1d38c5f0c0a31da62fc04d1895317632d866f164a16343814c59837e28f414a8299172218046464c578b8e0ebc629c69f0e593146338870e8d43171c1d786a10e59313e0fd83c1075e09ea626cc490e1d2de607a8b78989700e424e817501b531262e383af0dc22c9c3964c478ba20f043254baf837e17440de8baf0c0a107491e8054975f06fc1db83c1037a017402b8225175d08be2e383af0d9a1cac1174c41837e06e4506829916bd2c460dc81bb16c204fc58841d7837206ec0eb4c3d837206ec0de8a65027e29d261ac17500951a2639a83170a564aca117c3b70d9a1c340df81b903761744383822f186a28f461e868905220a6463a940d19191a260dd8b0d076e1b343868c910b1a0d840dc8b5d0b420e2c0de8aa1037e28f439881af18821ff44518721188e32343448c8f0bfe31dc24e85290ff5311e0d787fd10d206fc57f8a3c988306e45ae85a1037a2a840df8a3d0e6206bc18983171722323c3008c8d093e18143228c7710ce14a43ad4c3d837206ec61e87068e831d643a04c3d876e1b34386822f186a17441e0864b0c4e323261dc7f10fd60bc261bc10506124da40ce422f837206ec36a86d1045d30d60dc81bb0d9e075e0eb8b62985b006404b4c239ba635042278dd8983f119400c949f087a0a041f54c1b800a306610f81ff00b6183418e8476982f15a42678c1595660572609c0f907a9302e1fa83f9180f0fec27f8ab0980b138426f9108980309040e64077836606dc03b4bff8b5e06a2049c09303092ff6279815c97f7090c5be4bf987ee128c1fc4bf7826614cc29c84ce8eeb1dd411a4be7887a128421f4be18e961e14905810117bf050415a4bdd803e11cc91c4bdb84ae250a5ecc80524422ef25eac5b50e5120ee077883b0ad6176c26b4bd388ca10e25e5c61327912f1620483ec8c53128432b93a10c5213525dec4df09792eee28a83f8977300448f146db897a494c36d4bad881617943054bab837e06ec1db85d1078211a45d4c09f174609525d3c005012d2e9613d80c2974706fc0dd8017012d2e7e283921c973b137c38b4b9b837e06e40624b99837e06e45c5c48301892e161628b7da4220ad25bdc5f11b0d1bb6077845f0dd92dde16282b496e334541038d9896db1af433e4b51877a0edc1e083af269a137c6a54b4f8406183259ac5a10716066a594c3610e052c8e1db83af06852c862f186bd0c192c7e07982b0963b11c40624a99818634e210dc21b15320172536c4a714d92c6e190831903fd00ce3c388070e9a03fc01983d282a7168c0a94b038aae12fa177c41707e9096e70982ef1b51095e12b83b504b52c0602d80550a5e12c40ae4aff8532127c3224afb862e14ac097930501b12b9e22184470ff12ae618b86b6956f16d40d64ab58aae12f2559c5350a5a0fda128c51107f1093e127825101352ac625d8aada4520f4a555c3990b5a1aa4396485f86de217a554c067090610ea553c61324f92a7e3c48808842b085400985e727d2078ca3f8a9d83fe0e5418c8046953717b40f14a99863a07fa548c39f0b6a06aa542c3990e5529ee10b831f03fd29c62f58a2894db0a7c05e80e894d31bcc37c864f0e1d298e1fa83f91097168c4254a598dfa19a252ac55310e52936a3787029493004c9a2436b83c20dac0f14a458b621caa51ac5b10e592746052803e929f048402249018aa61f62447c5a50b56135a446c569274121f610f81fc909714bc16147ef88e610aa3ecc42b24c612fa3d5c36702b64b023d4c40902b91dde1cb85af03591d7e151836501351d5e27583d28e7f085c306473d8f1220c239dcd991a2a1cbe0df81bd0e5d1ce60ba8dcc8e5f004c10a80548e2f1c5c1ea471b88820f5238bd22909791bb61a181668d6316bc0d346298a5a18862d5815c8ba715a421e45cf8892109a2e5c0670b8b184c21e45bd8d464efa2ddc52d098214622dcc5b90b7616f4368837f285915862c680750c3a05ec52b87048a9f0c4432f86b68a8f16b41cc86a90e51140e1b9870c892f14fc195926888ef14fc09a44058bfa17821ecd3930e1d0f1e2f381de878b176430443c38ad2195c21e800909a90efe04e8097054a03aa1dcc0250ee24a4405b931302390ec610e82f303fd011e02393868697011c9d64349808e4d8a19fc047272d0c2e02393d485b7011c2b042d9808e0cfa161c04715710af602387768503011c953424d808e4ab20eac0470fdd057602385d28137011c1e3408f86920ea41a5407d85b60ecc16c4047808e17bc04d8e78808f01f40238613146a476c047864f0e7a1cec1e183bf07723a1c7468e2918d6095416a888d1c120b1c0ae8ba90cba2eaa04dc3c50e7e) (q (ReplayFast.packedGroup 6 0x2e1a026c0c9009908be238804b037206ec0b585c70ba20f041d786fb0de6192c6ee872d16fe194c37b86131ba6108c2398b6b1ad60636236818b80be2e6a0abc1b9037617441e081570c962b4a0abc1b903762b44562816b009637642e385d1075e37740ab8ad70da6185c30c8de915922af4379872d0ca61bdc3098dd308da02040c5847108e62e6c6b5418b8b8e06fc0dc81bb0ba22b2c9be848902ef097c0614157837206ec0b5804b1bba23941db870d0e1e31243138ad8809b02a46b5404b831a06ec0bb818b028606fc0dc814113de311c569849f05321cdc0de8a5f11ca08bc2e683bd076e1744025870f15ae15fc1aa804d0e0e1bcc1bf8e7f1d12185c3168ac91596055c29285210a5214ac5668acf158e2b541eb86cb0bf21a74939846882af06e40de81bb14be17340d787610ff6225c18483170e3a2b0c56a8687277d01360dd81770316050c0dc8141009a2b041db870f15ae0d542bf818d037e27bc6238ad3093e0a6439b81bd14be08bc2e381af0ba20f041d7872d0e56097432986f70fee20f430992fd0eb21c1430b86191592055c236825500da074c06d8037157501360c581b902ee050c0a081bb076e1c3c56b83550afe06340df89ef188e2b4c24f82990e6e06f452f85c7035e0ebc187804d0e5a1a1c12e87f90ff64a641bc854f15861a8456a425d837606e40de8a5f0a4214ac5678c5715a901360bb818b028606e40dd8141076e1c3c6238ad3045e1c1c37986271d11012e0c681bb02ee062c0a181bf037205044f78c4715a6127c14c8737037a297c11781af0cb6012c56b857f06aa1c0c44a875b0a4a14842958acd159e2b543398c5715821c1c18785b88097196c0c681bb02ee062c0a181bf037205044f78c4715a6127c39b81bd14be06bc02586710cf22b5456683170a5615eca0587f880970edc386818d037605dc0c58143037e06e40a089ef188e2b4c14c8737037a297c11781af0ba20f041d78ac1069e0c3c12e870714d20dfc30983a70ffa0134451871f0c5e2afc13f80a1009601b42368259159201cc0ab425d837606e41db870d0c9e06fc4f7849f037a297c47285c7035e0ebc39686e10d0e1784335866d159a2b542bd8688831b05dc0c58143037606e40a081bd14be23942e383b7075e16442ca85510a9a2b3c383872d0e561a9412e86130bc21bdc38786750cee2b3407b8ac0831706fc0dc85d10782062c506818d093e192c5af418d8ba20f043258177187a0634588852b035e06e40dd818b158a160414a82dd0e0e16543ad8867037e28345af862715fd0b760bb8c3d031a2c440dc81bb03162b142c085c7035e0ebc16e872d0d0e1a2216ec1770372062c61e85910aa215345ad81b9121e06ec56285c7076e0ebc396872b0d4a097430986f70bc21c3c33b82dc84bb145472441d7964e1c3c37b418d852a06e40c581770376075c12e818d0b2216545ad8c570e0d0a560dc818b121e08bc0dd83b70e621ccc6858707189a2d8a12ec1b9031606ec0bb8c3d0a4a14842948b5916b62d5462b870704ba17fc62081b916be075c0df8a0d07820ebc3028b2d006e0c4c06d877b009a1f24433820f0c8a079c317827b167909760dc81bf141a06ec56285d100da01c43bc8b5683af06e40df8a0d093e12745af85ff16a906360bb81b90376062c5628581037e283461e81af0eb616fc44a8333031a2d7c30085ff165a2d5414a8c4a831b05dc0dc81bb03162b142c081bf141a30f411783b70c7a0a640c6865b0e1e075c40786170c322d5c0ab83d916b2097416ec0f3169109760dc81bf141a0ef41db825d00da036c01b82dd03a62cb212ec3b70ba20f0412e846f0bce074c1eb860a87b306e40dd80f5158906360dc81bb158a0edc5948b630e1e19bc07a8b58831705dc61e81bb076e04fc0c5870f031a2c44337867116120e8e07b8af4831b06ec0bb813f188e165c0dc818d0e0e1cc41db818b0e1e196c3868a690c2630f418b852b0baa1ad40df81bb13f22c3c24f81af0ba2181c35d887f0eb615f42bd8b0723ea2c220c5c1bf037605dc09f89f9188e2c3c24f82990372063438387310316165c61e822f035e075c379857f1cfe186430b8adf160e0e8c58883170a561fec3ad86ff10fe1aea1d1c1bf037627e45d78d35007200dc582860515b506360dd8177027e17441e0818d0c962c3a0c6c18b02ee04fc2e381bb075e1cb4395868707462c441ec857f16261b840c643d982ee30f40df81bb027e27e424f8597035e1a221d1c5c7075e1cb40df81bb027e27e424f82990e6e165c61e81af076e1a8462b8afd161604141848daf0a421af43878db72812075a0c6c1bb11e20edc2bf857b16262c24335870e831706fc0dd8177027e27e461e81b907460e2c0c6818b070e0e0c3838aed15fa311c3508b0f1622127c57d8037189e2b6a0bbc3350ba20f040bb864b191906462d0885c831f21dc35d4177837a0cd45508587191e14ac18b83d903762c340df8a3d03722d740d783b703222c94386870f113605dc0c7489b934206e45ae81bb07163124383418f831e127c14c81790ff5063e14c818e83230a6418b83611136063e0c8818f074e013461a489b86c2163424f82990a560c5c3fd85bf031a0ccc61a458787b20cd40de8aa103762c340df8a3d03722d7411785cd077a06bc1db8c51176e0c4c184830f1722) (ReplayFast.packedGroup 6 0x5ec2ae8501906a1e9226dc37d0b2e1b340e083bd037e06ec1d784db0aba20e43ae8199020e041450089f70d520bea26dc1bf03760edc2bf8c4d140d0d561db83c1009a012c0dc81bb02d60ef40df85d1075e10842348499065e0d542bf857b0a86281c4ff8dd709e21c3a1aac49902ae165c0ab837d009a012c0dc81bb02d6376468085c7037e06bc2e883c1075e0d54664864b1bba28141ec87db0c7e190461b8a090ec227dc39685210d5228021aac04b037206ec0b5835502ad12660ab837d0b2e0a54036804b037206ec0b5858106a605ec3d28cc906ab0d540cd40d1852a01b4026804b037206ec0b58157037e027c50e8a2513e211041be859701a216041a9817b0d9a0e9e3d28cc9106a066c2ae835587b2377214ac04d009606e40dd816b1bb206fc1db85d10782350412c8249052a11b46118a1e852b06e40dd816b009601341e083b704b237646a08249037e287451280d113e206f44ef83bd0c2603cc07a8a1b1446506416b40d1837e0edc3868de90da6289a026c04b037206ec0b58dd9009a11040688dd306aa018c14a8d411a2e11643d68dd086ab11040df81bb076e0f041d7843d0872184c3868de9148a2ea46ec81bf03760edc1e08d4104b201c4124849915ca1b3c574429580c6019c6a080cf1ad503462208dd9037e06ec1db83c1084211246118dd1013e006412a85ed1c3d01360dc81bb02d6012c6ec8157037e17440268237048609246e38d41002e027c04a805f00c635ac6e9846924ee029c0f084271032488410b83bd076e0f041d78dcd0be6102c9b28de5172613fc28a84d90976375a026c04b037206ec0b58157037e174402680d11ba611b40a6854f1ad5034602581b9037605ac1e083b701a20964026808102ae0d545cc8d6a81a301340dc81bb02d6012c0ab85d109b611bc14a80d1074e08cc3ea81bd0a0229fa1d3c1bd14fe00541ed8d1700722ec214ac1bd15060e9c14a82310faa161c00a83db1a2e00e45e04587837a2a0c280c5011a2e1536017874c8a0306fc0de831489b706fc0dc806317160e9e6b58355814a028ca0b40d182ae165c1be8421037206ec0b5804b1bb203446b5819b0f5e20dc069924b052b019c0df81b902ed034e2bf86d30ab9034602581b9037605ac6a081570b2e10846ec80a501a608c43ea87cd105e213431286d301a2184c6f4412d844a0782068c1b9037605ac6f48d01077a06bc1db83c1075e1bec2bf86f70aba193c32b8653106a37846eb8de50ec2136c28084ba809b012c0dc81bb02d6055c6ec8d01035e0edc1e081bd052a350412c8ae115022f1c5d985810b2e0df41a9804d1ba60d5436685cb0aba35ac41c883701a2034c3fe812d0fed0d561db870d1bd21b4c5e6404d9a0206bc0a6819b0f6633243ac8355092601343b0823102561f3406c884d0532188a1aac42726fa204c40e828b109a1d44311802f093e036214ac1bf03760edc1e0809f04aa2e8c02f80631ad605346e9425d8b8e0ebc395422f8bc61af4303418d8bc61af43044157809606e40dd816b045e09740ab86e1076e1c3c6ec81b9078231244488dc704aa090c483415782ae0a541a9825d045e06340dc81bb02d6012c6ec85c7037e0ebc6ee872d0ca61bdc3098dd306aa0e9c30b83d91ad615342a7c05f173611c40bb937c8a9b06e41db85d1078211b412c8b3287b311cc137937c874f171c0df81b9076e17441e08b81142a2ce42c0825900da2dbc050847309122dd21aac353037e06e41e083af0c3208b41248b81142a2d0c2c092f116dd0b7618b852b25690a560ab81b916ba160448781bf141a0974117818d037605ac0258dd90b8e17441d78ddd0e5a075c30986e11ba62d8c1b086170c322d5c935846d08e601b45b741d78ca60edc0eb425d845e06340ab804b037206ec0b583b714d21bcc6ee861304ba2d943178295167909760dc81bb02d6012c0c68ddd076e055c0df83c1075e0d4c12e858105ba285c1aa827f01422dbc036806f04b22cea1aac1b9076e0f045a2826b045a373459d93e904a90b763138ddc852b37743168dd3037e06e41e083af04fe0b745088b9b00be3504611829485bb0f041d7827b04fe37646ee83b70e1e175431e81b9017e0b742058bad0c0e085c3388dc704aa0b141218b2e85bb374c6ec81bf037217446e88469175611245078d41052b01bc3ed425d9bba06e43138b82845f012c0dc81bb02d6171c1d78de9045e1cac12e86d30da22e0a12ecbf316b908be0dc81bb02d6012c6f483b70e1a171c1d78b8116c61b543958b8c809b097c0df81b908e201320c6c04b037206ec0b583b70ba20f040c6870d1bd2192c5af8b7f0da62e1a0c6c1b9037605ac0258dd9075e06341178711052a097c6238b73146a377412e86530df618ec37b885910b6184c90087531ba65254213429583720a546238b40852b08bc0c681b90b8e06fc1db85d107820ebc325872d16be2dcc329825d0df61bdc3098295091108be0c6804b037206ec0b585c7037e0edc2e883c114d21bcc32586130df62d7c5b98489045e2d0414ac0c3045a017c12c8b36845f374c6ec81bf037602fc11784410892308c6168dd0845f109c9248812831b012c0dc81bb02d60edc2e883c1075e11c4117825d14d2192c6ee861316fe2e2431c8dd31682108c13f818d16d509762e883c10c9606e41db8919189a))) (q (ReplayFast.packedGroup 6 0x203c9664131a02e17bc80d83b1147a3eec759813102422a4a435c555261212f41fd8aac897312e4435900f14720b1481093dd0892202452987f290d712e451c82cd10d6297442d83d490d70b3452e82cd07aa0f4c1fd83f709fe12ec414878310d603fc008821f287112e651c83c90972409c2f7902d076228f475c8fc109f604c409082c51525297e1638a40897328e416684b914bb202435ac7c30fd2290225cc0630baa0f541e9844107f6091c21d854108f612e43e0886f039e199c10186b503fa5124307486b8f060b3407f886b02423ad2529c7e9147d29469958668949b155419a9222949715542144a478f821f9c520c1cf147f080ca1282b2947328e47ee8fdf079213ec7f28fe1089249ec27f8a26947b239420b82ef043e11ec0fe81ff289216f43074a399fbe3f941e484fb0baa018c7f185ef1fce0ec47d98a2709fe04e493d93890882008421d8eab07e24f0a51ac21f00b5289e7d983f711ca104c755813302420b2454947a98f520f5224bc49709d6288e5028ff4943717cc8144a058be2409a24bca1b092e17c47f68ff108924f744018809102e28147da4a1b892e3fcc806901f27ba20247df80290ea1125e24b8a17144617c450d4a25824203f250dd0271b0e17cc8148515143623942208eb7040e514a511cff51fe635c42eb85ef1fee14547f88a1b0882118c1ea880510860b1c33386690d6a1bf43558ff90e46305a50dc51500c6175c2ea82470876174c2af847b02ba1b043558a850d5d285e5088fd8892f125c50885f11f7e17c443f9026942b17c480b4a118be23f8a24bcfd91fe6125c504c5ef1fed125e7da8fef1fea0f2424b8ab309e9125e7f88a0911ca3ab42eb82cd02422a4c24b8131063a1aba504c4ff097620a48fc886b07a9281e3a8883110d928163a88427004211c41778eac940715542154a0189d6362a4fdc4eb205918462ec861093f311c417749f78ad2174c314843e912b202444a49f1a76e07d411848e5882e0fda44dc55524112256a1a83d290ff00a49eb8877858e303a435c2cd0f7220fc966861d2829219e207815c90bb210c3df485b9f7211247de4859866e2fea42bc335108b4f5c906483d85be1aca41bc2df0d5d20d619a920c8e371f9c2a088070e3610f2416c5750095205619c85572445203e12190148fb713ac80c47ad854209e238bc43b087e11042a087168f5315043bc47a588761dee531843e8ef3110421e475b82024b343a1c173046e027239fc82d09791c1e0da8c36888b1cc442b42958e6e0a521c4c1b508890d560db835485bb06d416e433f80c20cfa183c30707111a260da86888dff018c60f457b880e1ea22a1c4a10af5049e14c8126851b0a342a146df83822f6a2b0c35f0ac1156e008855a8d5317a49d1444d8a561132352c58d16511a862958ab88d3b019c5c5467780c62f4a2ddc5a30b75174e30985d28ceb179c39f43c38c260f0a339c58d101d19b61cb8bfe81270dc4049464380ce2e62320c39f17a918ee1cf8ab6842b1cbc10a45bd8a6216f223bc32b08ed185e29e94428b97015c2dcc3270269161e16281ce8af71724251855d87d60fa42f484f88a9f0eb41dd82f6824f127c06b877f024d150e318864489b70eec1da82d287130e24290810d0d3207a424cc12f05e21fac3c7444d862e1ae2222c52b062e4c621d3c3c1075e09fa1bec6570bc10d5614c849f0e850a5624f886b1c39097669a8d330e2634b2123c0630879075e36f935882af195428a84d6824f0a6432140d1a7221f4a026c06f160d012e2e881bb052a06fc0688237037205ac0258dd90486371c00b809500c6017c2e38127091206ec0688237052a06fc0dc816b009637641218dc7002e02540318dd3013e110421388150ee2017c6b5824700da01340ab81bd149628e44fe89e90b2e0df4116858102f61e9405a8cc902060662093c1b9037605ac025829501a208dc0df8dd90486371c00b809500be35ac0318dd308e63772068c29500da01340ab81b9037605ac0258dd91a0206fc0d783b7078206f4068825503ae11045d180631ba6111422684491ba217b412e8a0313da28f41a9837d06aa05ec52587a524b6167c66487f703322bac0938d1684bb012c0dc81bb02d60a541db83c101a209540eb84411746018c6e984231bb21134222806d009a055c68081bf037a0d544fe89e904ba28e21aac3b70782034412a81d7052a11045d1806300be171c2e8848884bb0df42cb835302f621143d28cc9024a06620ebc3b70782034412a8295009a012c0dc81bb02d606fc0eb8a37148e2e8c4fd80630932374a0ebc3b7009a012c0dc81bb02d606fc0eb870d1bd20d5412e83a70da61b3c52043a7947e1b5452e4355809606e40dd816b1bd201340df83371479075e06883b7078209541aa83a709b607042e383af0c26075c39644db86aa034414a8081037206ec0b5804b1ba610a440e87530462377412f81bf03720f640618d6a874f013402581b9037605ac0df83b70ba20f045348a530c96377430984db14a10d560268355074d136e3ed8dd2874f06fc0dd89f9037a279411987d3241603cc15a435582ae165c366829500da013402581b9037605ac0df81bd06fa0d544ed858106a60e9c0bd435582ae165c36680d1052a0edc1e0825500da013402581b9037605ac1aa8dd30c2629a426d858106a6) (q (ReplayFast.packedGroup 6 0x335e26f85d519ae33963e08bc699c717c47ec4c61804a3182670c5f12151337e2f790ac99bb0b1c66cc7c126a1335e0048807105e1ea266ac13b01e1334e700877b1fc533462f18e050baa00243bd8a3d1fca3bc41378c0398064f7a667c2431781332e1218cca999b178c8b14ccb804a49c2663c6af19870e645224cc1882632fe28783f6882b143c20a477b9552120c3bd4cbd89c212f265dc4eb0fb932e682580ef206132de1648a00996b03bc8344be18bca2f82659d19901de434a658d34b056132be4178bcc995b090c3f2c33517821f949064cab8c761be22dcc5e30b7132a62f385e320a1329e88780ef2145321e2f38c86994b179c2f190aa994741d407790368f2f11343cb812e87cb3d8c76e83e51fa1327e63580ef18d9326e19a94209907320c0778c9b0bd6438a64ed08101de40ea64dd11b193303bc8534c938bce324a64bc5e322b932564178a469927178c8934c918bc64232647c5e323450f8626e83e0991b1f2c2df4c8b88b22a7e54f8c2899131db43e04c878bc64452642c2490465320e8d985eb223532062f185e7223d31f69c1807a98f7090419a8b8498f309048f54c778bc640fa63ac5e3210931c63dc858698df17947c44c6d8bc6438a635c5e323651fd614487f498d309049664c6788b21f72632c7830fbd318e2a0843c98c3175400487dd0ea2110441894010879317e163833516fb09045be4c5da3e6300262dc2c7148d31662f190e898af20243d4c7a9177931563dc81ca98a31dc40594c4f84be21f2609c14b0f421f9a3bcc5d50012052c0a285410ef2304a626c80918971f0c5e34c49866a0b2415a4c478e9a291a620c74d179930f62b786f6986f43dc8f5824322a130d616281d0986715bc21f48418df62102618c243185b0b148f54c238faa1f9c60fc7150469303e121926097e71f549a74be18bc6461a5edc33521992f5e19a8bd5858a2fea5e9c2c510b12f361628a46978f0b149a84bc1866a08ca5dbc3351763087c5d7c1ff26da07f25d4c11f02352e6608f80fe9723015c02a83fb0406316a5c6c2c901fd2e2e1268ffc9713090c9704b878ea22f8441884bc970700c407f4b8189be0f4a2dcc5e522e9037606e80050b712dfe27591b296eb155439f4b7384aa2d222dcc55b0b7201625b5c2cd09d603fc54fca9f07a92d8e0148b6296cb09ac1184b6384d6505a3adc00500120b343ad4b5f8df61bba5acc39b03512d5e26f87178012175438b4b55a6aa200a5a6c52d09ed2d269608094968f16942bb4b45a41a1f7c3f187b923ba073c8eb82348c1f0bbc10f81fd03fe16f43074b4383a21f045a0c807105e2cf69f983d29573048455c4b3b961e3fda574c06315d12ce62f985f120512cde22493b2965f03942444b2d854e0ab404c4b29887e168c2ba4b259fea13747f74b1389022b92588c09526620272587c5ef1fe52c360028b0b882e016a126c07d04992bf612191ea95d706ec0df809495b314b427e4abf86c60b52420c1d10c4a21043de4497a43612ea126c497049a04c208ac3350fd21d4408a82b694034f5c15a49fba85208ca3edc335048649fc16f8d42849b0f2450084d90bae1f6c55f8a53160a27ec1fb83f917f2239426784d3049a03ac2d28009000a0b0c04b49fb87921f6c55f8ad915d60b144fd84d90a222bf4585943f0bde407c42c902a96171f6c26c85d709aa27ec2f78577201a02bc80f4afd87921f6c55f8ad9058a27ec0778afd0bde407c583c33517f52c161d683bb043251da2fdc5d70bf52bf62758fd48bf707fc10082190bf609fc57dc39d0d592bb6121924e95d71f6c50085d500c6294c1288ae995ca10ec23d815c95cb118c0ae42518902094256fc201266a07f256dc21f03fd2b662758fe48fb7137c3ed4acf871a2b3a56ac5d715a9105620a83f695af0d9c9604ad58a162acc2694621887e2f9c3104ad3a4ea0d04567c38f04012b1e159810d01fd2b0e2e084fc9577309c5a3810715192ade6188b49020e2a3a54ac5a9034d298e5318b4d020a2a52542c3351f61298e089810d14e5289e0998a9290b70e6c0d6460f87e2298c3074131892e04c41e48a27157e216c40487c30fd2294c5428587040607f40ff82c503a22aec55b8bf908d12ade52993bf156d2aee11b81fd14a62afc2eb8ac307f223945fc8abb013e2b1614f80ea9577093455d4ac394a607fc9df81fd156f0e5417d83bb0c1e0fd42078ab68c1f0fc49af860e950b0f242eb85d5150a118c27e8ab707f210b42674ab78a2205746c78d8b2716359a542c063087612045614a538a1628e620983f690b70f2455f83d507a611041fd83f707ea14442858ac310b62b141768a3920424f748074a3987f60b345508a5314722a1433480ff00062adc08f803d146a3ad2562d02327ba4042542c2cd0bb22a845298a39150a19a407f800f156e00f40088eb4958711ec0ae8d8f0bde361a560c365013d2afe2eb851507ee0fe45fc85f908261abc35582f50b6229142448569157713f42674a27944e3f9c2f78fe2944f3f941e4851507ee289c20984fc95731e2407f4ab78566493c3f3861d27c12a860e78bd70f7d2a160048005147204043a1924e94d30e743954a638542183a440c75d1101294e43887e9056528e63c3933a89731c443564131892e12e451c9019079213ec1668131201240549ee88090f86) (ReplayFast.packedGroup 6 0x8047ec4cd19896354a30ecbd702620cd465484eb0592187264cc74f2469187615a87e70fbe1f8c403883f23ba0f54334861d1781320e19a8c1e9903007c75f4c59865a0ada44ac0270ea11c5e174933c84e309c405b460f8be243a22b0c5f122390b9e19a82b185d24f62098c13105d200a417387170e9a1f9c99982b102620ba4014874d0fce4ccc2f382e70e2e2cdc6408c590faa0cd491a91d5222634447f142b1a782320a098c5e705ce04c487c813105ce324c2f3856101de0b9c2eb865b09d60b2403e82b1056a0acc19a82df05da07fc856851507ee181435742b181de1f9c3f487870e9a225407f84c3020604245a5866d184904c62f381310ac203bc173844926fe132428a82b1213e43fc17e833505da02bc04792d122010ac617385e7026236d4224937f166e0ac42f1860f1de1322e28a937e856313ac9ee88090f121dd2098c2b10ac20b9c2f381311fb2344487a413185ce326409885d500121dec7f0413181de0b9c2ea80090ef63f1c669833519a203bc7e3865b09d60b2403e8c8b02623d0264cc2e7190e0b9c38b8ca7066a0b2415a8baf043e1f9c97f8ee88563158407782e7004a179c158909f066a43ec58fc74d04de477a421c02502451de60c480250e961e343a687e70faa0cd411a818104be080416f8b1f022d0ac601282e70e2e175c9f1874d0e8e20243f3879d0562329c0c4833523fe052c88b85410a2a0fdc26783fb09b20f4a158c02505ce1d1c3ce874d0fce4f8c40482b11932062419a8842856300943a3879d0e9a1f9c3ea93e3101231640c483350ef208d4a1d82b098b303bc17381231949210e3bc82b4824b01c457c4123859213ac3ee874b0ea211443c2920b1086202407f82b30cce0f4c091812502420bb4342c6b90d0a100a3bac7e91ac9158638b856119b2179c173871718b2196c88d82e70e2e36d43ba4dc188e24bd26dac021166d1dd66818eea8ac30b9c38b85610bce443c6888fde8ac3179c62c802505ce1c5c2ea80091bf6443c3d2911d08e209bc2b090a503120cd43ba456184de009409d84eb05924f8c3a6874b1a0e1f7443887d50f0a19a411a8101066e158266cc2e70bce43da62cc71705ce32025c5cda7181d21fe16684eb10fd2d160908db527492a7e121823090ff112c54f480f8b9e47ec9ee43e58482112c9da87c10faa3172173cc5905ce33641738c59101e1c5c42b8025004221fc1f28b8a90ff45441f2c2c716890b9e62c887f18b2203c1738dc101de42dc0108025058e291c3c3880709d6040407f83d50212110492b823700ea0f926e0c80f0e2e454462c82e7101e0b1c38b8a470f0e201c275810101fe0f546ab810908821f7c92b87b900ea1d6c7cd4a5f8f861fa452f42e7858e1d3400091eb0f821f9c4378783039e0ad4159938b051e0d4417384eb01fe19a4333873305b933660148856968b0cd45a24b8b9fe2386c77e88e505de142c6c6480f98b2376c62c880f01de32b46e0865b058e336497f8b8b1b4e3b6468190b2971734447e48a3d1d512dae002914509d603fc1e9811f02420fec51a8f14901f31641638cd9101e369c1638717228a2f1c2758bcd04863714938480f98b23704163865b038a1c5c1e48d111716203c22c925723d604245b54c37838a0b1c6238c369bc7048407f4b8b97163d226efc5ef2339376e1748dc98486495a6e2c7870f7e482c6ab4dc1858e009457e4dad84de2d4a62ccc591b5a0ba4014874d0fce0b146dcc335056136b66d68c971b6231626dac78501fd36c619a82c518e30ad45d787df040631c26d6cbd718b1369e22493b49b2b145460b4d9184de08d2658ccb10b0d3636243847f02b9327e28b848707f1316664f8d8d0be231626c6cc9f01de1c5c2f885e32371305e1fc8bf90bae305a6c5c7c10b0d305e2408c16993f327c6c585e32175362e38b80ef0bc6455264fc7172736327a6c4c4492425360e1fd93089aff16bc0624c1398260ada6b9cce91799172e2e580589ad30eb412a4b5596aa0f526b2c2c91aad357e2aa8d5e9ac315543a88d5f9062207498b886c9ab717c487047178e2e137c67587890fd21d446ab82c50592324a6abc0ff02120aca6a9c4df19d535362b7843c9a9323942f1860e9a8b178c8104d3f89ba33b269dd1131a6f17c487a4d338be2434a63ec24b18f934be0108eaa98fb11640ba8c7d07a934ae0128d2389be33b25f9c74d17e534462ea80090ef5342e22483cc98c311246304d098486341a574cb130aca2ba2683c0251a0b09bca0b4d038c1e2392680c02527391c5e9c2871699fb01441fa4cfb829633e608982b699ef1e7c0a54cf1a612008420b8f0099cf105c9844c6194964c2440983fb27512b1e93d83d510121e243f48ac68e2f179c38b4b13887e2c4c21e4b57872a09e2411c18925151c5e5ab84dd0bae1754164871719d2302c3f3886f05660ad4a0a82df05da0ba419686fb0dfa337487a91191bee445c2fd86f1198211fc9644717896a0f2432d84fb00fa0b2426e871719d211ec24187e710de0acca0a82df05d2208c66e8c611fb1208e10081ff288a512410c83a904aa208a5abc5e716ad1dee321877a96af2d5c6738c8699db1d44675c83110122cf2673c4df19cd33a626f8b4099cf0b141218bc725c21f043c3882f19af03fc08684ba96af2d5c66b84830bc63f94630c4df18c1)))) (q (q (ReplayFast.packedGroup 6 0x13fc08b83f707f2166c1fd8483273a0f4c4a7901708a211542728209041648d40c993248d7f1afc661c031000a2fde40791528d7f00148cc93451e46112435f48438996048c5fb8031000a17c466a93451986203c77d884322b20cdc6964d958bde455a696d2ff0faa1f9c5ca48438012184c2b78891087e455424188431fdd308e97f8c229a031af40f285030cf92fde01880050be22fdc2249345101e4f6c77d4cc39baa2a7485a4cb989ee1a02653c40f0c952fde7248a9d2289048e265911d099600c40028bf7221e329c77585f121ee003401092ff02461f543f3911f0bde448459386132246307e19b8c1e994f2a8c60cc5f121ed2fde2658031000a11242f890f715464f6c7754aa3882e3062543c4770c19203e10b8a9d03fe078c0f0836b075e17441de82d7281a063417d46bf80464eca265c0ef0062003400284cb0d7e0df4407903d215237748769345153a3b7c85c81210be643ac28a8cc107f204cc0478483066e3f4c13e8269150d203e018800509961afc407904f1b662a74128905f0be6425428a8cc117f20572407c6bf09960014018880f15464d1465385f3286e0034018837d22ce3bfc19c8bf723fd329e006803106fa001474291cf1e6a2a7419c916505d20adc5fbd2ff0fcd2a8e407800d00620df4896912f067247fc2f987e721f62ebc97f93cc901f003401880050caa14542f083f707f20fec2418435099e13641e98803101247743f493e319de3f8a35fc4cb0d7e1e5426586bf101e001401880ef215237748758a9d10eb17cc85c480f8a2a03bc4728edf1b6a32ca35fc4cb0d7e203c43a8031000a36cc84a8a9d0be6417a43ac6bf0996413a407c6bf0996203c83c46bf89962a8c43a8031000a4d1435f85f317ee11249d980211dfe34b454e4bf7a292394454e48759546132c43a9113015e44b243ad12f222621d48964aa38996203c5518515101e239478c80211b292a8e265911290eb11242ac833908521e6643a91fe8d7f00149a291a91b6a3cd2265c6bf099603bc01880050f3232e46cb8a9d1be91e6601880ef15461e625dac337217d1e6600285ef0be237943cc8a9d21792a8e006803106fa03bc00286550a2a17841fb83f9011e0fec24184350096133c26c83d3101217c45518a9d27c63f22551d3e31f8d1de624182ee899700c435f8ca70ef2132c2f780051b7a2a742f89062899717bc00280310be200341be82510e4e03bc04780091546176c26584cd07ee0fe421e804b07f6120c2208a9d1a023fda551c00d06fa17845da8005268a03bc047804b17ee2a748b68f0319860ce40908aa30e9a18d48ef4a9da7d2085c0f18a9d03c11de619a85ef0be2414c87f8779175e3f9c101821f09063bcc1fa802107f64b4a52cc2c914b12ed621a8bb4994f003401880050caa14542f083f707f20fec2418435099e13641e98803101247743f48cef08b91afe35f8031000a00241e48ca71b82322c6548dea9beb17c48194deb81de379e2f885ef2179322e2248c8a9b831afc6538449191617bc3cc4ca781de00c400280090792329c2f88ca921651afe35f8031000a00241e48dc108924ecc40785ef1952330a6edc14b021e0ada6e0c031000a00241e48dc10be232a482c40479636011a6e2c5ef22993706018800500120f246548005268a35946cac031000a1d2c3a6920b0faa33ba6b2c02100523be2654c2171951330e0028cc320c6008c9a28ece998700140108029268a3c0a41bc6af0d56330c1fc46bf8bde17c46b286bf2092445c32a851511ca3ba40108335106d1afe07780310d7d20de091874b222a482c35e8837056d359687a880f21fd1afe22493b30d7e203c0108ef31837105c60d4d1180424f7c3a591dd266d33661c9872c929f00844a74ca983c607841b581ff03fa2c6c14d8259072a2eac1274c77a28a31d62e784491b8130f6239842695d3184c5744c37903a10a2407c449101d2fce82082e921790df6309837c89df13bc16d4a3d88e636b2407c13b101e4dfa43dd0d701de4672407c51501e11e6689080ef21591afe0788c8b20a513be27786bf099e1b9c33d461da3aa00a43a7444d804e319a1c4c55508922d521a9c7c31aa505e683c85f120b104c60138bf28063113416281791aa61fa415a82b306f21f0c2c381d1051e137c3c480ff02020d4c674886f02622f1c6488ced0cce00c439a838882f305e40988c9d0f321134275861d189a4f7230ec44d0f32196c16281790262328c68887950be217bc30e80ef1f76416c61b8a3d003e3b1a30ec8590c391e660bc813118ea03bc63b461da086365c81c8d9520811136098844d0bce4132226c79909be302c238880f0c3a1e641648ce910de505437e8d530fd24ccc15a8379065a137c333878901fe0c5c37d84b50262175c2ea80f110f61a442f887ed089921ee83c8c3d212d20861ce8a448f3305e409885e719711e5681e80ef2105100e19a8555256213fc1fc847110f650ec917417982f204c419a879509d60b2415a87e70fbe1e1c4038033107e03fc1ea83d30cce110c295831708061e64097461d826232a222ec3350ea6475466941798c3a04c419a879509d60b2415a87e70fbe1e1c4038033107e30a407f810107a60f5433381790a52125422e47958c3a04c4648445d862e04bc22e88210f29334e3a987e9046a0adc12f826f05be) (q (ReplayFast.packedGroup 6 0x39e64078ca9129f253c091803108aa335677e85f11e55253e26f8031000a04844a793a504061e1466a81e2929f00849d2800124421d8c25d93f1129d39d62f88f429ce3158487b4e6f8be23c8a736c189029539a63f48cea9ccf00a40128ff09ccb00c460d42b180520ac2173c02905cd320e3f387d51905398e19c855719f700849ef874b25b21e749058cfa9cc313746754e5d88960f3272cc75125b2207498b4b3d89ba2cf2698c5db1c0636d427f8d309cab0cdc9ec4e538c721b72654c031079200140048ca89ca313ac8cd4e4f8246392e8d885f122a1203e40781232101390e1628d530f861fa42c382b303da1d42407ce43101d391e35e88369c87048c1628d530f861fa435a8587056607bc82e4e418be246c271ec5f121d938b62f891a09b0707cc15b4aad9b062ab264cc027066e3262407c80f0246379e2f8908a9b8b007c6914aad89ba2ab41f0482d875e0edc1a2882c9b2b15548a74ccb85922052659c4df10e737542a9847110e5203e0918031000a4134407905c9947080c2c34c77a58a1ada63ad2ff181d31362d6872a9897312c2f885f32351312e6e2914895db17cc2f891ba958f36548a949f19012207463a44ef8be246aa0afc5f12331048e0af8bd70245057e277815f01de2b1c0918c4b101227c443a4ac782460b142778031001a057c35a80ef06fa20244f88ac7058a090c42c92e105da43c24f8c031001a145432a83f907ee17841fd843510f7501c1e948759bce21d487544ef90f6048c16289f101de328c2778aed17e70bb45f944ef824627c462684ee958f40f42f7904090f7328c4f88123058a1ad440484ef096a090c5c592e105da21ea277c0ef0062003428a865507f20fdc5fc85e107f60f4c1e884d909d6112426790d51ba616942bb865509dd057e0918e4113e200c4006815f18ee2a9c7218ac7171131de1628c770be221648ac415f93e2048c1628e410012057c5b58cb30bde332c42c901b2382184c3bd4cb3a376090c9c74b6b8f2a17bc843415f82460b1435a880913e23904018800d154e03c45b5815f1965219e1fa83f90a5e145c4334cb39996216480e415f8012190c2418c9f07ea0fe41fd852f07a2110421c815f02ba12c434e4c7790b246f25b5c85921112b1e17482ed22ad27c656389f11966048c1628ca30062090c5e392e10be21eec3e082df05da45143b28787100e07fc8ce8203043e2dac78a919b129e0fec71649f1958e048c71e8c4b103a20244f88c769c7b2e2c0914ac7958e328a669ccd3164d2b1e26f8123058a38f4563844108b211246a982c5000a00243c487c30fd204040e882b302e608dc174809d1ef1390e3ca85f120b5328e7208ca302462f1c6d387c09c8333440914e3d9ae6048a71cc5f1228938d624183f89c5300940c48e290e9538c62f891cc93e3090c22489f1276538b660583f499ef00940c48cf70e95380e2ed86bd253e1b8433e4cd38bb6302c35e83f1198f331c355484185722102605c6bd045e1834155935e8ecf19ec1b782d28b8b17bc87f41238b8a334c70187670246137c6a98c0b208a120c9f18a169c531e3408e4e278bde3f9a669ce030ece048c6f58d531c4e1714018800d0bde38a45538e2d27c63fa419b8cd29c5b1d4c0028fb304de1d445518235003e0cdc77a4e299fce4f8c8294e27a7ca413a701c7670b8a380c0914e2584de307270bc01f163d380e6a98dd50906380c0028e17268a4f8c7568e1d80421d4270bc005268a3ed49a38ec09c1b170c25485750871380e0188005153a4fa41d783c10c8609fa3b3c1230b8a380c9c28031000a00241e48ca90ece416224bc507092e47fa3b3d3850ecd2a1e26f8a868ecf38248a484df1a161d9a704c0311c0d1d9e01887671c0f001440747679baa137c01880051aa61d9c3c485ef229a115477c812101fe0ae416481e32296080c11086bd129e4d7ca2e4e039c06048c26f8d0b2225380e701812309be342c8244e038246137c685812309be171425a8031000a0f2487a8d530f1217bc88b8aa319823ba409080ff05720b2488a8e018c9a32e635e8cb897b34c8c2a98bd89bff19346da4dfd8c0a1aaa6e0c5ef222d171609185c51b8217c46f58df91f7d37ee2f990949bf3009c6914deb890637526f2c75d1145375626f8c0a9b83330c0914db58d7a1a02696c4dd1445171609185c5270a210e2f890788b8b1714091884300520b3a677c12119ab0ae407f4cc38052348a421c84317ef0ba45f4cd530fd24cca421c5f30be2137c6058031000a0ba46a987670fd20acc15c81e303ca080c15191a723524d7c22a822f1e320fec4a746bf8c9a1af435545c58be2413c2f886bf0246137c2e290a91816120c7f182e917d2210c8974be989be00c400680090c2615bc2f0843d0c9e11048958a8785922b1a35fc5f1209e00a42f886bf0245210e1348be88d7f137ca0891128b8b048c35f85f109be002460584831fc6009c44a87dd106211045de8ab50a82171489746bf8246137c1c484cb8be2444a22ac225082e2a1c586420997ee4472091c2090246132c66a879488a31f5491a42098be2048c2658031000a0824825420b8faa1f9c6774209901e416a0c9c5ef22ae39bc54e41238996048c4218cc30996210c09186bf000a4d14791812105d2398c733802928061d340008745268620243ea87632522) (ReplayFast.packedGroup 6 0xf845ba882910621e0c3ba47179ac217ee0148cf088bb117425cc403021111760848aad08ba137c25c445d89be117225cc5e309722dd4014802119ce3c1222ec555097a2dd4415883100521e743f491d522d508960148716821304242fd8815044a11742f385e31a06321c7748ccd89ba0084676445d844a194ca49881508ba2c9465c8ee9066a008497f87510fce20c469882b499731af49f482170cea063436cc40f2891117660d833526e64454888911309ba33ac08a875108ba11640108f6923ce3ba2112c815044a179c36c47a384d2388a36ccc8721ea0ba43438504844b205432984b5044a1b643d18d52844b137467587e9066a0b9c3a882b521ea359415c82250026078a41ac2e90a09205640a8a5f1972178c41a4cb9902a297c1d88cc10ca6524c41a86bd164a32e426c8cdf0dc21b9c38486e90d561ab4025851705ea057404d8649081e08ba65ccceb0fb61d440108f16964b0bbc20b8c0a906b1f6c8d14815902a178c36c84dd1cd220d240ac653096a205467584d909ba1b646da82b905ce2c1c8a348158fd21e8c41a86d88f471fa466083c9066a0ad415c8cb88db30b9c8a545fb8c261b643d191d90bf60b7c6a987e927811e8e36c87a30bc6179c30991d9102a13745924c638be23dba3d1c6d90bc6184c8ec8c630f4633aa631d3e30ea200a47338cad1fe91e8e26e82e71fea45746848ccc8db3184c329927d29261b643d184df1c111e8e309927d0ef6002c32994930f4613646da82b9066a2c1c15a8e6727ad1e8e3098ceb0f461fa419a81150ea211046318dda8db3070436c881509ba3826309877b03822c9667582e708ba43ea40ad0fd0be244aa36cc13b0c261dec704800b096a1b6426e827d05ce458c592818904de242236cc61319d61b6440a477b80161dea40ad3e30c260b9c08a844123751c6e2d586b2822b0f54449811510111b6619a82c724461c6c90644b98d7a193419c8557156a205441588310572221c3f48b6d056e1bec16f84b90db133566ed87508213042466a91ab1aa64f8c3a8902b0042120c1778f3699ab042466a84df1d01335619c855723ca452417482b719aa1f9a8f2c4df10470ce42ab8ab510621fa415b82e910463fcc24182ef19f63bfa411c3390aae208a084c4df0211393e27f930b1b5930760e19254821347940844a7589063fe2084cc1d027612ec41887e927c6393c8098c9f198247c42c583b1035204d404783350ea20adc084810f14e947c67278c1d0be2453a727ce4f097620a48fc83d307f620c49f18c1d0be2476c7fc4c1d8aae0ce455a882b23ba221c60e51e5822a33aa8f0c5f12201477e1fd8ab0a3b7120c1fa51d980ce1dea727ce4f0975475619c8dda96db19345b651bb95523fd26a6c6131a9930ce3098c329a630ae469851278e9a303a874d1dd24162e52543c1b3036a03f2344c52d0d5d162e17a82770401141626f82c919422a1c99985050fce1f7c3c38807107e040407f83d30cce162c24a86888daf1cc439986d6a07f1af46da8cb90a6a17241178f278c1a391e155864a99bf193435e867a973f0bb45cf4c1d8dba18d460e4c1b896a064a5e6ccdf215121ce26e887296d70aa40754ac78c9a391a39ed29b18391156012874c8327064c22a873d15d908260118f208327115439e8ac7032608240188c1b179a115439e8b6b0bde4bfc7914b6ba5fe3c9a104c19308aa1cf46d88b6a8327115439e8031000a08242f79121000a064a749c269202d334e2f9903e88ab334c22a873d1c8617cc749508d873e1cb2828c339056140fe2f8912ca01f17bc8b34fd5a612105c7814d579aae44a2754c50705da1d2c96c878d241604740a191fe9ccb17bc89a4d578bde4492669c4550e7a334c73284df024643e41628d530f121fa46ab87509ccb3aa46b982ed02463994a188eec9d5335cc749c12322513a466118ef29d1b0cdc745c025163d3a2619b8e87804a4f5c8ff4cd388aa1cf46694e85824643e2669ccd31ae6413c741c5ef20a53a0655a8e4f905e320a52fc4dd14be33aa725d289244d382635881a709020fe262bc83118ad0ee60c483b8929f0cdc8ff48678042048408d445590ce253c22a4dd588963df222ac8670e7a354c0188cd30be617c422a94031e69334e9b8906297ef46942f791a090cf1cf44334aa38ae6012a433c031101f0014a1b475b842e07823a1c2fb28351cf63a1873d1c9d1d0e40787430e7a38240068031154e048c0028e5f22360b145e687871546219c7908cd3024246cc27580fe8e7b1cf43a1880f001a00c455381231baa354c2418cd327c6288c5fb8ff08e7b35cc00680310e862a9c0918e091cca1cf477647438eb61d0c091919699530b146384c23866e308a3a1c75b0246392c0918ca90eb6446c162880f006200140048aa31e42008409093a518f247ac9d987851f3611043a180fa98e30cdc6384ca98eb632a47274e7f866e0ac273cc2e9058a0acc3f48d5299ab20bc5de473d9982137c40781230792048439e84fb00fa289c661c2c50592449a513c02d0242289a39eccc109be00c41e4864d0d7a32e441b82b909fe03fc39e84ba8eb7203c73c8e7f024639f466a8cc30be2137c0918031228e43e41778417079a354c605844108961e243e1915d0eb63df2661c1231986456a73fc1231ae639947768e7d8042348a73dcc6501fd))) (q (ReplayFast.packedGroup 6 0x2e9a954c57325514aee115860a9c7711cc71d52b98b8e15dc5914aa3843e015251fc3411545072651f81c8a56f009c0128d9a88bb008c22e4e19876e0f040408258899b34f46a083a7866a33da048c1690681020695883a701020f245d592b7012208dc2668e1896472c8c02544cd8382133269acd3525fe370a70cc1c12572003c60d8e19026235ea95cc1bf03720f041d78ba4874f02041e48bab0c860e9a959c3b7075e4b3c1a043a7874e4aca266c00f006213342f052b7876e0ebc2198613256b0d0c02552b3a7d24ac61db83c104a94ab62a0832d00954aae6d983d91acd4aa62e685c703720edc2e883af00960cfc1a044cd876e0ebc07784cd254f0d040254b91837e06f45c84c7f905e480463f47ed8fda1ae2951c32702714a562f2860ca51b16ac28c528b8f06378a944d28102694a1e0ff829d04014a06299853909a549de15480ec825b179c096489f80c2018c2bb459d8b3a1cc414c862d25291916322889f0e3d49d62d983f8a4e34994938800ea4e7070c17b5271919208b4465526591a2003a931c2a504a5498629e83f6a4b717b40f05259921e003a929c36706812fae0438beaa40712cc901524b86da0b4a8a7c0270e9939ee1c3819a99f333e496c4ccb89c20b2473d93329577138466544ef89de453a531ca6315752176912885d0ccd2f7e5ef84bca4933f3c80485592039490e9219245a48a15542ab9178a48b460c2ac916ea487433486185532181490692090af214a154c8515241a51a15642ab910ea47b44bc854855922252a6e00d8a9aa477459c85c8559229136566ca9159216a15648a24d959b2a155c2a990b29b2b365485f5235885a15da914d0b90312417a90ed21b2272138489f521b89d6137c8aa52198a32485629783f4a4270d3c908c30d0fe1480e15680e8a3f7194427884d2a3ef14b431051f58a5a168c0ae51f38956181a8f8c5d90946479e2528606a3cb112c21451d58c1a46ee30382ab2549468e18c831f0cf940fe0478343072205a2816c36305a53f562d686f89e3716ac2444f178bb20c84192860c9d770fb4754c52d02b93a062078e79a80a181a734c46507d5398e134826f22a5388e4b289390c3225a270dc1c3001d33d692f8cf483f30b7c0fc4e0d848204c2704c4dd18ad32ae2418c328a0b0ba42f985051956184c2ed85d5096a17c42f983c9044a0ac415c8337239a40fc8e74e0384d204c40fc82370406077a655c2e9195617cc2824cab9956070417480291c0609a409882250e9a08dc15c87c703f2080c1e34cab9cf232ac30985f11cfe44ba655ce79010a306c8ec81e71955380e2f985f123b2380a666c2e900523332701d027164e40a2383c3830e0d11162cc8444964b178c5924db589463832589c06316250a560db829486ab1cdc1aa4a29838628a265accb5206927de30989f696db178c5b64cdf8bc6337a146c49105190c5600a83148d5319443544d4d80d23532619c069186534c664c912e99570ba42f985f1142e44b48548269193234a4897832d0ade01a43298cab02e133ee1628aa099e317c475b4ccd8e8a08943e2826903f2071c0984c618bde3aea60ec32305a92e7e2f18e02955b0cb40c3817095530bf44aa4a9d8a8205c253ac5f11e9929c62ee91d8940f137c62b486b858a089241ac2691a51208e0e08a70902b0d941a0477b882e18323bac4af28191c5e19a82b50fc647745e0421b9a92205208ac5e71539042626f84ba810b045408484b504361dd42f18815010a1c5c20185ef1e31021625a85e3102a141c17686a71c52306c1e486db010a1c5c75e4775843604540848c1b096a0f246818775010a1c5c17685071942100c78d47758a0e0bb471487170eea3ae210dc115021212d410d85e30ef6205441180211ac2469419a87db26e6445a40ac2ef11ca105c10f85ab0c1a14c428c477b8436042408a8b05183612d41e486db0ef60214695902f1cc63aea10dcd2b022a042440a88350042208c10a821b1fce297c816483588061d4473091ac9047100c78e421b85de105c10f81fd15b602f41ca821b05f520560848115160a306c25a83c90ef602148168ccd1d75021671a8c1d00ce120c1fa840f082614642d185af08721a74042846e8ef70bbc10f81fd15b6120c9e746db83861b6a3bac4dd0ee91b6e30993928bf717c479a4115822a04242fd877b066a1b6c5cf85550bde45223bdc6db0a0e0bb471488150c264e4c3bd8b0e902b1b6c28382ed1c521a9c53a82ef1d52008478246db80523aa22fdc2e7066a17ec8a6855519f63f522fdc3350bf615042ab916d0c264e4c005877b087e3fdc2388dad22c917ee67b8cfb1fee1de478144b98be2473a22ed1ed26ed045622e84dd0972042443581150eea0b9c8a6411589ba1dd426e8613106a04542208aa91fee0094676445d8212117436d85fb1d511b6e28382ed1c521b6c38bc0211d511b6e1738f010ef23fd22fdc0290bf6452a25cc10909722ab462584dd02121b6c38b8775866a125a38bd1cf0be245b236dc4dd0212155c19c88230db6125c2f886fd22bd12e6084845d0a0e0bb435382e722d511761739168821312e408443e183fa07fc12f82df1c45042622e810907c21c5c6608c61004200a47338e1b1dfa363417747178d7a178c3298a0716ea13fc26c929f0d5e36d4392831905ed0f86084871709ba) (q (ReplayFast.packedGroup 6 0x6ec0de85410ae210a40778813103a1da43a9816502ce27fc001889f1ace34f40948241264e34545c883151b4504a6094875082cb4ae40df81b9065a059411a825f0dda030c6b346ed84de36ca2a6cdaf1b52359c2e385d107820ebc6d98d9b0912192c13f847304de336a0cbc1bf03764b7c57581971b4504a600f92e6805f196c1db802f077a0b5a092c1b9037601a49718168814706e40dd87b6805f196c2e681b903760f041d7802f0a9a04a46b380a30dda34f409281c509fa1e6c03880cf159a1cec052827915e51e6e2e684fd10b904966cc86ed1a7a028c2a6802f0cb617340dd84fd059a049442e46ed805e028c37684410a9a368c0df81bb00c6027c0ca8b67046e366468a82cd259a00cc3e046ed9b4636a42248dae81471534017865b0b9a174405184fd08d21e6a051c54d005e368c32d85cd037a13f442e879b07aa386440487c3014634f40318aeb032a00446cc8d15059a489401b8a928147153432d85cd005e13f442e81291ace06e40678751256e028c5fa873a82531534017865b0b9a1744094806d09fa1bb43cd864308d51e6e0dd81bd1872304458c46ed805e368c094844b13e9153601784eb1b4504a60178da31a7a017c0ca8d99059a190c09444c59c322baa0cac01725bd04a632d802f0b9a13f46d184eb10ba017c0df81bb037a2a4c05f92df013e005c00884411b32345401b87f2805f04a46b3802f1a7a006402f89e325622baa017c1291ace00bc26c81951b560b242a6804b0a8213144ff8d970dda1e6a4ffc1b9037627fa2a6c1291ace06542a68daa93fb06ec0258af50ad20ce46e149f58c8636a2094c2c902511fb66348241277904a60df81bd1462293c0ca8dab025234f44fe8d970e9a1f9c15a832d009615b419b8dc2825300b4527802f09b206546d581bf00024cf43a687830f7220fc3f38b8d056a04a4095832d06f2012c26089e31b3248943338b71006e1fb43498a3293c700640dd81bf0f0217b405f81e4805f00bc50c82c91ace1a6c68a89e3019e34f400c8b3e93c706fc0dd81bd13c603d44fa4a4f837e06f400f8a31862a345250cc02f032a36ac0dc81bb037a0b242a68a3101ea29cc50c8a8e946306ec57a86eda5ae0cd46cb454d8a9a0edc1d7800b0dda0d022a6c2c9065a0ad43ef87b92566006c00c8d9918d234f2017c1951b5606f442e854d1ace0b244bb8a9314620cb415a87e70e9a4acc01780151a2928c60dc8b4b03762be46178a19827a365c07789ff80ca059a2a6c54d1b5206f40df83151a2a007c4ff854117ba36ca4ffc04b065a32da2a6c1bf03761e042a68d3c8f6f15ac03481688a9b217406787b6832b196c2e684b509c213e40ca885d0f6e13840df81bb019e34f43c080190a9a365c4f5c0bf254121760df81bb037a28c44ff80f313d5153609d84b50b8e06fc0de8da90ae615545ba8a4f005e2aba0cac65b0b9a12d427c84e1037e06e40de82c9169628c45498a190a9a36640ca885d006e1ede34d8d148a9b138432d85cd096a13e40de82c9152628640df8a3103722d2c54d8b930c0a065462241978f0202fa0cac52b062e0b24270819710621fa43a89333056a00bc1bc812f0f6e06520cbc52b062e12ec25e85910a82065c02587b1065a1e4c15a812f0a9a1f9a973c73b256d2fd61668b4a979737446ba8cf71b4503f601c80fc80872eac0214b9789be2ac25b3c1bf0376004404b4a0388e6280a5adc4df0fb928ee3968bca945b06fc0dc8bf516b6029451d42ff837e06e40dd82ff145a2d9c5cb806f15dd2d9e05280a916cd4b962a08429085611c417f52e38ad615bc4f952df837e06ec5758081012d4b6e220939ca5a30edc1d7856900960d0496886eca5af0194376475b8bce1d6a969c0bf013d4b461db83af00d20d02705c32d27b10f8e1f184d49b8f0ef41db83c1075e382c19c8dc6a58b070c9ac52bf840e47ba3a1c743154e214262cd2d90e9a15043f38c5900954aa61628df2a50b122437a482d905a1d0a59fc40b25092b2e2a092a69443102c5c94a19837206ec57c8b4b027e04f491149fd837e06ec067817513e927ce3a181b903760edc1d78a3f068601a40b3482d8f22184c42847438b8e20b217fc1bf03720bfc3a189f300ea282c0588a1893e706fc0dc81bb13e602c44f74743837206ec03980a700e22af217fc25b00e22b2a12dc1bf0376288403a89fc817f096c3a18b3f0a2a0fe41fb92b10b8e174424493e9017e0bfa59fc25b256207044288b3f076e0f0412c8c2b0bda381a710d2b900ca2bc23a1c25b25620ef41d787429b7b04846924d9ba55636a25f7cd672686344a5d5c7650e892dee5bd8d7095e34ae43768a3e959706e40dd8af1014a2b2a12dc1bf03720edc1e083af04b2096c02f8ba484b7096c11b8d870262388259fc3b7078209640308baa947f171c1db83af068615c402548518b8e0edc1d78a3e8ddb06e40dd83b7075e1bb212dc25b07820ebc13d81bf03720edc12c885100be030a428c5f11ae1096e2e385d10142122412d83b707820fe428a885104b22a2e00485c700c24aa2428c5c70ba2028424483f505ff0edc1e0840b1756096212dc5d1281a0ebc2e3872d04de17440508489078209ec1de81b9037a0bfc12d8a8b167e2fbc0828dbd05d6366a12dc3bd075e0bfc0df81b908e6214472b825b17e12e9e0df81bb0012) (ReplayFast.packedGroup 6 0x51e1248d80828b06240a292ad028d126e0df81b90376126c564806f141d126e0df81b9037601d403989ee825b04b424d80bf0376189c726817508b2092457046278ea2207409d83b7075e2b2c8f2449b825a00bc0df81bb066a02fc04f8d4f0c4e126c69c46278276353c1db83af1596189a24dca3d1ab104b624d83350259126e0df81bb017e027c0178021005206f46a78d251c261cbc6fb82410bc2040c24d412d837e06ec05f809f005e0084014873b1a8e34742258165048237bc009812c8e7706fc39d813b03720edc1d7875b0186031412f8471159648ba3adc0bf00061d6c0df81bb017e027c01780210f36343468c844b048205923cdc003037e06f4551473b805e00946c0802f004a008468980291ae21cbc6b78b8b1aed1bb601080251a251ba63218d388dcf156467b46dd831235d224dc49b13bd189e0df81b90ea248dc40e825f085611c406445e1837e06e40dd8b33157a01c4505454d805e0094266c0b1246d059601781b9037a08cc5408b3302ca1f52264c1bf0376290c5e1806f162d126e0dd81bd14c201c45404445805e00941e1c74d0faa08d41378d58874705d40a3c0250312051a1a2cdcd067638aa0b2c1030e9904a62389238810333d43a3404d8b9a0ef41db83af068604a416b84fd009a05941e181bb037a02041a28de102ea2c241d18a64868b02041a243c3837638fc6e882c9010205d457a4165809a4ae409481bf0376059471f8d4b1ba2018c04f8ba3046e1f946f94165809a4ae409485cd09fa190c95c83b7077a0b5c01783af0686012c2a081bf0376065c031809f032a059411b83c325fe34d468b833709350f0e3e087d50786378433f8e8e87870b2427592cd1b8e30ba0cbc4cd1a71013609485cd09fa0edc1de82d7032e27cc1d783430096171c0dc81bb02ce049496b889f009a35746a583c31ac510ce26c8b54832f04a41db83af0686012c1de8005174e065c07784c905ae10cc018804b0a8200bc0dc81bd01022adc16482c51bc2357470292270f42082a219c3b7077a065c16b83af0686012c26480ef005e06e40de8e3f01020b2455b4197876e0ebc1a185cd077a13d416b84331c7e3914719833709c2065a219cc1b1cd639cc1e1c337068b13ac0cbc2c9185d04a61db83af06860ef41e0812913e628fc5d38197269a306c6a541978c86065c11b8193005e39146ba8337004a50820cbc3451c8a0cdc0cb4345983639cc19b83451cbd04a61db83af0686012c2e381b9037604a41e18167024a4b5c44f8433009b02fc017804b0a8201347228e5b1b26112c9f18c36809b06fc0dd8337088a35d46bb844b1766013451b4445866e00bc0258541035e00943a687470faa1f9c4458817046608d494e91ff056a1b7411d824504be09bc22292e5145a145472b4433805e34e46b18025066e00bc3a687d50fce0ac411a929d2876351a1e1c3b7075e0d0c95c83c3005e06fc0dd8081086635046e88063013e059411b89fb1a2d10ce0258541005e10cc67b86431b2510ce017804b037e06ec24d8237013e10cc11a825f0a9a1f9c94e82df05d208046a3454d8a8200bc0df81b90f4239b469c8067018510ce017804b0a8210ca24dc02f0096150433f84338faa1f4c3d0920b09350f0e1db83af068602041e18dd100da0edc1e08259068a37621e1c081009615041e18e450866065a24dcddb0e9910ce11b867f0faa1e8491343c3a57202040258541005e33dc03683b7078209641a286431b010d1622c82491765065e01781b9037a38dc1248d431662041453f412981de04a42f580311c6e37446f992a9160d04a60048af1076e0ebc1a1804b0992003432885e1086a0fe2040c335066e37a2017c081088204a45d38d3d032e00bc6db8081088204a4002849b1b5617a41f784d9174e34f41db83af01e20f0c25e854100960d0c6a683451b510f0e4188751149e359c32183c2825304a41e1cda9010211040df81bb017e027c69e8345889e36ba094c433025234f40408441005e36dc1de83b7075e153427880a3078628bc6cb83451b320b4c0ba82c513f915360178db7086604a469e8081037e06ec1db83af024a365c4168341066a22d403888f0886704a469e8081032f368c22c8dae82ef09a449c4129810211040df81bb00c62e8c5b3809f1b32345411b86431ace007c6164081825236a40bb8daf010234f412483b7078209643098db3075e171c39585d10c96065c21992b4832f2f243138bce82ef05dc6d940a381de028a0bbc1771ace09bc0cb44c5848208c20cbc0811a7a36bc0cb87d502b1065e0bb8d67005e36dc2f1874d003e4adc68a94931452194410d4177825227d20b2c011098a2d9a040c1291b5206ec0df878100c6065c3218d67002234546d183c1075e06f46d9827f04de05dc11b808104622a240b28aee82ef06ec0df878100c6065c3218d671b6609bc1e083af04fe004468a8da3032a36640de8daf048608c453e8add02cb1f5407980f5006504a60178db7037e06ec2e88421017e04a40b2809f0dda05dc234801915d6017c2a686e90dce012a376c00b000e2baa0bbc5d10f2211a20b2c17702ca4aaa0bbc165037e06e4376804b0a8210a45d0881d066a1d4c6cb823100ca05da376c1bf03720edc1d7832d068249ac0328b1c82cb34f41248dae82530edc1d792b508424ae42e381bf0372)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1340df831501921d143b28751103a02fc03d83c1075e012c2b6833f02424d0c16f92d91c92354497280cf04f24d2401f433fa5b2349a17fce21009a171c2e8928484bb01ec2e685c7037e06e40dd85d1037a0cfc53589ed150601bc6a74197857222620c5c657099d01ee03d804d0b9a171c1db83af032e001c00c83410096062c20593650a3216ec263856926b201342e885d526b9062e1db83af0682012c2a0818b2571065e1db83af254e01ec17f418b809a171c1d7807b0e52190c0dd81bf0f020ef417d81bd062a00bc1e0827f04022dec0c5826905d228ac5f88197019e097217fc04d26ca16ec59f419584be300a0c5c3af076e0d1c01781bb037a351c68e8739068a0484532407b809a179403d4145916607a4457407b831601ec1de83af028a0bdc32a85c7075e145435992d10e55062e026818b0e86001c70f418b876e013403d83af0682012c21686f480f701ec4284165a6ca01320a6c00507c5051602681c300be1d0a08ed267023901ee026805f8a2a4d92026c07b028a01a402681b9037605340b4842d07ea0fec03d8643009a06e40dd814500d205a421682ef01924b6c02f414d80f60514051819300bd05160a2807b009a0edc1d7834107ea10b4025414580f60134321805f08820fec20b80c9273904265a9943b1c5103ee09093a50f0a03ea081c55317390326376802e80f71744234804c80bf01ec026802f0ba200a401080251c1e34846ba872f0c864ac4235801100be2baa03dc07b0a82012c1db83af019211c4081810918660d0a084c04d0b9a171c0df81b90376174423580bf067e00149504103819211c402685d1020611ac717818b1c7635d2081cdd1019211c403d854100960edc1d783470c2610fc03180670206352a064c5d1009a11bc0648e2f00c601ec2a0804b065a06fc0dc81bb0e8e477432181091ba205a40028145254104260648e2f0e8e477403d854100960cb40178d75031204240a2c2370465042671b8063005e06e40de8aeb002e00446f98d210242090c53740c9809a110499c407b805e03246a5807b1aea017c0268109017e2bac0088d210042062c2388e2f08820bfa084c14500f7042403d8e33014637440508bcb065a012c2b483391c8904260178025009a11049048e2e819301ec71985d1009a01b423580a31ba2190c081407b8ba20134064806d08d6190c6ba80c90ba20134036846b00f600bc01284b500960cb408481648207040c6ba40c98b9a171c0dc85d11a9603240ca814d017e111400283a3067e3742222c02f037e06ec9508aeb1ba2017c36e43a39a9600bc0ca814d031235d402f80c91c5e013422081bf037200440628d2108e2008417fd2070849065602680c91c5e352c25a84410b8e06e40dd857300c206540b3832d017e10a45758819002e482c95482b4832b06fc0dd800513d5053625a81648193352c06484b5029a05960dd81b915a206f453c85cd09ee2de20a6c02f0c8635d401280c900960cb4084c74d0fce33e2064c04d085a03240c58d748193013403dc42d005e009461f92d8809b00bc026807b0192184c6a68dd1021208dc0a68d75004a05946a58063174610ec6f984710e9a1f045a992cd04d238fc36d8e0e82cb01ec0a68d75009a03246a681031ba1053632180c8821301ec02680c91a9a37440178109031205163218d74825b0bfc096807100ea277a096c1bf037606f417f8a6100e6276a081c1750205042603d81bf0376027c24d8d4a819302fc0644103805e00943a5879f0289032603d80c91a9606fc0dc81bb076e0ebc08481031ba20d0419a8c0915ed040e03d8e2f0192352c084849b005e06fc71b844f05fe287c0828103020e053462c8d7525ae38ca084c07b049238da064c1bf03764b4a03dc04d005e0edc1d7807b1a9a032409681090682012c2a083a28213013403d92d1009a01ec6a6802f025a009406483bd076e0f041d78dd70ea220c4084802f004a1d143b884ff07ee0fe46ee83fb08e209bc683939d00e602d2096c04d00f6353409686431ad504b6026807b005e04b4001800900ce05940428d7a82cb184c0df83c1075e06f42b4888d009610dc27f832d02ca09fc10083f105be015c5f74165805e35c430e8d86825b013403d85d3025a190c6bd412d810a00ba064c04d00f60324374802f077a0edc1e083af27c620c409685410ad22ef49a6412d80960cb422240c980f606fc0dd83b70782027c031819504a901ee0df81bb025a01ec06492d31a81032603d85cd077a06fc0dd83b707820ebc05f809f1a9e03249a684f716a2355401781b9037a11241678aa502062da2064c02f037e06ec04f804d0372117ca1f806509b234e401294111aa901ee03d844b08b2393203dc12d009a00bc0df81b900f602fc17f849b0206041c08287510e8e20748ee85e11ba6109c2388dd902ca03222f0c1b90376019422f8c59173611c42138e488937126c2f042ff837606f43138a6680f701ec05f802f004a1d1c8ee80010ed20bfc726824904624fdc05285e085ff02fc01780250ea22074213842908e2150417f804b04be0cb491b416584924af203dc07b1aee00bc05f8165005200846b88d130e5e189c6b7810304821782313c1bf037a2a0403789e682cb1d4440e84290a8236040258249065a059203dc02f037206ec0de8ac914ce040c000876900f6) (q (ReplayFast.packedGroup 6 0x182c45589f5171d1c6e06485df025a1c6c46389270382032409685b30b5624dc4fd892f14631a64517d053058e4262516c2ed05d23c0a4d5c9ab096222ea515c03b11a5287e0e08a1f05d60b147794a1f838607041628ee4943300e44554a13806e00f445b49ad8b5a1bba292c5250a5226b236ec8ed0dba25da507c1c3066e3c12505c803019127fe49181c7127127f6493810d125d27ee4fd898b020a24524fdc107021a243247cc0f701e623e24fbc5af13eb09ec06549f3817a474a4f7c3ab04f527b646381e9119527ae49e808711dd279e49c808711d5279619885a1066a0cdc4f1c1991bca1c724efc737052e1fc24edc59b0b4227324eac66106221ada0a1c1430fe522660e182fc828722642d985c30b8204b42d289d5028609a4135902893ab22642e0831491330fe44e8800b0b4616bc2d680cb04be22640a1c1c305fa177c006800b0bba0ba44c6890d132a34a419686d502861be40b890f09133002c4e885af0196031414f85ad0b46177c0e185dd13aa226437c49d58b5e168c24d89d52139126e006800b011e0e3c24d49d58b5e168c006800b02e21cbc82049d1838609f40e189d5205209ac4e849d5838609a44e8c7f305fa27061748954913f070c13e4899871e09ea42ecde50e41212e2ef800d1095214620780c8909714d429784d2905b177c00684d30b461352401c5df001a14441fc85a509ad1fce0e190630fcb17c484a47d78482505a093c26904d6049a3dbc0f901ee230a39cc73912751e964ea89c10cc225fa3b3c5df0bb2070403e83230ecd04fe00680070016268409f92588f43176425491f28f370a8c952478186d20d0a3afc9a90c72255a3adc2c921551cee19b873a8e87301488284eb223d1cee0e08335215d0a96003800b0382095c1b282a48dbf092c22786de8e5f15643974739928e03e4474472f86762682152c2a5012d1bfe3ea87a102911bb637684df16fd1bb68bd84e1230d1ba600385d900160fbc04e8f8b09d63e9236ec0f511990a9615282548c870dcc0e082a704a918a6006800b207d189e14d827a8c4309047be461d94ae1a922f0c00d00160d8c81f45d38382090c7b384491ed11746156864a8b9b070492545c78482090c7b145bb80a64a92038c06f00e2250a2bdc5d90c1515ce0e082568abb17c47c6454d844a3d6226dc1c109b513361c893aa81b30a6406c44c990121f0c40191dd04823172263c3f917f21694064449b82d20d9c1a1446d86761f5a22fc3752581111616282c91de10f761ee838707ed106625083e388320faa1e1c5ab07d612841d143c1968e135a0ddc5e507d6119c0dd43bd882e01621dbc33721bd0ebe4c3800e808f184c8ec402f805e011a1d1c02f1d750e1e0178ea8869700bc8fb4349805e18821a3c02f23e90cfe0178c14822b00bc08a431d805e1e9218ac02f1b190c2e0178ae885ff00bc60b42db805e2c4a16cc02f13ed0b0e0178ae4857b00bc5fe4281805e1bfa127c02f049d09760178b0084b700bc4254245805e18a20eac02f0ebd06fe017857a837b00bc1a541bb805e0d220dcc02f061506be01782da82cb00bc16c4163805e0b0a0aec02f0579051e0178280825b00bc9644125805e0752064c02f02b9026e017809a817f00bc1fc85a517f22b540ae40a395b628d418e940e80f701940d0943c809b0044957402f809a06ec0df802f0f0201ec0308019017e0252017c07b005e028c2e8806908d900fe6449326805f028c220807b005e06fc0dc81bb007e15040b5832d0192008409280c5018611c412f869d037e01340de8315243e3492064c0a30ba211b40dc81bb00f600fc2a0816b065a03240df81b90d3a1d343ea8233028e1d343ea9237046609bc1248e76819301ec0968065024a032469c412d805e01ec02681bf037206ec0de803f0a820c540b58d0d065a008491b80c904be2a62064c1b9037601ec01f854102d60cb41e140a3814600fc2a081b9037601ec0b5832d037a01340df831501920494017812d1a1a04849d28745246e1e343b2825f04d2351c10081fd05be080c4e88116825b028c01f854102ca02fc0dc81bb00f605ac19680c90b8e174424d854d0912058a051c03f0a8205940de804d037e0c540648d391a2604b40518d7a82cb01ec6a68b22825b04943a687e70faa33fc0dc81bb00f615040b5832d027606bc6bb80bf0a96126c91b8233050e0e1c73d824519921fc415a8305056d028e03d802f037e06f405180bf024204b2092c04d037e06f412e40c980f601940dc81bb024a03240b441638376132412d807300e22b8a092c541007d032603d80ef000a01342e6840b0ab900fe01f84ff02c900fe01f804d037606fc3c08643037a0c54064807b014600bc96c8125067e35ec6a880cf024227b42b781631ce60cdc4f2425d862a032201fc2ff00f606fc0dc81bb007e019422f825d0ea22074062847125b210ac724425d80f60194026802f037e06e40de8021018a11c418a8d270fb2349201fc2ff00f6013401781bf037a0c54064803f17de4b641768d7b1b1e012e28a93b0807f06f402681bf062a032405f807b04ba0cb4025803f0ada00645458aea84bb1d4440e807b037e06e41a380ef0ada09741a2842b246e02a4509425d805e36f412e4347805e1d14948833f024204641a292d91c910d163a8881d099a10aa01fc02f037a) (ReplayFast.packedGroup 6 0x2b8619c855915bb10ac56ac819103a1e7c9058cd495a3128c25880c4959b0fb411784ab057910961e8929708492b2e23e843a959317941fb83c307e9216e1fb928d07e91e362d980c110b506ee00c81ba829b17a4278865107ce05341f641198f1a0462562cbab00812b06163933c957b120c37a4a65894e299255bc1c128252abe28580c8954b4a445d44aa38b4615da54dc06102e12a6617d83a905ad0cae1fc937b065510c600f80cf18a21d121f4c00307d210c41fa4a93800a2a3e28a8a8b89ae2a2626983f917f2169419f4a83871e0752540cc4d17ca27ac287830b80c60c2a53fc5a50942032253ec53b0d9529e63068ca70c1129ce2d583a28d37179420cc01511ca1a6c177852d0b56106406443f18d7a178c3268cc707e2302a52ec06305b11a2629b86888eaf29743ab4a41858a29023c8c6130f2110761598c651bc5028e20e801501461a6a13cc3a9076a09e2537c12323c529ae0b8816906ce0612533c00f0bb22acc1f64a65817a2b12531c2c70482493a530c29d04560eac13c4a5588e6112c2134a4f8c26193ca494a3f82d221a40b7443389a615042194a358bae15ac51a84d6946f145483e4a358bae17542b5806906970d2c26a40bf8bae02fc26b4a3187f22fe40964a2d8ad2135238dc39f0e3523062cc88c08cef166433b4a2b809e04da23cc0bb0c750a362488631051a493423c4a198b2a0e14346871d26ce1ae22c6c58d06c205ea509c53107ed27ce1d483b504fd27ae2d284888eb70b143ad49e785d64cf24eac4370872175400183ee865317948fe8bad06524d849b249318a5e03223bfcaff0efe0362496c5e507cd2306345871c910f19bc36545238a462752434c39103591c6e2da81a88d930d9c56046778d321c722d3c69f26c1036624f80d889eb398c7f7402f803607f40ff8a9b24b60e54017432ba45a0d1c33b4307894e49da0a2c553066e295425e882b23ba221c7298234806f0c9418f832b0d8e169c0a286c90b8617042d985b10b560c1c38d85df0d6600dc4fd88c50226236201bc1c109ea21a401b88cd11c628c446c48698382230445e8a31116113d601683bb09e91c6e01683bb119e00dc45984f5862a03aa183c6c90b821b1c18f81450b62177c2d586b3001a169426b832b0b66169c0038329064a1c6c02a805b083a27cc2ff84f5060e233c4c68995131625544c7898913f618bc25b9082860f177c35981c1060e07a4496895312d625844fd8a308e37070c0e0886904221c6c5318ec090d30704467896d13f62862430c53b094603223fcca4301911b260a285d906521b2452780c88f93284c51588a48f1f0b1c8b141458f1e1b1c00381c106520c9418f832b0d8628b40a285ff00b60844222896c84231fe41758ece828b0514195831f064a0ca436385a70f1e28b418183b307760eac1084647852e0a3c4a642118386070413d892d126221a40f48965052e12444f382110f922184323870f04aa388a4f3c1e912a607044ff81c704a603cc4f34869838225b44c78955052e0a3443487cb0422071c49e825301e627aa516c78f0b4e1b1c00381c303820ca4192831f06560c0c1dd83ab145a25b44c3871b00b617fc4c78297041e1f24430828d04f62552516c6c30f1e001c194832b161628b24dbc95d136e18bc4dd4a33801a001c0059270860f070c27a921d11ae270c4af8307137928b60e189ec828b1b0c3c786c7000e070c0e08329064a0c7c1958055028a1c6c4b689ed945a3b020a2ca3302891fe60e18a2c828b169c18f91d3028a0c7c2d391d312620cac194800700aa1e3c36381c1064a1fe44b6895501523ae41638eaa8ff3070422287f89263261c0f4895c925b27b4467478fa4da169c194831f06561b240648931125a233c46a88a50076234c2ff88dd1466474c4f6878e9467070c00583bb075627f613d80c68f1f070c8e9878f0c6202a47f9492da4da1b2406489310b4e070c18f832b006e284c45988bb0bfe22fc1fc85ad0b5e24b446088a923a618b4082878f03d2417a4fbc51707f127d61a7835b134d24c61dd926d005a24c407549338bfe0fd2498c3f9125b070c00583bb075627da3fcc8b112ea070c0058953018e07a40548eac8f1f232c01b88ae8e373c041638ee48b4f1b1c00381c303820ca4192831f06560eec1d5892513ea1b0c38d892d0b4e170c519825d04f61cb449189370c721cde51b8eee8b4f0ca438d892d0d861b1c51a89f50656231c0da8325124a0c7c493800b0bba070418180c90b1e29842ff89330e6e1244532892f13fa1484517812f0d321e3c3c9893719921fe42d385b5087e24c44828a3f0a920e0c0cc4a65926624b44638927038607042d685af126e2414316810520be0bac5174a61800e070402d84448e3728d41928329124a1b1c2ec831f0656293c38d4a3593ea0c9419489250d8e001c18f832b0a6214ec02d8a34949f128c521c4a50c1528fe83d82c7209128de1638f32946b231c0e089fd14333afc1638ecc93eb0ca419588c713ea1764207860b125612cc50c4a338b86231c49381c1075624bc4fe8a2f0d321cb449b49f58d920c94194892506560c7c363871b07f21b2436386c306520cac18f8325124a1c6c49680c9118e249c0e183bb075616bc2d68905126e04144fa892b0bfe24cc316909505d6417a4fac02d0bb2070c00583fb0072))) (q (ReplayFast.packedGroup 6 0x23d403788b891eb229c03988f4912f177c2ee8151112d22e603888b8923b070c0e08f7d1eda081c750491b8846252a038c07100ea22b2462c4a90c152306151857a915301c45b748a3915a00e4464489d83860a8413d4897829e1bda3a0c2e50e812056103877e8ffb255408989088d2b070c34a8fb48f271e4c48480a911511e4e05880a7115d1d9e0e181c120be413c1038eca8e3b001c25984af00b11c062ec86068d6f249c08989048d4b070c83182691f851a8600580c3094e032a2c0c5810afa23d2097c12f07ee104c518469584d63efa14fc1c3001609ec13e829f01891a2e4f489fb118919e64848107119519de2ec860d095e0f12141d03305d64102102c5f1209d04be5ce812f050604bc5ce869503860bf426382970bbe17740e0899505d60bb42db8981064a081437745b78382070c1629044898f1a2c3498994852f275c34c8990850727342ef81c30bba070417e898b0d1a27241fb8205006e14ec377888711ca0c944de926912f203dc46c420587ee14ec263412f825e2e7414b82050d9a070c17e898b050604447054205801a177c10284d3025e2e7400385d903861a843f9810502260ba446c8677010a06248a08ff707de0fb422084a90a7a4c1c064914d0aca12142db4677825e276c3668b9d052e0cb43f98113139a1c7445087b50382070c17490ff021e0e0c0d88b350e9648dc905826f04c60d7c15a4523828641f2191c3f70a7a131a14bc5df0bba1be41fb8413098d081609789db0bbe177436682050a461bc45d1899513161c7445088a3112e1ed44c189e513d20c8c4b6834f07161cc40d88335166a0284a078303064e474c3fe8263052d148e1968205025e2e743668283040a2e740e182fd025e262c4f4832312da070415886ea86ff06bc9d0435f85760afc57f428393b6070c17e89950e3a22843da838b20c6278c0ce813b014209a41bf8954840b04bc0d88b9d038607041c18677139a044c83182e10a4619e409d828312a20d7c517820513010d7e0e09053048608e46df86cd0cb61a944ec835f28561c02141c1c320c6002c0e08365102a0eac1d6838f04a625ac0f48269126e3f0c14192a48d4b070482983690682423c1d6824326a519e619689cd09b2276c820819927621ebc3d8908725fa4a6433c865b0d4a19bc35b89d68d4b177c2ee86cd0dde27640ad86a5120519e60e090530bbe177484c8a2f24462d2c2a08b5e8a47177c2ee81c10de226a41578523130119de26c89db0bbe070c2ee81c10d9a1c7444e92990cf2418c82989e30cee0b844f286f1133e1bec5a890990cde269435bc51f0d6d19e60e181c1020a044c17488d921fe0c8c16289788cef276c38e88a10f6a0e0c0e181c120c6414c4f1819d02760284134820506fe0b144a9437f83860e3c13c8340840b07041b1834107560b4a097cb9d038607043668915123e0bf448683850d3219dc44e87930cf2081446289fb0a420c24097906320a6081c162890512160c848164205973a247c1bf89130cf2245436681c305fa24341c2867711461a64398832312161d9c0e182fd121a0c140e08dbb20c6414c15f87fd04c208e41028909120e24141938a828ecf24540e182fd121a1a640e082e90dd70b1487f4679973a0dfc48985df0bba1bc4006800b000e49640e182fd121a0704157890b0a4719e403e437f923e24545ce85df001a070c26c84d30a460dfc48b84b705fa24540e1890d0d321a868ab82e9210d148e48f8915173a177c2ee86f1123a1a8401b86eb121a1a64291865b0cc604fc485452389b2177c2ec81c10a4640b434146eb83862da2350c91d09b224542ef85d90cf6246c32e868b0a47070c8b482fd21320ba4486437f801a177c26c84d3122a247c5ce80070386002c36686eb24b20dfc5d3891b0d16230444e92990a46242c3b388c505fa27ec35084e1210d1d9e26c8766974f0704192890b001a002c00386eb24b22e8c157890c97472e7444c4ba1838611f413e4b9da53e00dc2ef86b317264a7c1fc85df0bba1be42d28b229737081c7f9429792a6248c5cd8297051e259432189389737255c909892297270e349394b9182b6494a4f1c9db0716278a4e9c1c1198526de4db94670c7218c44e94abfa03e3d3422c9000827f070455f413d827e050409e891696ff0e741c786f096f727747f74b798b5a33625b8c1e90c623fca5b4c38d05f127a60c384ff13f6044c46749e18b4603224eecfc91f6a02147f54847908e27a44ee80b113c12d9e12493268c3f337c30f822e94a3294415a4ae595ca158c0644b598aaa2f7217ac2f505e6026a5aacf4104923f825a8c33516970b1c528920c95f30b2457c41d78dc2075a59fc00514e60fda599c51509022c8e43083f6963b201c4178b3c9633155c7258ab486470c8ca074b178386064c00748658ad601a443284390bb6120423d84d5070e135a564c40b15912c4e0628b59018d2c2e585906f09be4212585c4e109d641a2584c5c128bd0c961b78324960303cc07a897695ff1cc49494af9858a3dc2338cf9304863da2192c3250ce20b5238ec38b0e39187630e858c88cf096c2d1801908ce0e8a57bc01b0229118623080c895eb16942d480ca95e71af42ea822f0c1a0aac1154af188f64dea577c48108f60cfa575c6af0d5a0e4c6264ae988b2092c90b83d495cb135c571c5110191) (q (ReplayFast.packedGroup 6 0xe8c2354467825e177c2ee85a31359054e0a98700877f04bc2ef85dd0952096c4d680c887231e4c48888bb014a25721acc00b0186070c0e0876706b2038c7f143598f26211c4888105130d0c3e48788b5014a255a071cb9b1d6d01be037830f025e16bc07180c9024b12c41fa40e3861e049407189fd025e177c29883590ada16bc90c863b0d590dd603e86dc86b304bc29785310b92038c2d785d903560eb4192c64b0c0d0c3e071812f0d6204bc2d7806f01c6129c092856f09110496192806f024a0c3c23c86e4864b04bc2d780e3061e00340058a3e84bb0324299825c824b0494071863a824b1774187812f0b5e177c37c8125019201bc25984b10bb20c940b28355806e181a192c5d9096612c4154860a824b01bc07185dd0bbe1be41c8812f136616bc00385c9024a097607480e705520972092c30f0dca001c071812f0bba177c37c8391136614b429785af0bb217241d1800b087e0c941df809d04ba049436e43258b9211a2187c0e3025e16bc2ef85dd03562a441c886f881c704bc03780bb242a038a155d2c10db90a9e1d9835481e7036c36e40e380de04bc2d780c9096212cc07180e109b501be079812f0b5e01bc29980c91746176473c40f388ee01be09785af0bbe17740e0806f055603cc19284cd054d0aae5d1800700ae01bc12cc5d91e2e475204ac1c31e860bac7a8406f80de04bc2ef85d9012a0dd412c86e505560c3c340870e855701bc04a83750e1e04bc03785af012a0e1c1ba8ba30cde0614003800b05561e8404c42ab8bb2190c303425980de117c04ac06f174604bc2d785df0bb2177444b809504b219f456b82a797561bc212cc897025e14b42ef80070bb217740bf8ad709fa1bdc23383ea812b001c02b812f0bbe17640e185dd03821a0c9608ad7076a0ecc378822b04b101be5d1800700ae04bc2d785d9001607040378097012a0aac15384ab04aa03241d985310f361832155c8c106b1054e01b89c881b7177c2ec81c10cf601f2037c1c1055601f41558ba3000e015c06d85d9038201bc192860c80df04bc2d7806f055613345d1800700ae036c2ef85d90016177437886f7073e15ec629867b068e054c2cec4a5095610ea1acc0070b390aae1ac82ab000e2e8c2cec05709b717640e181c10e0200dc95d4359800e01bc5d1812f0b5e177c2ec800b0bba1b7429680c9094a12ac21d83eb02a613f41ac867d0e12507438d86f886b304bc2ee800b0b5e14b406484ab094a10ec0a985df0cde1bdc377839118a50aae0378ba3025e16bc2ec800b075a06ac1ac82ab0542031c252835d819214c4306435980de0ed4a0e812f0b5e0eb45d185df0bba1c0462986f10e1e19bc36e43558bb2475212cc5a713c5036e0e181c10642136c115406f9746001c02b89fd0386070412c803701e6036c46788a511862334182835906ba08dc037861d0f92231c300822b053a23741da88cb07020d5436e86190cde1c3a1aec0db0382095c46440db97460964079812f13fa036c1ae88250b3a1af401b800700ae1764371864313911b8e00380570382250449d88a3088916760978531006e0704443825711d203d44a3435d825e0c3e2d78baa81e704bc01b85af03820c9416988250752314a06dc5af0a6203242458037000e015c57f80f312e225b447688b116be0c240378d0f01b503ce003805706ba03cc479806f116d03ce2d78531019208dc03884a109560d5c1878aff115603cc01c806f0f2e287c47b88fd05ca0bac34f859d12050d76003805706ba187401c80f381e6229a30ec1c1058a3a5a1aec0f311e509665d1800700ae27f45a7835d16d20c8412c88d311e603cc4b8425993fa2e8c5a7835d000e015c5b4832104b2237c47f80f312f909664fe8ba3000e015c366813b17662d3c1ae8b6906060c8415583b304b2252c45585270e82239c58088cd055e23440b088db1432238c371861d0cbe2382473c039114e03cc45848ab919e23bc079896c8e831e5c293873515fe1d0445288c3093a036a3cbc1c303823b941208e988e830ba4175879686bb001c02b8aff038224d4493892b118e22ac4738735062e00e424e80db04ae248206dc1c306ba0a4403780db0e823a625a7cba30bb22d3a5d9cba30e012eae1cf8c5282ef070412b81c31e9a22e40bb8f7e9753070c7d18ba78be23df248ec0730ba6247230ec8e10c3a230a5d1c12f0b5e14bc42849fd825e16bc0e1800b0eee0e5c2a78ba302ba14bc06484b113f92e8e09781c305fa0e5c17b831b173b1a8c4f14b6f88fe0fd25b4c5d923752d7e016803d0072249445882a925492d464c389550c722652097cbf9025e2d2e51c80c89603230c464806f11492bfe0db81b511491ede34087b6825f49d409749d1838627448b248f9830a1b7647c86dc95070b1489547b78bbe1abc3db8a8311f22332541ca83038204345178b0111d91ede4de87b712f12a0e4b689e981ee262230cc8dd1192186447049e38bb2183247cc7b711f2235a4edc1c11839276630585df0bba075415186f106e6026a4ebc1c1075235a245cc1c11ede090c7d14071917201c44a149c98f36182a372c5df0bba05440a786f8898f070c060827c852f131c14b89c8898f131c4e6868d13151b8e006800b0dc61b940b7494b91d224ec07988c880e322e403888e8923f402c7ff844b1e9523d61218f6a9173) (ReplayFast.packedGroup 6 0x129c06485330a6214b404e815d0bb20fac0e092c1287e038c396828785560a1c1628742850f251c4af89131312235c4df89c306ae0a1c1c1868d05bb1cd416e42ab921625b44bb88cd020a2c2a148c071025e01540ae85ab000e022c00580950132129c06485330ab614c42ec83ab23a904fe0e180bd04f901c6097808b00aa025409f829114da01c4003815d0bb20fac2d581c100fa2b6436e853301920aac5d089770dd225cc2e987388557070457c4291827e04bc02a80950b56022c03781c105220324296853306e90a460e084a7094a1a840388177030624e44b2895b0c36274c1554183838609bc1358f42827f0254097805502ba01bc005813f05220c1c19280c303062da495285a7075a0ed438784da830704bc2d5815d0bb20ecc01b81830c0e353419ec4a509110c960e181c1053a27bc1154291825e04fc003805502ba176414884a72546015a182c26921f50a9648380a511590a462d5815d019214c4299805705520c9209fc12f00aa16ac0ae85d9027e14c43fc413f825e01540ae89e281c716ac23c4095825e01540ae806f001a001c2ec800b094229cc071809502fe11ac2168a6a812b038c09780550b56128406485330a62057400385d90112015c8ea806f0386002c1d583bb174a0252071c12f00aa16ac25080c90a6614b40e08374812b04bc2d585df27a613342168a3a80ab01bc2ef85dd00aa0a7c1d4870f16fd0156045806f0016032c04a813b078a0c1402a8939121225744aa88af0706167c249829103361ecc3ac80d70482186202ac305078a025409d800b00de032c045856d05f20d4419e805513b625d4485893b1162167c14384931cf61ecc3ac824101ad015600580cb0ada0be400381c3054a261c4b6813f064218dc02a80e3124d0d4600580cb0ada0be4006816706a215ec1b682a48af725bc116893a86db0db44ed4305825e0c1406f83be8ae709ac8004351927a08b44c14305801601bc0658095078a04ec0e1833d060a0c0c01b857b0ae6276c1908351054a249c4c3863703d63fca152c00b01961a540e182a505d218dc7f94351801601bc0658619011624e4484895d12aa0d444b388cb0b3e1cd411f87068c33070c0e08fd90ada27047d9457b801601bc06583c50386070450b8305006e0f1404a800b00de032c04582f9127224244ae895506a2259c4ff83570b3e1cd4193870711950be616382f88ae7002c03780cb0116254c4ba890b12da24ec4be856d03620e0c2cf82870e6a39ec664823f0fe10c161e280950276002c03780cb0116070c09f816505520ab418282f90ada0b1c4bd897512da2dc4492456d838607041b98fe285f3070c17c9026860b24e4484895d12aa254c491896503620e0c2cf830506ae277c664819a878b01bc097839107ea054c23393c701bd0d460458939050a0a3c1498165124625941148b8e812b01bc097809501be0d441c883bf82a60fd21a8c095001601bc065808b077e0f142b68939121225744aa859f070606c41a881c303820cd47e48fc71ada066c170823926d115b60e1833504d63f221e2c9570c6e266a1dfc1c31fa63fcc19a895706ab07cc4c142ab80fa254a0a9c52f0962032206fc12f0bbe17742d18fd4812b002c03780cb011604bc00385d901be054c04a82ab136e0e4c6298341076a0d9c04e835510f2181a1aac0070016027406581c1072201c47a78f411e9632b479f42ab8016032c00381c315ae0274901839100e239d204ac15301be01bc045812f0b5a26dc49989b716a2177c3568ad701290a9600580cb12ba244446a81050d29025600580cb000e0274901839100e202520a9c153278e119a0a9c0df025e054c064852d0a66096c1a083ab027e0aaa12dc36306ce1b720a9c4ab136e0e4c62987a081bf037c1fa40f392a625d4058890a81bf022c03780f3076a0da41b383bf01bd03ce097806f01160d041d583ad027e14bc00580cb09fe177496080df088212a412d930f01920d2441680f3072203ac02786dc81e73f4c8069307202d037e00580cb000e027443c839100e23d3204bc2e91069022e09785df0bba15cc04b808b010e037c29784b102a5039648689870162255206fc573012e037c072808b0bb2021c09785df0bba03cc303853102a703242d185ad054a1be2079c573012e037c0728087025e190c23380c90a5a14c429980f281bf054c06f879b05460eac44e40df8ae6025c0a9889f01be04bc2ec860b0c1a190c29884670191054e04b81530ae6025c043806f025e176400586a1019616ac06485310c1a14cc29681c31b3e1b720a9c5d9171e054a151c5d906aa1e6a04bc573025e001c2ec800b0546170429885330a5e015c30686070f36190c92e83ab012e136c660872c86e709ac7ec42f984d63fd2151c12f078a190c2ec82f902ba07041b9860b0546095217cc3c506e6190c03781c300160704062827d072215b44db8fe31fe6275c12a92e907760a8c0c682f920520bac459898f102a249a2b6c3c50c8604bc2ec85ad0ada181c4eb8c528adb04bc2d6885089fb286c7f943c58ae6001c00581c108ce03241e284ab165a4ee21e2c467019204bc2ec89d7078a0efc3d0803718a627621e2c57308ce275c09780070016070404b837104aa0a8c26d8c530789136e2ef85dd0dde2e4437843bf825e14bc1df44cd894211e628780c88747)))) (q (q (ReplayFast.packedGroup 6 0x13fc159820300521f845528b0c8ae715cc5c48be1058a3c2c270841c8ae72e245f0875511c915967878cad1e15150e2f185e70062150c77391090e860b2420e45438062178c2f38d0321e600c426dc5f1220d12be01287510e964cf4418878519ad12ae8ee8d90895300241fc8d7f1625126660d8c9c8927124c2b98fea892709a4137913c892311249ee83d109b20fec30f446b9e9209047ef4469866e1bf45284467802a0c04206846714e60fd2233c54326f5117e18484988823178c70041918042064217cc2f90ad90a0e5f9828287c703bc43243d78a76284a18cc31915310e3e2048a6680f7170c03d429189b20a421c1c5e7101d02561c5809486df2c2453f435f8cae28b21a0c537110d0ab600c8e68854b169491a429d8bc637fa149c65515250a160778a3484cf14d40b142618b6a4232117c5e71c0d076e35e864d0bc619ec1b78dfe83371abc2d686ac80a312c40288b6a832304845624185800a2b220c1c3eb159a08bc35e85c31c8e4a520bbc2ed2281054e29880c8827f0b147f1412f84964dda06fc007012304fc02b408b811211ba02ac12f00aa14c42ec852f0b9201c6793860680df0cd437f823480ab01bc0e1807101420a7402a808b096609f41c8408b80aa0a7403880a100de032406f808b0ba20e42045c1c302ed015614e8071014201540c1808b00de04bc0e186cd012203242d6827d124624244ae8965136e25ac323849103b60642048c29d0b860242038c183025e0a4c03840d78bb2290a038c055011601bc097800b00e202442d680df01ae032c1c7829e81af070c0e0827d127226dc7f18243203d024602a8183011601bc09785d9019223142ec800b01222b4430540918bba002c21d81c304fa4dec1fa841102a60242038c0550306022c03780070bb2070c00585dd00e20324259871d095e12ac06283eb087609f4048407180aa022c037812f001607042e1858f0b5a037c03894490c9624e448480cb12ba25ac1d68285055a0e2c1a088af0276124c0cd87b30eb2035c036812482ef0e3c3d6412596aa09041218f4a8123001c0058099124624e44ad891d115d0156005806f04be0a7406582670306022c09785dd0ada0494064858f0b4616b423380df00e20d2402a8091136e403480f8243128a246c4a1409180e2001c005864b075a2cb40c2809080ab0cb402a800b00de097c065808b0bbe17640e086cd08d205dc1eb8261136e4de41dd85ff05a61a02130c1c31fe607ac1304177800e17641f6866f0c190496005806f04be0a7406582670306022c2ec812509562312092c0070016177421d8177024a02620bbc0070bb20f8c0bb429d830604bc149c5d902ba16ac3fc426784de028409781c30016177413482670b460d248a4915b0a2e50bc4e8426784d20c14137808b00de070c064915b0486241c15280b1094e25120c1c08b00de04bc00586cd04060a4c12f81830b86163c2d585ad01be032c1968e47136e09841c882a919fa03aa130c1c30ada407c7f98d850486099c130823312a21f341af8c5483070a4c12f806f025e13fc006800b0bba0324350829d03060b641a485410ade117c2b6862b203e405c1c18fd288bf003400582d9025e13fc0e1826f060a09a473190b922b60e0e25f92d5199d0c1613781c303820c120c1c06f0526097c06486a1011604bc00385d9001607041c1815d094e128404c83eb02ee0a9413788b904820924892417784be15b40bb81830482250c48f844f08b23fea1c1c29d00de0a4c12f80c90d42022c097800700160fd41fd815309520e4404c856d02ee060c3188945135601cc4d74177a03e403436f8176853b01bc14980c9011604bc14e845f0706180ca024383800e1764005894d136249b40ae84a707d6026445f838300e622e222fc25f0d42117a14ec08b01920a4c037812f001617741a4829d14fe10b214ec25f0d42001c2ec800b0bba10ec0ae84a7094a0fac04c8919129a22fc4d880a500e6060c55f4293811604bc00585dd053a0a4c1a48565019211ac2ce896488d7032400585dd069224e4003846b12ba29fc253895b115e026430d8073175111ae064800b0bba11c41e2c42d08750a4e037829d1212022c49c812f0d9a0f142e1858f0b5616b44ae896b0716391c4b289b70526124432243c581160a7403780c9078a12c425383f4878b1a841e2845fa7a610b625483f4878b22bc49c80070bb2002c04c895b00e622e41f1838380e6070c2e98ba6853b01bc0e1800b04fa0a7413d838f01be03245688b6e86eb0cd491b436d9276232407b894685230a443d2865d12f90d4626a92188523198c3d2409180de04bc006800b0b460242038c46706d2037a02ac12f0bb201542de807106360a441a88467019214bc306435180e20ecc387430792ea18e44a940918122037a153ceb70be23ab2148c07100aa0c6c09785bd0ced01c609780551556070c2a780710bba177c02a809b071a1c3c378425985922a0a04ac5a1033901c602a83a924e50156045812f000e002c2ee80550b5602540388099013a129c12c84891a9a10f409792c108be0ea454084da84b304bc02a85ab000e022c005809500e2026425380c90a6614c40ae855b054e01c4097805502ba16ac003808b0016025404c84a7019214cc2ad85310522096402a80070116002c04a8071013204fc037812f0b56) (q (ReplayFast.packedGroup 6 0xf4401d81cc8ce7367461d458d8ce6295c2c646e9a8e21c0a371c64f0e1219f236fc4f907d91996851910f010a41222ead1430aa644e22a6d0d120ee02148cb4443888617cc2f88faa88873e0c2f78f7e8397090c0e5435b84861d220f5c35b08863a842a68f7d03d60b1c1038aa105d23d622a6cf5906b6110c750802103d60b1c2a682df03fe080c8f7454d958207aa221c1eb0cb6110c6818f7c888715341ad82c703d5109617587a287ab4f742249216817f00c405f43a5858e216205fc515017d0d6e2f38f6c86230f542218ae70fee4a6497e835b0d720e9418887050cd10d6e333866506b61c121eac7330e6a19920f5c1eb1a8a10942ea86e30dd20f5436f8c9317c20b140c88c908bab175464b8c4f07aa1b7c01885d9009a0dd463645d587aa1b7c0f58d45006217642ea86e3009a31b413483748dd3046464781eb1a8a2f849d98425804a32421eac119191e2f8422581eb1a8a0f5464b802727650f565f08119191e10942258c9307aa362a212c20303fa097c37843d58232323c5f080310bae201c90083d509b210942a084d50dd11bc608c8c8f17c2112c64993b709890646010844123d62d1407d8237079605cc0c880cd013d07ae37887e70f8207ac64b8a4119251bc637886e325fe3242378c1eb192e04646478c9317c200c42ec8bb907ca1b7a0f5c119191e2f8401885d90de2008c3718bb90dbe112c9da81ea8de304646478be1006217642eb85d50dc62ee436f844b0ea21f7440e84d909be31ac26a854123c907ae3ea87c1192630040f584c48bab324c1038be10baa31ac372c3530b0d17566498207006202fc27f8c910b0e0ba43dd929110cd09ce22582731801046608c86e3006217642ea86df0cef004498645d58dca32442ea80250ced1b96649868f858a31e208cc6f11a8a1b945f081191aa631aa08cc68f00620a1405f8c6d192213fc08c46f18baa4762374c4df18d51b962ea86770fd21f0c6498751004e290464b46e38bc63cb236fc5e31f491a3e2ea801f0cef47646a2466f8e8e1d4440b86639012509a32ec53313c1191e2f592f2886b1f5c8eb8c00877311cc137922e8657412c8528cf71fbd0a061378d9107721f3a0aac03108ca48b4156828102aa2acc203848101910a060188281086a0caa322c4850191190e2fe89f7019100c62f280308c7f113c12492788813102428583f6823306240908119274918e62a98c7f0faa1f9c60f46318806444a315c01f170d187618084ff0c39187e30f85d18052174230fc5d31f6a008c75345d3804e00942e9461d89c20b349ca86191052080c3c18b990ffd186e01480271f7118662cf92248bfb102465f45f98d6249d40d345f7803e311a2e9c01f1d81174601280211d59169e2aa8c7e851f007c620407f804a3102018c07f00620a3c836459d8be243ca2bdcc49066a12ae25587e2851f01fc018828f0be2415a2b9c5f1227115968c885ef2329150e2f8917c8a3f17c48364509889e226a273c5f11fd5130e8c085ef22f90a3e03f828e880b13845a2428f851e00c4836428f8bc6179c018828f080a01fc65a82c5096a01f435a84fb106221c46d08da520d641bc2708cbd0976199c334859109fe147c2bf85ef07ee14242fb8833188618fc3b044058bce00c403f9046851f179c018807f208e01fc2f1803120de00c4656906a841f17bc8024133a6364a7208dcbdf020101fe03f854301de178c01885d70baa003408d85f9080a105c261813309fe145410793570fc24a441474133806201fc2a1811b082e17e420981330bce178c03e84e70aca3c3c8c9820f058a04843478a968acb139c018807f0a86046c20b85d70bf200342ea84050986104c09985e70bc601f4163856505fa2a34613810b267915962eb803100fe046c2fc800d0baa1014261854326ae1f7c3dc841724ae08dc27383f901de001400481ff03fa0e5453282fb07662d246348f8b195a3d7a273c11b0bae17e42098a310d55130e16f82e905da07fc9239140823701fc2a185e301de00c41fb84ff0a2a046c10784c305da432c6569188898701fc2a180310bc60fdc27f85150236083c07793570fc24a442f18031051f219c2b28ed6841f3c3c8c9802102420bb41628884823701fc1fb84c30a2a142c2a185e70bc601f40188d0305fa05dc08d857a82ef0ba40bb411b858e00b41fb84ff00624d5c67d92e1184a30843f08203051e139c9488b0d0802047c09a881102360c0c3e58029041d150e2f385e3006244242a190f305d24ccc3f3857307ee14542f9910a8ae7105c97f8ee68a8700c42f185e722120b242eb85d5001a340c77380210a860fdc20281ff05be4cf22a1c121004213fc28a910b05da1e2c999407f8bc6179c018807f22120b24018807f0bce150c17490f305da442c66085e31a063b9c2ce910909c201f427d8a2680ff16742a182e905be01fc56d88e509fe178c018913f058e44ec121921d25f6074203fc54305d20b7c018807f17c23c2c89d82c70ae607fa03fc59d0a860ba416f85e30062169c03f913e8b4f0b1c01885a71dee008457e45a7858e07fc10185fd07ee13fc0e7859f8f8220bc9ca459d8a860ba416f85e30bce00c48bf910522720b1c68181ff1e1215ce10193bb039d150e2f180310a8615cc8bd8dc922fd15ce2a180310ae515ee2f180311a0623941628cfb227e) (ReplayFast.packedGroup 6 0x154047811f12ae025c1878269094e20440538256823f177c04b800d00aa04f444f834b04ae128c250835b078213fc25a817f0f9e047c19b8331052a3f5c4b1890912b6009c2be81dd05d24d021adc0550bb2001c1f5870302fe0edc19b82951fae25644ad80270ea20f2c675434b812e029c40a4295866e09a47eb417f80aa070c5da413d80aa023c19a8295012e1f3c4d0813d04ae129c25289a30946176400384a107d626640bf8127916a01540e1827d12ae0c3c249871f089611242ac81271ff10a560bf833500aa023c04b813d0bbe00341d792810192128c4cb834b054a26640e185d9000e0fac5d0895709260f2c4ce84c1133e147425289a3094e22d40059259061e166c2b6860b04060d6ca36845705290ebe09e80b104ad05fe0d3813d866a025c02a808f0386002c2ee85c10b5616942d980a7133e268409e88f1075e10f413e895706fe12dc4ce84f708ca05fa1bfc1c30f2e0dfa1d7c055011e0cd404b85a51342029c2d885ab0bbe20441d7872f0aae40242128835107a46721d7c097014e00340058055011e0cd400385b324b2169441289a084af0324299926082c716940b140b180aa002c2ee85c30aea2f9a053c5df001a223a04bc0b1014e200c1fc85af012d02c6058833504ae015405380b1066e3f5c86c847304f10c8e2f990f084af015405380b10386095c1918811066e0ebc7eb432380aa029c2bb8257136a02c42ef800d0386135426b83231fae42fc1d7c26904fa2572191c055001a001c00586d50da626ec4dc854710be0ebc157897484af0cd405841258bba002c21f85a307f1029e2ee800b087e029c092865d07f104962ee800b078902c602a808f014e266c058800b0bba10ec21f889f12ae04941fc416380aa177c006857525020322092c1c10cba118c2568257116a24fc0548124816302c40538847064502c6006800b00aa023c00385f924b2266c05389a1105a14cc0b185ad0192227c4ab80b10e4e1a7c38f84230f42266238fc1c30f3640320b1c055011e003400580070bf249640e1827d02c50d0602a808f1342177c00681c30e3e1c84367868705d61a344d38d95134a0d0426a482d838609f402a808f001a177c26b8811021b255c1358055011e09a408647cb80aa16a42bb427980aa0cd40d2c33721d9058e02a808f1336255c3af80b1021b3f4c806872f2055029e0b18055011e0034003800b021a029c93281a50f9626820d2c055011e266c006800b034a001c92c827912ae02c42a08833105a260c08288650e5e3ee2416c00d038620b2419c99b12ae02c402a81c31ff209ac81542798a82015404781a5038609e442089831066219600681c302ae0a0a419c13d258223c2053c10d034a058c419885910ca210400685df0a82135c26a852d00aa070c19a833721b23f5c85f82e9130e243421180a7130a22cc2568a0a9083070c420486590b215040d28055001a070c19a83371fae42fc174882d01c9216619a8055066e410a419c10d034a058c4198a8507f2211c4da8917113e02c44b1484780aa2a8a419c10d02c601543e588328cf319e44b048418a9e2d5a419c10d034a00340e188db122e04144c6882d82ae0bf20d2c5df001a2a5435884d6821b058c04b86b1034a0e5c1cd881510220154047800d000e002c932899f1306255c08682690d29025e40880550af2023c0068007001620544d09259012e20942ac855720ea1c048044825904a155480e818921112096809818920fd025e02a808f0af2268440888252086025c7eb4825904a3f3c3809038904b154c81b80971f9920564088055066a0cdc39d9043199a3f5a408c0550af2023c0e18d9513420cd45da416380aa002c2ee816316520fe22afc1c316f6406c80285051f85058e2ee800b087e10ec2af880f02c60fd2407c84b07e90db60058af4845b0db412f822d14661fe64ce80f712dd024600385d90c1a024419247f792b6257c1e589588f87015412187c28fc3155c4d0434b8bbe003400585dd0696135a3e7c055168d099e13383f48f97200c2bb47c9872a0a7a219c65508651f0e19b833521cd0a6e9b286f504f713fc238890084ab0a6c13d83a904a91eee1c9872a8d5317a427886a902ba0f9a3d6c3390569191623e86448f3709bc1358fec8f2f09ac27a47938966031a3c5c2c908d10fce002803107d50dfe7319016835f2b8c1bf8ae507820fca0c5c1af03151dfe26b84d10ca22b0a2bfc0bb00ad140600a8e1a871f19545998cc686c30ba420e417b802a0e3a0a0c3610afe0504069850102f51d863b0850b08f62b8a3b0d37b0a162b8a3acc7591f36090488d4759849223d23aac15500324c3221bc01726190b6e2e185c10b4616ac16d8436877f019c1df8b128e83102c0dd47398b9213e4203c40707ce12849bd4733a7922de49d7472d8a2e11e238ec40b0bca01c20e5d08503960b3482543ed800a00c41f6414d88160532387c05527251c260338aca8cc7207433144338a2a10cc0ab470797f22d2a382d081236e405438091508e070cdc5ed4701866e025a237c01f0fad10de064846f0b4610da0e5cec720b642048258269040e090c9ad81ca8dff1f543e6876d109a01e43bf862285a30b4404d4435a3da10d237ec2410f86483a37cc5bd063e29f41fb46f1853a210466f46258892189201dc7d50f9a1db440387b900f2))) (q (ReplayFast.packedGroup 6 0x47c02a85470b56032428d852d0a1a03b404881c305fa1a1c4ac8967119622bc18b849d00721a12076c0a1012e04ec02a800d001602f405d80ed12b225ac484895f25ba059c0368089166a15c44ad87f70f5e108424a8583103e116a093c1c305fa1a8c08f868700aa151c050809702760034003857f00b6015c96e8849094e0d1c4b388cb12d624242928317166a220435c411f8b56176429991e70191044e19680e38b56025c02a800d000e070c2ee91d9062a11fc285872d0ae214cc17e92dd018202ec2bf89591196255445780390421038619385ba81b30c1c4c0409781b2049c04b40d9812e0cd40bf40b1801612943c9409781620fe4058809700aa177c07080d90d6620842d88a45073e1a840d380c881b3015404780e113060364058899f012e04f44d4869901c6121405385231021038e02a808f0162267c0708983027a26a434c85990e62038c04b80a110c2265c28e819d0c8a03243e781130916129c25284a11342255c45a89a31332047c0db82990afa1df20cec055011e260c06c80b10bbe00340e1853709a60a0c84e90870aea1f8209ec5b10e4d038e02a808f01c62692089c0b100aa023c2ef800d0f9e0f04408813d1341041e39a82c7057e31da071c055011e02c44cf80e113061a4c06c87f281c302c407180550162177c0708899198e00dc93940e180aa023c058899f001a002c00392590b36036404b80a103860ddc1d483ab07320e540ce895719921ed445082fd13521cc44cf859b036201542ef81c10d0e331c390862f1346180435f892905aa1c2c144896f13ea484206cc055011e02c404b85df03860364174898305fa038c08380e1198e14fc18a40e383860bf42ef871b072e1aac01b82f681c3002c3e480ca81b30364538809681b3015404780b1133e025c2ef800d000e002c40883c109ae15dc3e5836d24b20a7c0898395130502c602a808f0bbe0034003800b0bba02c44ab80d90b8216ac2d185af0692496414f83ab072a260c070810505d22344944881081c3015404780d90b5a26a404b80a1001a002c00385af24b202543d988270b5602c44ab829f075a266c070862d1346168c4d0858f26f22664246842308e9038602a808f0162255c06c85ab0b5e0a7c1ca8983075616b44d4800d0016001c92c838b0b4626842e085dd0692163c04b80a103860d0491d88a105d21ed404a40d980aa023c0588957012e176407180c901b212cc25880e1064a182a06cc0d9012e002c58940d981c603242458055011e02c44ab8a6913521cc404b80a1001a001c005864502ba129c25284a1098e15dc4cb88b51346266492c89a1036e0a642be85a101b2234408f877d0a4e269401b8138823f26640e181c100e6095449f40d9836e14a401c85bf06660362071c055011e02c44ab85330a6214bc0488055011e02c44ab8a6901c6177c29886ad101e4862071c055011e02c44ab83950cda047c14f40b1838602c417e80b1012e097c005866d01961a84071411f8a6205740e182f70636278a058c25f012e015404780b111a214cc0d581b50b5e2ffc064839f023d06d600580cb0d4216ac06441ab80aa023c1aa413d80aa034c13591cf0ab243aa069c26b235102c602a808f1306003400381c3001602c408282e905da496438d85af1352034c08f80c90a1a18d48b2411f80aa023c4d4825f012e070c08f8577134248ec3af862f133612944d1411f80161774384847d095a031a069c0970bba476440840b18702070c0e081f32066411482f82650b6e0c240da8717047e17bc339409780aa023c00680070386002c058811f0d6204f49329259012e260c082827d12ae1a5413782692451025e09e8055011e21044ab81c305fa025c08f815d132e16ac06980070bb2002c2ee84cd087a0fac4cc85750982124c1e5899c827b047c06980970386216419a813d02fe0ba423d872d04fa2aa208fc09701a6120408f413d80aa0cd409e4107801a001c005810724c9069e2ef86c10d5d058e4fd868b11b1047e00680b1034e034c04b8055011e177c00385d90386002c23d83f704fa0cfc0648861178a134c41b872705fa0a5c2af811f24ca255c4fd86a4823f070c13e80b110b209e4137867881a7070c13e80d302c6047c4084163812e01542ef800d014e2abc1e0411f81a6025c78d8055011e025c05880d3023e058c17481ab0bbe00341e088148357003400381c3001649944c182fd035616ac2d98107933e041c92c41ab8bbe1cb459186aa82c7025c3e78055011e21644ab89a104d23ee47d885591f89047e04b80d3021b16c424440d381a6025c25185d9000e12841f584a5094e1f3c02a808f001a070c086815705fa047c141898312aa04f614a817e824f17c413c410d9022034c04b84a30bb2001c25083eb094a129c3e78055011e047c1ad810c823f025c3e78055011e0cd44d189a1024e2662069c0b1012e129c00384a300ae12942e185d9038607040d583ab075a4aea058c097016216cc0d340b1913e047c09e809700aa177c0068257069605fc14a890901624a04053847b019102c619880550e7605fc21080b102c61f0c4b189390b2e140c4b480d310721d7466681988697015404781c312ae09a413790b884af04f402a808f03863f5c7e483370696255a08fc13d00aa023c0e1889f023e255c12b8fc9069709ac7e94257913e) (q (ReplayFast.packedGroup 6 0x1a2c3fe8137009e030c1bf40538072128c096815d014a0a5c2ff80c9007a16cc02a85a50936014c06b80bb131e26544aa862f11ca1d9a05dc03d0b6601542d2849b014e070c34c896b139e07a4832905b20be120424385530f35029606b803902ba029443085b30fe611dc34540a58072057451c80a500a600e4251815d038603242d980bb02c607bc83140bb8072128c064803d01da04d2052c0d70072128c02a800b017603d406485a50b66029c01e80e1131a126c48680ed009e255406188b301be029425b901a81eb107c01c40bb80a6035c01c84a302ba025c02a80bb119e038406485351096262408f868b0c8226540938983027a26340a880f511dd04f636a84b72381049e04b80550bbe17640b0814f0bc21eda08fc1c30382418c82982071d9d038601c815d0b6603060b187f2817700e4251853d026e0324076803c80a700e4251815d01c2249c3028127052e1fcc05d80c90b6600f40b180ed00a604da05dc03902ba03844938605024e0a5c3f9899501ae26442e0853d023e233c34581ad0176030445989550516180c4c7862f093e218a093c4a300aa16c4096811f0e51038601c815d01c216cc38340e181ae00e40ae809700aa003400581270b4a16c401e816906ce0d0c1d680e10fe60a5c34c8605126d03860b180e10d6d049e06b80390946057402a8861019214f434587f3052e1a4c3948935023f070c0e083ab075a049a06bc03902ba01542ef811f139a16c443080d6824f107c115411f807205744c5805503861c4408f8127125e04f414b88610bfe16cc01e89c7093625840f4862f05da417a09ec03902ba049c497811f0bbe1c44359898b094601540e1800b028604f429e80c9007a16cc076849b122a28ac4b088bd018607a40528ff68287271404b8055001a002c0e0816f0bc218a44bc836506d225244e581c70d9e44d2093c11f0072057438881270c0a0a5c30b813d938a177c38886b3131601540e1813d133e1b548b682e9213904f64e285950bbe1c44359898b070a025c09d80550386053c0b1849b122a418c0cc896104d62172093c4a3012e015400681c3001607040b7862902d203b41da85b30456107c064411f8072057438884a30b4a218406482970a7a14d446c89bd023e03d447d411f812e056c0a8899f02c6279448a40dfa81e2622069c14301a6270206bc6af0e4d02760e1852320c5016e1209420807300e41fb403d812e003400585a50b6605c201cc5d90b5600e41ae80d700734a8c02d803d0bb2001c2d5809700aa00340e1800b038200e406484a50942129c02b8a610546181c04c8037251e0eb41da81ad0686523a01cc52d0a62172401e80070b56070401c8b6900ae037c04e8869035a0ea416986dd17d602c61168a3312be03dc4a9409d80aa16ac28785d90a6200e45b48727000e00f42e4805704ba089c06f852d00b60f0c2ef800d038202c404e83a905a61a0408f87ab17d61354143411f8a5a1b7204ec09700aa0034003800b013607541b38169013a142c1b740b1812e003400581670742049a01cc50f0a5a146c2e4805b007a176400383c30b5601541d583bb23a603b419081ad0e5208a4075818f016200e429685d90a62177c340811f0a160aaa01cc959119600e4457411f85f20abc187405b8bb216ac0e182fd0d46181c2528478807b025c00680070386002c0e0803d05fa153c3518091023e04f418d822b24e615fc2ad805a827b070c01e8b9d05f9016e1d4948e807b00f42ec85ab08fe0324298805b23a9049e0be809a80b716ac23f803d00b60ea406485330ab6070416980c90a5a14cc47c405b8b5611fc0648533000e016c01e82270a5a026c12d85ab08fe032429980070afe025c00692dd01c601542ee91d90ae100f62d58097001a001c00583b301da00f423f80c90a6615fc2ad948e807b00dc0bf803d119e03b446889e306420abc466403d806e176401e860c8163070c10889ec807b03b401b83b3075600f412f85ab00aa177c2ec83210c0e02c452280c90d5a14b4340870b027a049a0c7c3b300aa176401b85df0d021c2c07683031322260c4b689951312264c1a786610da216140c7413d80aa1fe409e896d130225fc17482eb0da2427209ec2af13d1049e3fc80550386283c19b812120c902460768b92807b00f40488a710b5601542b880e38a160c52048c0c1012e003409392dc807b00f402a81c301c602444aa817f11960c5423f872d0a6204f44b3896b0d1a418c0908f0281c7038c0bfc5330629038e01e85ab000e17642bf855b0d4206d453980e2822709042c440e38a5a015400385d9038617748ec850b074615c43fb896300b3175489b403d807a00b408980a10b56025c09d8055000e038c4ab895900b2232c2bf8529036a2424298852d12ce257c18b87bb12d62cd43d8929910161aec275840081db01540bf4059814216ac04b813b00aa001c29980c9036a129425084a7033e05840a7896500b222bc1a1896311d6160419381d5069a22a2071c007017a015c9518058807b11fc04885ab00aa1774064853301da476428580e30ae2049c4ac88cb12aa084401e8039124622bc15492a502ff0eac1d98342824f0154060849a81db16ac06485310122044c02a85df0d5a20845758956812301540e182fd0d4647c4048838d06860ecc9394091824e070c2a782fd0d46) (ReplayFast.packedGroup 6 0x117476f41c78d36102c06141c384d651e2076c0ed1c7a17c473f903c827b048c02a411f8ea248e4404854110f503b6076811f027a3382003c007086d07060038754836b001c32341ad800e1e420d5c0072619069e0038a6e809b001c02641a3800e48fa0cec00727f9066e00391e28333001c92a418f800e49f20bfc00706f9059e0038aa682c7001c5dc4161800e20320aec007259d056e003935882a7001c615414f800e19aa0a6c007164d050e0039230801f001c007413d90ea013c2f8813d026a438209ec60f09ba438409cd3dd100e337209ac24301e904b68f781ef2679047e08f81278be24372092c44919ba201c90093dd07a2173c21484e309d2123c2c99250823f21d43298d5b01da14540918a8902ad0416400884f092103d622486f109b20f54079d2f70df60ae45b640ed8be2431a075c0070bc649f435e86530a2a1afc35787250dc2468c17b40e580062b22071c40b0bca13c40a686f5054a0f9a070c4070371034e31180bb8b260a3204ec09d07ed022687585f12179021e05790e0809f021c0448217010e022401790c1009e4354044808728360b7c05d404f810e013c65c8089a146034c07090d5010e028c76c808926ca13fc81b82cd272a1384945882881c3034c043804f01bf1af432685e526ca036474083b10a2e086406d82bd03b5036637a81fd27da2eb2069d0a32182013c06c80d321a9036686080d9010e193404486bd0762035c10c80db03b613645a08d8a81b70bd404d8afb0401023632680a70d7a2ac404684ff05722e7c41b40d9810e080c06bc1fd031a1af42f182a114f1034e0448a5f010d030e003864d0d7a2c9c579929507560c6c190819b0d5a2db40eb872a8183090c09840bb97d20222058ccc10821029e0038b14814b076c169829c813b038c1fa409780362b22044c0892146179c8678d332166085ca0d93e9022a0e5414982fb063e19d436c86088113433c0448515009f013c86b408991ca3b6404482c726ca430481b809321660fdc1fd87568127081c1748aa0812313ac20e4089a19e435404490c1030a47ea044d0cf21aa1944545812321a1021e69990b280af136467740558caa2a3a027c5ef21a500f65928ed30d7a176c01c90a720623a04010871d00e242841fd8123151e429401e8219009e080416f82f503b613645a083d30fce20141599221057212ec371805389fe2b1a027c5db0d7a07ec356819b14d21b6c59b90a2807b07f4a24818c8073196c6524037800e19da006c5390a6a015a003c007007249b2005c3371401001e01c83f9000e003404b8533019216bc00585a302e203b409c40078072070c0e08007006e00f4027805305de08aa029c0550149013e05d800701ae17fc29d80c9007a00e404b8055001a070c00583f913ee16bc2d185ad05fa126c0b489b701960d9c1a183ad01d60e441ac8fbf120a249c08288c6807b003404b800b009e05c401c803d01be032201ec03d000d013e003811f0b46054a01ec0390a760fd2003c0970386001c01e839705ee0c6c02781a1019203d408f404f83860bf42ef87770c761aaa01ec04f000e00f404b8151023e0d1c36e404f800e00f42d480c901c22acc06d403d800e038404b80550bbe00342ec800b038200f403e867b009e032429a80530bc205ba029cf170b99013e04b81a30122049201ec00701c2177c00685d90cfa00f42e085b50b5e135c14b812509f2049a01ec007007a0e6c064804f00aa177c3568c4d0d5d00f62ef8007007a014c064804f0d121b72029c0970bbe16d42d781a103360a5c04e403d800e025c0a78125000e025c0a780e10bb2177c33e80390016032402786ad0d1218ec063803d03820dc40439262809f00e409683f8800f038401c809700aa177c00685d90016001c0b48171093603b41b380cb0b9a0d0c33e8393071a1ab4027809d019204b4060404f8072002c06581c301a6036407282eb01e60c14137878e807b070403e80b0800f07042ec85df01c2047c1a3867b00fa001c09a85a3019200f436e803900aa070c00585dd05fa153c4f1850d1092029c2b880cb00ae10ec04480e8807b038408f83470b46032409e85d90bbe19ec0e0807d00a600e404b80550016177436e815b009e00f428685710876024c53480b0807b070403e803d066e030a09ec1c10bb2177c33d807d00a601540e186ad027a013c0a1833722d5050e2f9803c818701540e0909b018644ca09ec1c100fa025c0ad86dc826f0b1450041358b4624c2096c0390bbe00342968350824b003404b800b02e216bc08f40e18072038408f85af242a0322070c0550016003404b80e1024a2cac0b3412580aa1e02072c0d305da1a5206cc0390016032c0e0896d16a2039409f40d392d6259c346895481870bb4162896c813b030c01c81c30382274404e80d901a61baa08fc03907f103d629789e281c301541d4870c81bf16bc1fc40d7882e02ea061c039024902ee01c83f480a70a440298976814f0c6c5b440a5875a0ed41a1409180aa0d8c1a1405385221e9432f89be809f1fe4468403d80aa0cdc8e8403980aa177c0e1803902ba013c17e8091007a2184663404f807205742ef804f0d661abc2d88860809f00e40ae8055014a013c2e0853b0e4e0a5a027c0a501ae00e4251815d00aa002c09680c9052e16942d980a7007a00dc24d80530a0e))))) (q (q (q (ReplayFast.packedGroup 6 0x64c01b8ccd0c261c3c0e5417b84b615bc6198d4d048a063c08c82791ffa1284034828b090203240bd81d6831f046413c825b0ade30cc6a682450c2638342f98c6f031e3e8201fc24b007e04ba13cc11904b635342b78c33048a09e42358fbb16c6405a13ccc331a9a15bc122847100d2064c14a424581de091212dc0a304f104fe018817e82330464619848304b604fc08c8d4d08ca136c12d8119027e30cc238856f00c6306c28282951f65096e08c8c33090604fc08c8d4d08ca096c1238131199a090c835425b9a9a11940318613183600dc38781e70c3e12d428287511616315a08cc25b19c204fc08c8613028d0466023825b027e018c2f890c71fa6184c0138269112a1d3470487d50be62a7c08c816721c90a261248b64827f011c09f8a1105120a44619847100d215bc1458294851304fc63181e704fa04fc1488c330ade11c41468069096a01f460284fb052e009c134889505121d1c418818724be12ec53580b509fe064c06788e51dcd0a5e7f28fe3059209ac5f6429584d2009c91b8aad05110a4612d813f19c10a36309870e827f011c09f825b04f20a3453a8ccd0be23d6a146cd4d088230cc034856f03ce1204145846102f628fc30f817304824fe2145cd4d186612040df84a1050f00c459f42838482341a09fc13f0aba3834123413f84b604fc0348279850e0a0a09fc279186635342b784710882306c5358187051229d414482410be204fc26f92f68513009c134877284f3096c13c42878be238347e942838be23d9213cc279004e09ee2f88fd284f3184c3a88a0684b7011c05185f11fc6095e8a7833508a1076e16289e683af11ac22e8eb2832b008c0138eae822317c42f9918e81470654031811103ce184c02381470146187c0eb86130e1e17c442b918c83af1d343a886130e1e38240eb8a0481470c2c20985c900c62394051853100e10656023819503b6008c0138cf083b7011c3a686130e1e17c40ed8857204d076e42b81d6832b011c08886130d360654013870f03b6091e2f8900083b7009c0ed8b1d0f8217c46348f4c83b7009c502411984d22a7c08c41958222011c3a68751101220c40f386130e1e065424988570fae3e3a0cac6130e1e1f540238b3d03ae409c0ca8f4e83af184c38787d504d22a7c08c81670be210948e541bb84d22a7a0d4c2c703ad051e00c8465293e091c2f2814707d506561208b64827b144c56184ce822317c4088411f911a195c2b4861302ae1444399411181da011c80b80c1236103b6309870f0ad2195c0bf815b0062223416d81570e65028e0188610810f0cdc13c40398222021c01c80ed014612d42f293650816037c28b81bb0e72171c38e86a324fd028e01c8087022203b402f903901464d942058edb0a2e06ec010868f1ec104460768039010e40c402f90a50146037c76990ab0eb61012043c03901da013c043813d215a43c4820811f18460444770411fa1e2047c87783a521c904f6043813d009e03b401c80a326ca0a6c27f904326de3b8a09ec087007204f4076411f8bd2038c20c811e827b028c9b286f5023e038c2048329094a2b8a08fd0df20720edc12b8eda82231034180827b07e9021e0768087215a4e6c8724087810e013a06bc24103a100e608f8039009e065425a80ed01ae15e492190cd011e1c0c0888fcb0772431a088d0350b16327c0d48b5d0222396206bc0ed007242840ca90c5048649fc16f82f3249e495c15c90c9007b194c06b86bd0bc6086437180da8073013c076811f032a00f401c4111821e0444639408d903a479201ec25b011a00f4695813c811b297c5c590e2807b162c1d885e30d7a035c7408203043201c404d83fb03b613640464039823e03b40ca804f214e11241e684dd215600e401e8a2884eb09d49cf422d845a432a13cc01f0315099616385f684bb087c43e8d03082e0bbc2f193ee84b72e2c81d413d97163f4208fc11f218603b4852804f1716436a08fc13d023e03b40ca9035219a145447287031dae095e010818a823f04f40768195009e095c12d86550a2a2eec1fb88e508e20fec08f802119523b8a12dcca92085095e8579031066e2ebc10f818b00423b4a114c33703173954a1d9236827b065409e80ed218a4e6c850413d8452015428a8a53027a12644728bf9058a3b740c584d9168908a609e90a6844f1f043f38cb0832b03b41138229032909561638c70847f087c3bd4195a1e2410419b819505be34a472a825f004221f4770419595b608040ca8ee0845b17bc86340a78ca2029a115c2ed004a4cf2114c0ed044e17bc876903d066e0bb472a8d290042097c43e8ede844f2f34076804f044e021e2f78086844f432c5c590e483f7206c21541258192103c04e40ed809e21d40768125042207ec85f81c72176102c2a993011979084607690b1009e049443a81fb217e084443990ba842342fc2a99033158e13fca3492d92602008420b8ed483f703b485a887501da427c09290bf0a2a40cc4728ed5004204e485d81ef866e211209cc515158d049643a80ed213e049485890b704861a6c0e390331daa42ec01082c723d504960768875213e049402781ef2176137409c90b683df07bc027412581da427c3668dcf1b9621d402781ef216e049485d41ef826a42da0eac24b08b903b60ea80ec83af008c95f41d58be242a4870869b0486) (q (ReplayFast.packedGroup 6 0x41e12e8eb525fe008442287e7204247fc811851517762fe412d848881670cd40128a3d0312041c67b874727662b4c211925f0882112c05980cd0d923e8a165cb8b181e1d3497f80251d5d08469d884ff0096097421080e1042246249b78f0a84234ec427f804b04ba084475a936f204508460258b05287e136412e802527c61d3440487c107a60fec1fa82110bc64d7c651860a84230b1410890231e5e09948e3421185da291c99e92ff004a3ad20f7d15b147a3fc2075c0ab08420384075905720ba11240918433015e418a075c0ab0842038432b80eb21f243cc1718fd881d702ac21080e10cae0c5410882cb01d607bc18842cb866a1084070865705960c4428a88e50c3e1d1c42b91dd22c636447fa43158156012c0f7915f1fee34248b241ef815e07ba188d14122be0b8c7fb42cb85da0c4499e82b3004a399c3f482cb1fd50c462f7878e861f193418742918ec20a42070c18501c1071e06f81c6861f179c68041838bc6060a184ceff0bde3c0a183c651060b2a2c092c50b02490a4602f829086070cf437a430186521c749af83bb0d9504f628a865502790bf62f7902e85f33adc80f82f780420bae091866e85c74f8c165c1230cc504f65dd8bf9027227ac09e8488854703bc02a8a530bae194416a8e8101de032428885630efd045e08b83f8853f17bc8a04299841e400214ad14104db17bc89e4263a2be07be2f7915a83674f447864133998a2f8c40c825f241604ca08bcbf9053d02ae21081ef007202ac08b81b320aa3ecc11483e1003e087c75f41b383663fa411483e10042087c75541b3866a108467b8a3d2479045e2fc8421022e06040d98ca91f8906ce0d99073171642420d9c3350ab2021c1f083b9043e3b2a08bc08f0842041c08b818180be0a5208bcca9200e2e2c8124107866a00943a681890e8a0dd43f381812522097c136826323fe06cc0fe820105be38a46dc811709fe148415d83f7020e18145b040ab884207bc01c833501563f6488086e7208902ae19a82990c3e2394177851508e20a8c8328fb520c615645f181fb01561a5c60942a3804a3fe47fb879919890a6619a87470f3a0a648328fb50ab20d140a5429990ae0a6451e82a302723fd214cd16705323fca0f7c1ef059603bc02a8421052a03bc02a82e3052e3a0c17582f5804a34ba175c7510e9a1d1c114881d0faa497c7f4910d0fde3644239826f14aa150419680b71eea061c54d42e385c6413c0128fe285c708a489742cb9fb244048228df11bda0cdc01292370e9a2c7c72a826d04c61f543f382e305da08cc15a83570bea1fc20f7c1ef059603bc02a829718820bac2f782f39d9e007c7e142eb804a008463042db8bde427216ac6cb277e512a166c2ed02250b2e077805518820b2c16642d3a7323b0a166c2971f7e3b2c0439096859703bc02a802500420af614b8eb683df07bc07782bd11ca2a2c30f865505450af628a82a50546009450442a3854a0a8c155c5ef22d90a962f7906285470cdc58f8e5505da3fda0f7c0ef05462394545861f0ca2459c0f791628547145482f91671fe63a248b242a1a766395422582ed1f050a7e24489eb0efd0a6619d86e6852f2c1456d93cf10f90a569b282918dea14449e98489094a1aa4194428b88fe4dea13ccf2302c63e7212dc7230d7d091e5908775031904962888124813b105c04e42458816030c28c85310e3907b626e92f6837b06f404e41db8dde2de437b41d7866a1d341ba87e71b05075601180291d89046608c81cf83ee07c467d41bb80463aca0d7c1871539063e223831082f7137c5a240118022079c12b818f00521d343f388770be205ec0759026831f0b145838fbc825304a4177417b83b640a2093c20700461d346c540e18cae179402f840b01c213c42768329035e19249af86f4807f17c48b9401184ae049c051803f202a090c19a845d0e923acc101801105de23941de85ab165d049e09380a302f604fc123818f00464c242f884171d6d063e44d85f10892407a0bdd00b0486186c64d412f8faa2f02093c18f024d04b600c8ac8824f028c013874d0faa06ec716411b96ea13641f78441113500fe08d812d007e4054093869b1d65049e0ea8f48807f04b408d80a30d363904093815f089e00fc737412d823604bc051869b081604b401193091d6104b63a5922102f604b47a3417b8e9648840bd8509039717c4806417b825a402a097c11b0146009c3a592210e9a1f042f8812f025a3e52097c69b025a46840978f18827f102c984412da6d621b208dc0a3023604b47c4916f1ffa45ec013813f000104b60bd812c831f009c6b0417b9c1a3fec7ff844f1496204c09fc76923d104b67c38f45004e1d4440e8a031f19046e051811b004e04b47a49009027e31f480a413f827e40548f4876f23c904fe2a4855110fe112c6bc8d7d0d9a139480a91e904961dac3b687690f7a214c40981d10c46189444182cb0dd104b601380a3027e3d1c1628555177a20a441887b90fd204b209fc2c509be30a43c287870f7e1f9c096c1cf03da0aca08dc0a30ea2046c3478f9113e23e6a046c7510119046e3a5922100021e0c3a687e709be0b1408d4119858a04b2051c0ed0232028c2b041278be23e72051c04702f6028c060c13f14b9028e08c8a150232028c0bd81271a9a11940c780c122f5063e0bd811903ce) (ReplayFast.packedGroup 6 0xa0602a81ab05020bf20b0c07f02c2413c0b0807f059a411c091904c859b058403f80551d05058603f805100d60584166906d0246422a166c1ab212e083e1138f5a82c301fc028806b02c203bc10782cd024636c481d42eb8bde423a166c4b5196a0a46162833909560ad2107d073024642420b0c055034606ac16d85ef20820ce41378d2905be49fc1208f5c80ff01fc0b08fe31fb6083c0918fe0841f0154713416180fe01440358161200240ac10782838246407a107c055035640a41668f4c82c3014403581610a2a0e3c5dd416180d6014403f8161041e048c2f79022841f01fc107416180aa068c0d58161050317bc7a88227848249fc16f858882c33d4c8178fd704820bb4919407f80a201ac0b0807f1d1a441c11381232249089e02a8e892259076e1628339140106e6012811786721d3408b4161804a0584077807f225e0304857416180aa068c0d58161225e44d414890ae82c305848e790ed02f30cd47434161804a17bc21a8fae80a301ac02f805102c203bc01c8179037234ec012874b241613bc19c8b768397017c62541b983963fb20b0c05f00a201546254117858a089a028c05f00a203bc01c81172226412419a8e8b1fb9045e02880ef1b6200e2084cca303f9014602f805100d6015408b926f00aa017c17583f707f22fe41fd89eb09a2136408483d3101205842f784c91f29058637e8f96822f017c08b91131fba3a3488c414f866e2c7a08bc05500be045c0128316822f01543a687e7022e46a44a791aa822f17bc21a8f9680a301440b0803900d6017c0a782eb022d053e02a805f029e13fc54583f917f219444f584d109b20c5c0dc814f09fe0fdc1fd802527c61d3440483d318b645d20dcd113222e0cd41408fdc829f0c5c0128e290e9a1f5417691a91c4a46ba084d1730bde45da035c0ed00d502fe2b486130cae524c05f803105fe0d7c0ed814f023d01ae02f806b01de00e40848325064e0094060c26f06e901ae060806b00be0c7c69d8321023245241418f7880d7017c02a8317001e195c54580c100be01ac175943f09b2030402f802503723da48818c67222106e6012874d03720b4e60791a0837309bc0128d070fae19c2060c05f018206e4077803906520c7c19082d30a2a0cca169c05f06420c7c02f80ef00720b4c199c3f9064a11c46d64329818206e4028c0ef0072002402f8109064a0144193cffb0246402a028ce4f00a10c968b9812323410426833812320ed0146714810905be11c494381ff04020fd402889f316e506e602a805f018206e418f8325222e17cc87a4325864204648a48d09228d0c867f681191fb90c7e824811920b10b4e27f82d3146e109482c42d39c520b4c176914c8373030402f805502c206e418bd00d062b17bc80841b98072195c545851109fe017c175810908e20fd420781b885d728dc2f7907883730e1c0dc42d3823217cc88b4291866a0a06176828084ff17bc779409981323c4213dc0e907760aa4a0787fe84b717c47724211859243f2102c27b1f9102662f78f0c80bf084402f825b1f7d017e04c865504220814524805f052109c632a8515021a37f41fb409981322ce4108c2eb042209c404c84210be203841694271840a0264013874d0f8e179c1384211842209fc17586570132009c17cc5f103b90bae04c85f105d60be404c84b504ae1e5402a42f985f20bae18a84210622026432a82eb004e1d343f382e90be2017c999918c85d7009c175831686370ae4112427185d2089415c8270862f009c3a687e705d217c499991c2862b02642f882e38be61c048e74271804e380a102c09902320814508425b8be20262102c09904b6046417182050842012c01c8027023206243a3925f04e20c5402f910684e3009c2398270862b046432b802705d617c4892425b85c604e412d43118a2a043435f42e385c602646698099199a0b2a12dc25b084204f602f813c84b7096c17cc2cb01310b8e59c809885a7422c645906c859717cc3f2410d8a2a0fe45fc810c852302642f882f92001096e04c82e90be600a412d427f85224d9212dc5f123962b0489642118be602620f7cff9004a41920eed18f05d647120cbc0af1fc105de8298a2f18e102ae3f387d5066e08cc15a8237032d02660558099020f045414980b3a836085c0fe8395160a09fa04cc0ab1492108405980e10c3e0264249913d06ea42c4025829e813302ac524861f0cae1d443a382eb103a497c82e8ff122b607bc1378d0708e630f452a90b7016a08dc2208f7d019a018400b8098816702ac0598a490c3d02ce05990651f6a0cdc58f905e816702ac52485e70ba202cc3a5874724164774083805f0526450c19b8b94820f025c8a181771ca902ce0558a490ba22cdc05940eb802e0582059c0ab0bce458473383370e9a39543ea87e705da08cc15a915f046e0ae414981e4815702ac075825d0842038432b80b3020e3ecc75f904d208e007c17541078166097421080e1096a041c5c58c0f05a61d32083c25d0d9a3b248358fbd003e1d1c9d9925f088e422c58f826f08e62f7419a833103ba02da059c25d084202cc17a874b2416041c01c83350e2a0dd2083c25d01660bd421080e10cae03bc02581070cde02bc8854107a76213fc02580b304ba3bb49b791288167097421080e10596084401c85f9066a041c51e80b32309))) (q (ReplayFast.packedGroup 6 0x38405e405180be0144836811f027601fc05f9093212e0cdc12a9373209d047e0539079207a0cd49b9904f1716422a028ca5300be047c16a812300a204ec05f812505da3cd461191ce824b04940108229267a0b248e641259e6e0cdc9b9873718e23bba028ca5305aa048c02890eb23963cd419a802126e6215c896405194a60b5409180a700a2013c98f8f1880a3294c16a8123014e049402894231e56470c89292ff18b5048e6a4823e823f029c02f804b0ca2047c0918f35235200840ee412380fe048c092c125042e4dcc1f081a4824b00e419a83e123fe080c3f387df25fe1ee42c38eee823f178c11f887d15b61b1c08f412380fe012c0de825d022e0c9208fc27705f5045ea1190e1263e3caa02fc04b0246017c204828b017b1bd408f807f0601017e02f80a794a6049202fc05f024602f4053807f022e085ca0d82df06320f1c11b85ef0b12427208bc5ef02ee4272053d04300720cdc9b9409f82a2027a03fc0ef060e012a02fc11700fe048c30a80a714a62c1412e82d5027a01fc2f7813702c2017c1638c71235e2e2c8e44161a32a46241d2919280ff03bc02591d90bb601fa0abc0211ca9045e09180bd14a62c1408b812580aa09440644117807218542f38217283606d408b4123817a02fe05f804b00a200e409293b0822f1be453c40bd822e048c05e85ef20fa427409985590c6618dc2364123822e038408b80bd024504f62f3821714f1048e32b804b060a17bc8388123211d045e09d804b090638d428883be817b04ec05e8117023f102407182d50bca102c7408070822f038405ec0bd042e0f82086cad523c902f608680bd0bde04ec02583351b6244d488b813702662ebc2388cfd095102f608685ef017a047c09b8ca9022e46bc79d8021058a04e60c893b2826f3a4489a411f8096058c08f9135222e3dcc099855902ea18dc037411f9952045e63d8fae817b465461183e1043e3c4202ec0bd00b90436086805187060142086c05104ba043409185ef225246947978021058a1a3c9d981911f4d043619a85ef22162f548c44107a3ca112c90240b3813a012a02fd1ad22622e2c8e34051837a012e025805f020e081402f804b00a23fcc1738fbe80a3012c059829300be01442f38a49021a3444153410d8be23ed2059c04b00be13f4025805f0555012e025805f0166041c6fa903c8167017c025805104ae417c0608a490ba5022628f905680bf0434059404b8112017c28a8655009620dc59983f8821b0a4c08a80508113041c059810d0112017c059810d004a045c82884b8822f03048b2410d8166041c0bc8874820f012c2b580ef020e20ec57784d0820f012c1f1850b0a22032423d842c816702cc028405f8096017c0bf804b0062047a02fc04b0c262244028404b80be012c083810d2021041e025805f00a2041c08b410d80a2179c28a865505260c4408682710d56078c1b586c305ad012e02f8051020e012c09e8c4a8097017c09b8843026e017c09c804b009e0ba43d1413980a2041c0e5413780a22924083861f00be4524060804f0096312a08bc5f31fd90146028806b03020142035c76107ee0fe424081be80ab11ec936405180aa01ac7df806b00aa014414984fd00a20a4c02a806b000a000c02f900d05b204dc814902b1fa60ce48ff87e725fe0af2035c05500a20a4c002800300d644b4827805f22260b64744912e80d70154028813900d60a4c6fd406b80a2015409c8003000a055c0b0905f022e15ac03f85db063a2f9c240806a822f001481e8117003e3b2c01b820e82c3001400182d9212d055e02f90788273333402a813900a2055c002800305b2009414991cf22ca06e4875807f0ca2472c3a68c5a82af3a240288005000604e416c805522ce055c09b90ec82af0bb4714822b09fe0b1c5458651239904e6028829300be312c02a805f004a1d34169405580a2015409c82931c4d04e609c805500a217bc149800500060b648178bd3204504e602a80510526017c18a405580a2015409c85ef0526414a09cc005000604e41498025029e0b6473241398526017c6e040558be2014402a813905260a9209cc051000a04e402a829302ae17bc1758297074a0bcc84c80c10ca201fc820415780a204e4002800305b2015414982da82730154028829300be17bc83e406b867e032428584d080ab014402a8e8d00d504de151807f850a0f8c2b58a8b29261354288842f04cd01ae2f782931a12472202ac293000a000c02f82d90bde34248d2405180fe01ac0288055225e43ec82787011fc501562f8859d1d0a01542e2405180fe0144035816102ae04dc1419000826f03bc25a81390346048c09b80270522076c3ca429181de41448704137a17204dc82f41a3a27a431c828906c8273459c09c909682af055c7f980551671055e0ab8c990522068c85c4291835631ec7bf4157a2ce0a44876856b02ae17cc8e7429180aa10948e74139804e1d2c9058877239a04e4171416180fe058414884e7024617c47f8429182c201fc03582cd0be203bc7468291206504de19c8025026d0b3607785f103de030485f416180fe058402a82ab8be228220b0c07f02c2015474685f105490a060688d9082c301fc028806b034601540b08323217d05861378375004e0aaa03fc07f02c23ecc0b0807f1f7e058403f805100d60a040778db11f61) (q (ReplayFast.packedGroup 6 0x44820dec48307f20fd429785ef221606e664f81b580aa03220d7d1231bd644320d1c1a3157a34da0d2c023004241120d1cabd2232013c774822903430084824417fa58a05fc32c40a5876202920c8c14f06e648da0c5cef5029e3aaa0c4d10d029e3f6a0c0c44f267105fe2f485c908361b14038417b849250820bcc4e114b105de2f8904482eb17c487f415d8e9e05620abcb8121e504ee162817a821b046403f4109804603963a8815680ff0574210807f02ea3c0c09d80e5030a045c02593650dea2b2409f84710b56006401c82c51f0604247fb828b20c609145a284e122d1042699f810d021105d609d8ac90032057408b8175053604747d74175822e04ec210813f00722b2400c840b07ea11c49b284ff0fb2150406c415d82ea04ec08b814926ca1bd427f847102ba24040bb415d822e04ec0ba936509fe05240ae8caf28d1057609d86f508e217bc5648019058a1ad440e815d11063eb20bbc11727d641920aec11727d642420a4c5ef02ba05220bac5ef084201fc77f815d8276045c16286b502af20c440e840b26ca1bd427f84710976109c26c844112590366072818501b2087410c816502de05c499782610de504ee08c813a82a3137c603413d89ba397209dc139027604f40928116829302bc8ad413d884201fc184413b852a04e608b8d73025d04de7a2813384820372097d38d048646142f79188824f0cdc093412984de11ba093c5530e261f4498981fa824b0b1426f86e51aa61e245c18750823f35cc78641178096045c210807f1dd6047c0258117024a1bd423881271ed64ce4227911a824f04b4092c04b022e4414210807f1dd6446c22493b3023f00848254117884201fc08b811f024e108403f8117023e012c82d92ff0f822f1c8a8411f8096046477d4117822e012c56480190eb24e3208bd39b022e012c8bd83e51f360b1484080210271045e210807f0096045c7848ac900323a7c08ec2412719045e210807f00962e2c790410d8fce2f42084c01f086206bc91c40f9a5fe320a071c04b19064bfc82540a7958e1af4740872c80d70ae4058405d8bde406a027ca490021013627f81d880231a6c03f8011099601fc008804d1c8601fc008804d009e45dc472841709fe419c1748cfb1942080c5909174809f17cc008404d8096443c43590748023004403f804f0096017403580e3009901ae02e801100fe013c02580a7009b44dc87a8193009a3de4120806b09be2d0a071c0f901c6445a07ccd7301c645da053c687014d0176008807f009e012c8b79145221e46640258193009a03e402e900881f3012c7c8824126ea1f343dc8c34801b00342e540ef802a103427985cb095a09ea06ed2c714c501fe34d8a4901f203bc06e807f0096064c026811901c2318a07cca4900fe012c2b0804b0be20b14112908281df01fc08c8a4909b501fe025825d01de064c06e804d01f201fc9c040f98096064c0268f7b0896454c8a8824907b23fbc032800f002643dc9da8ce481bb004406e40ef84ba012c89c80ef11ca292489d8b2509fe43cc89f859f178d03be12e829481d7090411940e391ca2b6c351812281c3112c9c040c580ca012c1fc80c50342486206eca49007102b6025911c80231a6c008409d86722c62008c09d015a2924008813b00961992056c09d002202b204ec09d066a075c05fc1f703ea34a204ec0bf013a0214008813b009641643ed854c817f004412e9136815b2924881409d882e004402591991c720044025919907ee012c2f78adb02461a8c8ce40118d36339c5248010805b4f843ea40118022027402e804b032600b422593b3015a17c40f88273223902b602580ad21ed00b60b1802d009609e42f88f7a815b112c12093b5025d0176472841705de017456d409d809645f45db8572811f012c2a1913880232924008808f19ce02b404e40bd829202ce07c87ac815b0ce402580ad1fde0ac47dd40ad8ab2012c373905b004e04a204ec04b203a095c8ac408f813a0044201804b0276023c80e924906723eec4fc8adc811f012c09d808f2482448c19c832a811f04ec0258579016602f419c813b0bf2023c5ae8133015a062a05ec04b074e4222059c04b0ab2422401284550f824ecc2118b5304be0422053c04b04350276008804b248a339c02591831ffa0ce467b90688023339c02588e505de13fc238825d013a00447ef911b209643dc2248189004a0ba408e84268023012c04e813b0022454482d8d8916f5027689c8119220901fe9d38dd4806700cc3f34051840e161a025c0510a2a012c64f870680bb087c43e87a700b901ae16290f480a301ac165807f00d6014404e82e9005217c472a91ce813b029c62580a701c2195c01482f880ff17cc035c0a700a2012c0359063229a02748b68337016601fc05f9169228202f478180210542211407590fe8167029c831914d013a45b419b9165217a15640599141021a3e0c06e8f03004248dc31b923881bb012c529841701ba058a059c0e3017d02768a6804b0cae03848af9141013a0bdc781406b80a24dc4028806b016502fe0258a53017d03b6162821081670bb405985ef1dfe055c8b340bf85160c0437a406b81da038405f807f00d502fe076804b013a17bc08b9148817b0574077804d00263e0c3f690fe80d74ec456c943e80bf008c0e140518096014403584090516) (ReplayFast.packedGroup 6 0x29a033c08302ae013c0338d73058a05d40bc8191066e154c91184d909c202947878c23161506466b9818b9e2641cc0bfc021188105e6162804f1e0e419c8bc8337056a1f9c3c38de309c216e4053917482eb0a2c0b4cc9f0bfa03220abc067021a020c0ab8bd317ed055e02791af1e3e4fac83f4083802a019c71a8483033213fc1fa83fb172e0b14041870317f64314024918a810713fc1fa83df07b627542a08c95097d005600a806f993e120c1fa8e350a5e06d2033c00d225e019c02791131dde154c72c8021209d019e89784831c6a0fd427f83fb009242a400a806f172e441a024cb030d4e20ac16f91dd0e79005671a848307ea14bc0338199018a50cc024801515be146404180b90ace05a20a8cddf2331049e5eb91b6824746445e9918481fb46c45e991bc81df45ec5e9918281b317940bf80bd8b921b0420d8070816f065c7f340858bca0a2c205936500f701c4298885a80df2bc4396401587f201ec90c400d80960054027800d0c26028c04291d9084202dc037827d21ee049c137870f00fa13ec0768bec816f013c05ac12311ca1b6c2de8ada810b1a6c00a408195e2103423383f707ea16ac0bc83dd07d101be19080a31fb1005603780150102021412d8117084205443a8874b0e8a20243c28771142e2d64239826f17ba2c7c05b8039016a1504196818702d605cc2f88157024e03f2042c081002a01bc08b8085017a09bc2398421022e100c01c801f17ba48dc3a8874b0e8a150419687850ee202dc0c3816b0bde03640778ceb221503660b98cc109ee02943a18ceb144a411a042cfdb09be342c7f04081802a01bc040825b022e05440724081802a01bc00681170842102c2f293650dea04fc27f85ab0e8211c401c830309121f6430387390a821af406c4015810201bc00680151a6e028c0ba8613014635343878fd91dca43cc22090fd003e32ea00ac08100de00340c586db002a1d0c0c880851da63aac2bd8ef0832342947ef857b223d02160c8801f010a3f1a0c8c74d0ea233ac64190a083173f740598ee91b8a440a00ac069186615bc23880150313120436d80550c260c2c1eb8cc108261c1c39985d700e1005600e8015162e09bc7ed408180de020400641759fb23b94071909e8103179420583f5159211c400c808115e2059c38e83d710b502067ee8ee91ed2007c137808080df003402b806f008e02cc0238d370be243cc0938d0b21f101be02b825b00ae003402380b3034a039469b4057801a011c059806f00ae3ba405ecee709be342c7764057808e02cc05e8189004204849f593a50ea21e140ba803d0e862e346a99108807b0ec40528057007905d60ba91288313011c0599047270a41320bac0af221603bc68540bda206137c6a987890bde445c1d890490242378c5c682b9007a4452037c06f030a00340a18e97008e3ba414593650dea11c4776871d015e092422780bd1de501be0c2800d008e02cc03780e50042050c145840b26ca1bd438e84711eaa41342988249089e216c05ed37d0d464a6a04ec185028501be0c28143008e3da40d080472222011c0ae825f26ca080427f93cb2091017e2708b8c801b012c02f804f001a02f40c481750d3601bc7ef8c9921ed01be0c58193006e137c04e806f1e81062e0378fda831347840bac00d176e017a05ec0bd00bd003602f800d215e02f40ba4179881a0a1c28041759f8e0cdc5d88c99213d02f63bc804e80bf017c0068175248200e405981790072062405e8ee908e62b8475f41899fba052c72c41799dea3fa45ac911882eb017c0bc40bd8672155c00f93470e9a1d2c41887e70f3e02f455a40859fb602147d94151803e008c7ec414b85ea3eca0a2c3371c2d038e00f80c080bf038c02f80b3822e443a02fc0b3001a038c01c833902ea052c02f8144829700e420186652205038e006814b1dd642942f880e321ed052e0ba80b3001a054419c85570906019c71a84ff160620ac3ce91dd029608d40c38cf282a3120c85083f502a238d20bac175022e2af48874175801a02cc55e924100720ce455d8174828b3ba40a290f482eb4d9409f84ff222a1f440e3911681673bd4891800d215e0cd40a291010806446424186f5035d01be2ab8e2504de1f543e9806f105e482c05984bc828b09ac0119236802b007458b8fdb1dce3d9c00f8080801b003400a80e98842013a00ac0e9001a005408b91e100bf0514093805f09be3b9a093c4df21e503a600a800d022e03a4093814509b21d0c05280ef89be442a074d10d1dea137c82a93eb168a44d415c82c9198210448994015801a045c14d81171dea415401080e4801b05d40c5818902f200340dc83370322338c64c8025208900360348af1002a10340e0800f07da0fcc018800d01de03a436f82a90a721ffa0c5cfdd2232013c0a7801f1dd1062612e817982ee05e40c482f519023eca0c4c189034633040a7818b1fbe3ecc09084df1aa61e246f18b8d057210447f241a39c4e053c00f827e83133f6c0c4801f1dcd05e68918fe9221a371477a417795e21bd438e848107ae03220bac1a302f234dc0dc859d18320cdc241817709be125c0ba83f5193e330442841b9a2464434880850520a905e60d181b9221e440c26f9119222218545a0886f0bde05e488b9115190e28a20dcc48307f213fc1fa83fb0a5e06f45cb85ef0372)))) (q (q (ReplayFast.packedGroup 6 0x4074024801120263af47e2802101ca0172024c04b203a012402ecd73200d01260e0811d1ea500960258009004a0044037804900ba045c0438f1480bb0024012806f0092021c004802500de01240088d730c720cdc7838ac900320b145be8e9c8093012c0ab8d730096055c02e801f267e1d443e087e71062464420593650dea2b2427f8471003212ec26c892d08824ce47cc824100910176008804b02ae079c78f8f1300fe037c04c8ed100ba3ce2037c06f066e0a02037c009004a012c0ab8d730012009400880b9015e2b240e38019021a3e640948f1e804b012c004802504ba01bc1e4807b01020a3c7914081866e020416f820104be48dc00f811e80f7012c6b991bc80df0974037833704ba01ec16f820104be034411a406fa3223cdc37a806f04ca0fc48e64081866e0adc3f3933f023d01ee19b82b71a861f9c121933f1e55009602a825d00f6020419b8d910fa6222436b920b0bde079c15a82b7029e0aec15f82df004a08040ff944524fe2dac1bb8acf073608e417887eb0fe206c40db8a0c8103012c6b98f29211231d48db407b80f60cdc6c887d324161f5412e82b5056e4cfc90682df040207fc94389f3043a020404c8f0f0d7a193406d409981be1112040c06f013101ee12e8177051e3c4a037c0550096102c582885b0c96513406c4057803e033c021401d801a3f8a004c01d0012012c02b80b3018a061400e405d89c212ba02bc0090096064c0c2806f2736026a004c04b032600c404081670532012c01881670102064c0c884c30062184c004831d08f6015c18583d70616104c0384057809600c452780810326015c05a80a680af0994077918c803b012c00e805700ba045c804405d802201747ee807b1fb63f84224814b276501ee7ee80af01be02da02ec04b03ce017403d80c100fe330427b80a4818335cc7fd407b858a4b0c121902114be3ffa02ec0af038e043418b4057803a012c02b807b1ffa1b6c025901720320304126816700b903060258fdf1e9211ac06e4057803a015c03d86db1fb63f9426e8b1d19063f1c05a8d4d1d563ecc22093e680af02d400e807b0db6184c02b830b00c60b1435a8a0719820a6202bc0c100ae297c7a7843500423f02060c1372005015e7578a5f1d710076025801d00ae0044060811701663c5400f9127232d030600e80570022030407f801f1a46064207fcee71dd23bb422493b3004a3afa060c01d00ae00441478d7327363c2a02bc0c101fe012c02b40ff818202d402586db01fe1b6c091812f0272012c13281331d3d04e6619856f031104be36d8123009609942bd8eda8247012c792801f0096449c8d940ff9e4609948dc40c1818202d436d800d220e44ac77784dd003e33b2060c0b50c26030400f826501fe0c2c03185c1063a1c1c27f92d90a82062207fc6db003e03bc89391c281df4cfc3ea826f025203bc54f81670bde3e9a077d33f0faa09bc0948a9f03d50306053830b198235cc04c40a78db6029c52f81331d35029e7998ea50482341c766401d80960074053811700f602cc78a9199003e045c02580c10072054c0948f90814f012c00e807b014e03bc00686312226449401c81530c7e3dba077c00d1ddd029e053801f267e320c01c815301ca03bc21a8f9481df4cfc3ea9375025219c2053c1e7015e029c78c80df00fd029e0e3810d014d02be02585e526ca1bd439c8f1a810b06140c840818012184c578831d090206fc143407b95e2012c309815b0bca102c9b2865300f500f6270862a803b02040274015803a0054023803d022e465a01ec015008e021400e806f015e015c5c59075009e2e2c78a8121058a2f1c3e0878701fe13ac01e919a80df045c8b7401d802a0214023806f01de007460d809ba0d6306c027817f1e1500760378d73010a005402380af009e03bc2c5917120d63c2c201802104ea0ec401c8e59013601940b28541001e00740b740efa73601be037800d2249031660d819080df01bc9c28085032101be00a804700dd02be00a804703ce031405780ef236a05248cb40ef815e03140428015008e05445c5942f230103160578085027200540238bf7015e090c00a8047010a03149c78d7322ed03166b99066815f355c00a804724de02bc045c00d225902161458169010901be006911280930b140e4401d82fa007200ac015009205e4037819301dd01be0c9910480af003488e404982f2005402b80491836013c01c8c8308063c1c97f906680930054004805709060fd46da8e350e5a00540bc80571c6a13fc60d8565009208b202bc179002a306c037804f00ae306c04580b9009e306c19b863920ce3c1c16282b50fce1e1c6f184d909c202948ba40b9809e062a045cc1b025d015e02b910680df01bc00a8c1b02f2064424183f51c6a14bc004943323b2176c0188adf018a146405c84b10ace2d3421c808b02d60d0c1b183690d06048c2f78160832300348834179830a00520bac00d225d055e08b919e81fb0cdc07540f9866e05ea033c02102421c6200ac0670106005403380fd024e013c01c811720ea03e478a4127993e120c1df8e3481fb003400a806701fa17bc5e991b481fb049c86f401580ce045c0338015010703f488e401580ce003400a804f233e3c541628337056a1f9c3c38b7d1f22050c0a8916f20ea020c7288de2814f17bc78e40838bc6) (q (ReplayFast.packedGroup 6 0x3bda043c04f082a026c0e0830b007a44ec8a183a5164a44fa040c04b022e4512039c2c703d9010e2f791688077008c045402782ea008e02180230076009a021c043004e008c00b800f0222014e524804b00da0eb403180170bd6193435e80950166059c06083f1061e074c0298b111656337ca2084f680a7012c0cd80cb033e03c201dc03d000d003e0318155001d008e01d802703ce17cc2f88443238a0924524813101322ce4011817b008e0cdc8e7403b804e010c2f581670be201cc014803b1bce41b4040808708b2014c93d4073808617ac01385f102ce01cc04080870a0a137c6338de6810f012c8de91b1016e116405a4081804e17c40258f9d0a0a3d6a039c0430bd6009c2f8816700e600ec05f40739f1a006c060403b803603040214027804e079c6258043007602042f8806d010e009c027804b008601d478c919922e6143c26f907900e61042043c6151045020601d8017004e010c0f380c1189500ee02785f1004e040c025809723423e548cc80df22e5009e02180d300da005c2f885f3009e038404080870076043426f8043004e008ca0194111062471425d84ff00e9009e75b802701dd00ee021864f0be2044435e80750e4a13fc01d86ac810f013c06980e1010217cc0218017017a008c04384df014e50448e4830f05720352043c017008617ac05380d1232a021c18d830e817b037408680a701b23af2040c04300da005c2f8804b017a193c8be8aed1e4646c408686bd020a0254392802301021f1410181f90d5902f600b85f30096010c0f380db2806202442a80e7021a02f405384912381039e053918281c3043c069c04f012e17c402580e701c2008c06984df1cba50447d140d38be23e34069918481c33c340708ea281cf17c47ce8f2301a646c206ec0a71e25036e0538f28817b012c38240b3872a2bea04ac5eb048e078203ac7250d7d01b600b82230bd6093c04a81e504420b42021c5e70166012c036803d000e17c42f981e70086059c0238aed0886471406e8b38808717c452480751f5247348dc80431e6501d62f880bd1f5a3cdc0118074817b03dc7d191b100863caa059c5e700da012c2f880b301b604448be918d230a059c27082c908d24642059c06d009617c42f980b323960b2411282ca816729240b380bd1f1a3c340599190817b006c052c0bd08161b7a043c33720e501b62f8806d234e0b24112907880db025c08980e70096047407485f10be6179c052806d09be021c26f86cd059e2d6c000874b0e7e1e0c8fc883f2442152c54383d3097614740c791c280db1b342f885f3002e01b40ca918d0592138452680010e9a034499e8783107e1f54198832f03e62e3408086690cce0b742c6823d04610296366801700da45f405280010e9a1e0c8fc883f041646e416484eb27f619a42c68100810f342c043411d809617c4053902b232237e48de4113822617c40738017021a463408685f105920894836411381ce043e00b8ac8821b00f40cd410380463c6203ac0010f061d343f387d5059213ac65d9333020207cc03a823081ff194c55b40e78be2039c7ca91a10be2469c02782c903aa05740f9933c81cf012c04b80e680ff092422780010e8e4ce442691dd102e188c03f815881cf03a42f880ff01ce1bb48c2844b0fba397410440e78be2113c12480d302621bfc0ac81f503e64cf416480e71e4903fe7d18f9d270a3e32069c0232806207442a80010ed2113c124815d03022d9c069842881ef0b242758468812b005c04a40ef9e560b3c78640e79e5a0b3c78740df89be319a06ec4df0899036e2f6922d02da0ab206cc027059e3cc206ad091168a3cc2068ca0114ee508202dc48300b50316241869d018e0e6c31340c18816060a05fc74f017e462c1449190817f0cdc03b923704d6461205dc6bd250502e62258102816f008c025833700860ac491b826b2105010e011875110622ef426f84bb0b2200043c18a8710121d3444587e7066e4a740218545056a508436b82e505c20ff41ff82c104761fea039c2b906c1011611b82b903bd010e19b8a010e9a1f9c3a28765066e4a7491b942103d2011402180f700e60f3a05ac24900ee326437f40b380460cdc0bd9184815f1d2c3a3833721d1029e19b80bf066e39540f99236814b009c0dd409b806e013a04cc5f30bf5025612781e0810f009c0118eb4810309ac749407f817610a203dc5f11e6d01de19b8c8480df48044178429181a4b2a02ec04b0165016e578864280930714086403d8096064a00ac0150011007600e803d00960024738403d801200f4006c00d21f500f6024803d00b6028c0069113004e0644167912480b7071c66940558bd21062024c0490096002413e800d0e8613ec03e912b059209a45f64049809200f405184ca8093009c072403d8be234c201dc2df036500ae164803c8023116401d400984ba0024008801d001a021c7774009802200240ba4025866e2df2008c04b004a01240088bd32029004601280490056004402d812d1ae6015202dc2271d2a308c79e402b804a01240158d730382097402aceaf18463eda015c25d00aa039c0158bd31e9500ae19b81e70482044c07e805b16fa0b7c3ea87d305760afc1009287288a1db444489f304a60ddc567839d073601dc36b8b31177e287408780950f62332401580d50fe10126012804b0012) (ReplayFast.packedGroup 6 0x1c608a801480a7333c3a980a3002701c47bb805321e644f413691410482004c023828d001200449ba922b18d1004e89d9143074a03f400887d5164a004c77b407180a643cc13680392281014e03a807104da45040258053243901c61369141009644e403a807100a6004203aca491eee09b48a085e702ce450c77b913b01f2008482b407180e2450c3c5913a80e301c489e86130bde03fc8a04071809e3bdc036905727d64502036c0231dee012c89c905702424e943c2922100be004403884d9097613fc03a806c80e3008c89e8071053a0a7a038c0230bd6193c15c80712282059c0278ef720ae008499e82df017601b2038c02304d901be210804f1dca01bc04b8ef680df108402793851df900d6210804f009200d412180711b4e01bc77b40718f82214c0e681d10c46080c163863d031a0042037d2ff009901a608d804080cb11c403c8231019a02a412f80650011019e53d86088087179c2058a2115e201c429b80c909021bd201bc32d02de05c40b9818701f60abc033403580b64e9a009c04b038a005497f808720ad00468b180371e02010c00880e3001100460259155006a01040088f81038244fc2418e3507ea13fc90e91de802300d402080371e02010c00990fd048204a40048483008e1bd48b5915d227e004433f4035802643f401b8f010086012c8aa855500d23e0401a813f227d00d60838273006a0232034c04300964554096913f243a0e248ae4037806e1a6c89f40378096455400990fd183603a402080371f02090403480091a0e4182034c0e90ef2010202dc0390091010e02d801321fa00e4021405ba0c242ec00990fd1f02090402d8d07001201a40108f011956013a034c01321fa3e0412080ed23d5016e7c0916b002643f40768024803701f45f640138026006c020861301fe010a00dc01b227e016c05080e91e02012c8aa8c1b033a3e048ae9061004201fa02dc0a5009645548ae8009003644fc00f82ce803717b400d804b0bde01a48b440138156029c004916b0026010402d913f183602e40ce8f8080b7004c020806f22d5004e02180a70012418402d913f1836066425a921d227e004c00b8f011f020084633915c8157012c8aa40a7a2d60514052ca491e01028e6af804080af090c3104041814a43d4020914b058e028c7bc8c79009e015a051c0a521ea00e46254041814a43d402080a3226d02960208097226d028e05187c1178e451a051c0551df24bfc82c4095803e0022045c2b915710106027804b228a022c1e490f50082451a045c04f1df2012c0929144808344dc26f81c518363be4020819d1ef2015c633404189be0024020801f0ea2452c0008c670e7e20c44389395059232dca0a87830b22022a02bcd6520b10106004801f008234148a44041803e1d4441890f5012e44dc5de84df0976164427f880900021d8c70a8e11046e025400b8f79019e08eca1a8057079e0104189820d08ae114c0958c8c812b1d2c3c285eb03ca0ae46f1905880d303040524063a28a11248a840099fe200247f580631fda012c9c28fee801302cc004806301563fb2031c063014e3faa031cff100d2006c00e8063012901a62f2806900962c3c0528ff680d32c3c0608ff680c7018c2f38b0f02ce3fda031cb3b00c63d0c00e86130ca6056c7f580a3029a01a40048c5f1f91018e30980630146051c7f540b39fe61a6c205809701862822055c0e91d5a02ac1648b451f6902ae02584e11fdd029e1e4804b1fde028c03489dc8147012c7f780a31676029c3e087e7029a002426e8e090f1202ac00e8a491d5a0b246f18fb481570b1c90681d1066e09046608ff906163d0a053cb3b0146012c7f780a7029a0022053c82f100e13743d440a39fe628247f886131ff22f4c07b801d0012028c3ea807700a63d0a051c04b19d23fba004c0a30012288a051c0231fea2bdc5119003009640640048fc1149239f475c409f84262c6c0ef40998046413c88385052239022e0a0810080f7008c0514073a2a6306c89e406580ca031a01dc5f30075009e2f98023004e071c25c4027804e1a6c03d40279c62009c103807326d61862039c04b0d36009c8df81a91e5101be055855300dd0136043804d00e6416404c90611492022c14690648117415c045905c8133415c04c80f720b9026682c905f20ca184c2f780ff20c501ce82b905d00964e1482d404da0ae012c82d904520ba013482c80490892090c07a807320c1013682f824317a64194309804d23b23ed430f8d04809b012c82d90571836026c7ab8459051a2394026906081173b04025905b09be2f6482c905f18360cdc5e98e17208a3ed471a819909fe005c44984591ead021e34d80871f6a187c04590590382417c7ab826f02ba4172045c0870d36187c02580e520b5021e0c281430dea025c7ab84710906411482c905d1106296c5e34039810e00e477e905d011604b489d408b809604ec8a84039825a021c045803920be00846184039810e022c0e280390132027c0408c31004241649c29056813f327c0308e350906143c1fa80c9058612c45688439018a027a04cc2430096187c6828feb1fde02647f69411026a34b204cc1c501323fd412683a502ce3fe204cc28d012b2f4c7fc40398486071404a8127007232b464d802120b2418409a9056812b187c64d8d051f91022e0258efb19a2))) (q (q (ReplayFast.packedGroup 5 0x9400c8041006a397468590f900b63df2023c04b001e011c8a0805f002201ac0078019009e00d402b8ef680bf003c00c804f006a3bdc1648057968a0132023c00f04d900d60258025001e0064027804109b2487426f8ef7227600d48798891227a0a7c3278cdf0d7a1b8435f86ad09fe0b7c9a1804c804b012c0078019009e010489c8efb00c64f6c026401b8042013200cc04b001e184c023827d0032454c27a85ef0e1e455c008921d09f6194c1648ab700350066025800f00260064146921a8033011c004800f002601a41648d3f095e007c6748d530fce21bc3c49333056a199c02f869106f214ac22f400f8032010404b8081009e003c008800d01ca01340969365004213fc74c8d1f1a364e54417806c8033003c04b80ed001a1a6c20581c123b6187c02b91ea801f012c012800f035a010404b800d00320122039c04d000a0342012c019004a025c006402580920b1401280410382110a038c04b19720052036c7d50f82300406b80eb098a0c341a7837b0fe901a6146801080cf015c5c24065a49e024c02b40378e96482c38a92368057027c2f3802b14f61dd433a4005800a00da02ac0050135010e00281aa807b00140cd4031800a05c2015c21300cd00a6025800f801e00a404b91008053003c8ac8029001200ac782861d00aa0042014c031001e00a48ac400fa286003c8ac4031809645640189143001f137c00740318062010c8804031957a00248b390651a124582003c005000d00a604e8f8526ca13fc01480110b3e31a2014c1c50082071c024400f801e4404025915900524582007c0310022003c7c2900f22da458422c824b01e62ba2018c04b007a003e018800e80a7012c058403da2b23e1409e80411cc2419470e8f0505de120c0f787508057007c015800f1f0900ae09491668033025c0e3400f801e00f48a1400f800a00640cd800901363c14025915900a642fc01580110bd2003c0344053800a054a01ec04b1a464562018c00520ca07bc01081631e0900a600284df005250446338041000e3e12014d065004229247824005800a2b2403e8029007a306c0388053009e3bdc0108031096a016472c913680a700a401e8c1b00e2004a018c071005200f460d801300e200a401e8c1b0062001489b806d00ca44ec85880530b4e082c879406d805201c401e84b500e6306c14f406580e200a401e8c1b226e44ec01a90f3009e01f477b802125fe1d443a3806d0faa20743b58f77274e092403288828053008c03e82e900ea00a4162933c80eb00f460d8084807b012c01e807500f206142a1407d830a00f40448071800a012c0384079830a44e203ac22f0029) (ReplayFast.packedGroup 4 0x400580230012045c1e48ce90fce003415c80230be200ec0298258801b008c2f882b305d2413a005c119000d0026004800b009e00341a9800e801b002400585f10046444a005c04b079217c472180988013012c2f88023001201ec04140098096057a000c0070be2008c00081190159000600385f100460024000803f00f6441c8c881cf058a002a000c0070be2008c0069113001a001c2f8804f020600043dc800f8be2014478c400d800e01ec013840b23b632640038023003a17c4162840b0d36179400682ad1f7e3adc1748064801b008c00e8fb901263ac2004c0070232008c2f89107004603a42f881091ddd001e025800f0032001c047801300b201040278ef700363962003c0190052001c02a83371492019c00640078096001c00c802900123bec8a88f7b003603e2004c007003200a400784df00123a647be844301ee00440298d5301160132004c4df003200a40048efd1aa6006c3a8400980ee11640164007803200a4004801f04c62f4c003800c803f012c0048019005201040248cb300ba3bec8a885e7002e069c04a80ae80130064014804b007200342f38017021a0024057801f00863bec0378040803300640208025006a011c72e804f00ae342c77e8f7d002e00f4004801f16ea1cfc85b85410bce01840394057808e)) (q (ReplayFast.packedGroup 3 0x5c10b81fd04be08547928f9f004205748d940038096001c0008071002a045400b821703fa097c01782150006137c2708f0f1f1e00840ae86ec8007012c0038001002a506c16f80032666332c650920b02161d2a001c04b000e00040388015022a000c10b81fd04be506c16f802f042a00244188d53097a3c3c2a0802106ea00dc00290c88013179c00440078096000400a8215042e00bca0d82df00e22c2c003804b0002005408a8003042e07f412f941b05be00bc2f38d29065a0cd400488311aa612ec25e903509fe15041fc878d006100263a987e904620114159400780963b1c8349085059200cc9994001800e) (ReplayFast.packedGroup 2 0x96000400a82170bce506c0fe8395000600ac17d40038096000c0038001002a045400b941b05be085c0178215000a0b2499987e3241647740048f8901223a7a004c04b002a085c0fe825f042a05649d28f20800b012c0388015022a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42369 : (runProg 6 (evenMask 217) (s42369,get4 s42369 0) p42369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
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
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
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
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h21 h25 h50 h51 h57 h67 h74 h75 h85 h89 h99 h110 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s42369 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3633,(R Z7133 u119 119),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z988 u67 67) u115 115),Z4762,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R Z1842 u35 35) u52 52),Z5554,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u116 Z2672 116),(R Z6386 u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z283,Z3864,(R (R Z7378 u75 75) u118 118),Z283⟩,⟨(R Z1199 u119 119),Z4957,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u99 Z2014 99),Z5728,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2996,(R Z6688 u118 118),Z2996,Z2996⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4182,Z7500,(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5132,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2192,Z5895,Z2192,Z2192⟩,⟨Z3180,Z6815,Z3180,Z3180⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4466,Z7752,(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1577 32),Z5305,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R Z6150 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3399,Z6968,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3675,(R Z7164 u118 118),(R u1 Z90 1)⟩,⟨(R u116 Z1028 116),Z4805,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1871,Z5588,Z1871,Z1871⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6434 u119 119),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z300,Z3885,Z7401,Z300⟩,⟨(R u96 Z1236 96),Z5007,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z5760,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3032,(R Z6726 u118 118),Z3032,Z3032⟩⟩,⟨⟨(R u10 Z567 10),Z4254,Z7550,(R u10 Z567 10)⟩,⟨(R u96 Z1450 96),Z5163,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z5990,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3236,(R Z6864 u118 118),Z3236,Z3236⟩⟩,⟨⟨Z765,Z4534,(R (R Z7808 u118 118) u119 119),Z765⟩,⟨Z1624,Z5432,Z1624,Z1624⟩,⟨(R u48 Z2411 48),(R Z6253 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3447,Z7020,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3760,(R Z7305 u75 75),(R Z163 u2 2)⟩,⟨(R u21 Z1101 21),Z4858,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1924,Z5625,Z1924,Z1924⟩,⟨Z2844,Z6560,Z2844,Z2844⟩⟩,⟨⟨Z346,Z4046,Z7445,Z346⟩,⟨(R u25 (R u10 Z1313 10) 25),Z5060,(R u25 (R u10 Z1313 10) 25),(R u25 (R u10 Z1313 10) 25)⟩,⟨Z2110,Z5811,Z2110,Z2110⟩,⟨(R u116 Z3086 116),(R Z6766 u75 75),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z628,Z4330,Z7595,Z628⟩,⟨(R (R Z1513 u85 85) u89 89),Z5231,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2295,Z6042,Z2295,Z2295⟩,⟨Z3317,Z6887,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4666,Z7832,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1655 96),Z5468,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),(R Z6288 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3495,(R Z7065 u75 75),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3828,(R Z7329 u75 75),(R u65 Z225 65)⟩,⟨(R u21 Z1149 21),Z4906,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1951,Z5676,Z1951,Z1951⟩,⟨Z2962,(R Z6636 u118 118),Z2962,Z2962⟩⟩,⟨⟨Z386,Z4114,(R (R Z7479 u118 118) u119 119),Z386⟩,⟨(R u25 Z1362 25),Z5093,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u10 Z2146 10),Z5848,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3133,Z6791,Z3133,Z3133⟩⟩,⟨⟨Z660,Z4398,(R Z7626 u118 118),Z660⟩,⟨(R u32 Z1535 32),Z5265,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,Z6096,Z2333,Z2333⟩,⟨Z3343,Z6939,Z3343,Z3343⟩⟩,⟨⟨Z932,Z4737,Z932,Z932⟩,⟨Z1755,Z5503,Z1755,Z1755⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),Z6338,(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,⟨Z3555,(R Z7090 u118 118),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,Z7145,(R u65 Z28 65)⟩,⟨Z995,Z4767,Z995,Z995⟩,⟨(R u99 Z1846 99),Z5561,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6396,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z288,Z3870,(R Z7382 u75 75),Z288⟩,⟨(R u32 Z1206 32),Z4970,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2027 u119 119),Z5736,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u51 Z3004 51),(R Z6698 u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z520,Z4198,Z7528,Z520⟩,⟨(R u32 Z1419 32),Z5141,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2214 u35 35),Z5950,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3191,Z6841,Z3191,Z3191⟩⟩,⟨⟨Z735,Z4486,(R Z7761 u118 118),Z735⟩,⟨(R u32 Z1581 32),Z5309,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R Z6156 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3420,Z6994,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3697,(R Z7168 u119 119),(R u1 Z102 1)⟩,⟨(R u116 Z1035 116),Z4812,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5594,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u51 Z2793 51),Z6444,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z310,Z3982,(R Z7407 u119 119),Z310⟩,⟨(R u96 Z1244 96),Z5026,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z5793,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3044,Z6733,Z3044,Z3044⟩⟩,⟨⟨(R u10 Z579 10),Z4270,(R Z7559 u118 118),(R u10 Z579 10)⟩,⟨(R u96 Z1457 96),Z5189,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),Z6004,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3260,Z6868,Z3260,Z3260⟩⟩,⟨⟨(R Z773 u75 75),Z4550,(R Z7813 u119 119),(R Z773 u75 75)⟩,⟨(R u96 Z1643 96),Z5440,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),(R Z6262 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3455,(R Z7031 u119 119),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z180,Z3764,(R Z7312 u75 75),Z180⟩,⟨(R u21 Z1105 21),Z4875,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1930,Z5644,Z1930,Z1930⟩,⟨(R u116 Z2885 116),Z6602,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R Z351 u67 67),Z4062,Z7450,(R Z351 u67 67)⟩,⟨(R u25 (R u10 Z1317 10) 25),Z5064,(R u25 (R u10 Z1317 10) 25),(R u25 (R u10 Z1317 10) 25)⟩,⟨Z2122,Z5815,Z2122,Z2122⟩,⟨(R u116 Z3098 116),(R (R Z6774 u75 75) u118 118),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4346,(R Z7608 u119 119),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5236,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2304,Z6052,Z2304,Z2304⟩,⟨Z3322,Z6894,Z3322,Z3322⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4682,(R Z7848 u118 118),(R (R Z904 u2 2) u17 17)⟩,⟨Z1712,Z5477,Z1712,Z1712⟩,⟨(R u112 Z2481 112),Z6296,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3510,Z7069,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3832,(R Z7355 u75 75),(R u65 Z238 65)⟩,⟨(R u21 Z1160 21),Z4915,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5696,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6640 u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z403,Z4130,(R Z7483 u119 119),Z403⟩,⟨(R u25 Z1374 25),Z5100,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2153,Z5858,Z2153,Z2153⟩,⟨Z3140,Z6798,Z3140,Z3140⟩⟩,⟨⟨Z666,Z4414,Z7630,Z666⟩,⟨(R u96 Z1549 96),Z5278,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,(R Z6108 u75 75),Z2338,Z2338⟩,⟨Z3372,Z6951,Z3372,Z3372⟩⟩,⟨⟨Z941,Z4743,Z941,Z941⟩,⟨(R Z1760 u97 97),Z5507,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2556 113),Z6346,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3561,Z7094,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3660,Z7150,(R u65 Z62 65)⟩,⟨(R Z1015 u52 52),Z4776,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u99 Z1851 99),Z5565,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u116 Z2680 116),Z6417,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z292,Z3874,(R (R Z7391 u75 75) u118 118),Z292⟩,⟨(R u32 Z1215 32),Z4982,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),Z5745,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u51 Z3008 51),Z6708,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z530,Z4222,(R Z7541 u118 118),Z530⟩,⟨(R u32 Z1426 32),Z5145,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u99 Z2226 99),Z5956,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3211,Z6846,Z3211,Z3211⟩⟩,⟨⟨Z740,Z4502,(R Z7765 u119 119),Z740⟩,⟨(R u96 Z1601 96),Z5368,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),Z6164,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3433,Z7009,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z149,Z3706,(R Z7293 u75 75),Z149⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4831,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1901,Z5602,Z1901,Z1901⟩,⟨Z2797,Z6540,Z2797,Z2797⟩⟩,⟨⟨Z320,Z3998,Z7413,Z320⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5045,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u112 Z2074 112),Z5799,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3050 u115 115),Z6740,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4294,Z7564,(R (R Z612 u74 74) u75 75)⟩,⟨(R u25 (R u21 Z1477 21) 25),Z5211,(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,⟨(R u112 Z2274 112),Z6020,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6877 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4606,(R (R Z7823 u118 118) u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),Z5454,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),(R (R Z6276 u75 75) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3463,(R Z7053 u75 75),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z186,Z3813,(R Z7317 u75 75),Z186⟩,⟨Z1138,Z4894,Z1138,Z1138⟩,⟨Z1936,Z5649,Z1936,Z1936⟩,⟨(R u113 Z2927 113),(R Z6614 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z356,Z4078,(R Z7463 u118 118),Z356⟩,⟨Z1351,Z5068,Z1351,Z1351⟩,⟨(R Z2131 u97 97),Z5831,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3109,(R Z6778 u75 75),Z3109,Z3109⟩⟩,⟨⟨Z648,Z4366,(R Z7613 u118 118),Z648⟩,⟨(R u32 Z1521 32),Z5256,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2310,Z6074,Z2310,Z2310⟩,⟨Z3327,Z6899,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4710,Z7852,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5484,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2485 112),Z6310,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3521,(R Z7077 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z262,Z3849,(R Z7360 u75 75),Z262⟩,⟨Z1167,Z4923,Z1167,Z1167⟩,⟨Z1977,Z5705,Z1977,Z1977⟩,⟨Z2985,Z6648,Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4146,Z7488,(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨Z1385,Z5107,Z1385,Z1385⟩,⟨Z2170,Z5864,Z2170,Z2170⟩,⟨Z3153,Z6803,Z3153,Z3153⟩⟩,⟨⟨Z670,Z4430,(R Z7743 u118 118),Z670⟩,⟨(R u96 Z1559 96),Z5284,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2342 u110 110),Z6118,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3384,Z6956,Z3384,Z3384⟩⟩,⟨⟨(R u51 Z946 51),Z4753,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u99 Z1796 99),Z5531,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6351,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3614,(R Z7102 u118 118),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3666,Z7155,(R u65 Z68 65)⟩,⟨(R u116 Z1022 116),Z4799,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1856 116),Z5583,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2749,Z6422,Z2749,Z2749⟩⟩,⟨⟨Z296,Z3881,(R Z7395 u75 75),Z296⟩,⟨(R u32 Z1221 32),Z4989,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z5749,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,Z6718,Z3018,Z3018⟩⟩,⟨⟨(R Z534 u9 9),Z4238,Z7545,(R Z534 u9 9)⟩,⟨(R u96 Z1440 96),Z5158,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2238 u75 75),Z5974,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3232,(R Z6859 u119 119),Z3232,Z3232⟩⟩,⟨⟨Z747,Z4518,(R Z7799 u119 119),Z747⟩,⟨(R u96 Z1605 96),Z5423,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),(R Z6238 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3439,Z7015,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z159,Z3741,(R Z7300 u75 75),Z159⟩,⟨(R u21 Z1096 21),Z4851,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1919 u97 97),Z5618,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2807,(R Z6552 u118 118),Z2807,Z2807⟩⟩,⟨⟨Z334,Z4014,(R Z7419 u119 119),Z334⟩,⟨Z1307,Z5056,Z1307,Z1307⟩,⟨(R (R Z2105 u9 9) u33 33),Z5805,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3077 u52 52),Z6745,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z617 u74 74),Z4314,Z7590,(R Z617 u74 74)⟩,⟨(R u25 Z1485 25),Z5220,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2281 112),Z6030,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6882,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4642,(R Z7827 u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),Z5460,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2461 48),(R Z6284 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3488,(R Z7060 u75 75),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3824,(R Z7324 u75 75),(R Z190 u67 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4901,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1943,Z5661,Z1943,Z1943⟩,⟨(R Z2942 u89 89),Z6624,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z378,Z4098,Z7467,Z378⟩,⟨(R (R Z1357 u74 74) u89 89),Z5072,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2136,Z5836,Z2136,Z2136⟩,⟨(R Z3128 u57 57),Z6785,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z653,Z4382,Z7617,Z653⟩,⟨(R u32 Z1531 32),Z5261,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,(R Z6086 u119 119),Z2315,Z2315⟩,⟨Z3335,(R (R Z6927 u75 75) u118 118),Z3335,Z3335⟩⟩,⟨⟨Z923,Z4730,Z923,Z923⟩,⟨Z1750,Z5492,Z1750,Z1750⟩,⟨(R u113 Z2510 113),(R Z6330 u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3528,Z7082,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3860,(R (R Z7373 u75 75) u119 119),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1195 u85 85),Z4932,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2002 u35 35),Z5721,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2991,(R (R Z6676 u118 118) u119 119),Z2991,Z2991⟩⟩,⟨⟨(R u10 Z478 10),Z4162,(R Z7496 u118 118),(R u10 Z478 10)⟩,⟨(R Z1408 u89 89),Z5120,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2185 u74 74) u110 110),Z5870,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3157,Z6810,Z3157,Z3157⟩⟩,⟨⟨(R u10 Z678 10),Z4446,Z7747,(R u10 Z678 10)⟩,⟨(R u32 Z1573 32),Z5293,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2346 u110 110),Z6141,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3393,Z6963,Z3393,Z3393⟩⟩,⟨⟨(R Z957 u17 17),Z4757,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5538,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u116 Z2668 116),Z6372,(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3618,Z7106,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7134,(R u65 Z20 65)⟩,⟨Z989,Z4763,Z989,Z989⟩,⟨(R (R Z1843 u35 35) u52 52),Z5555,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u116 Z2673 116),(R Z6388 u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z284,Z3866,(R (R Z7379 u75 75) u119 119),Z284⟩,⟨(R (R Z1200 u85 85) u119 119),Z4961,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u99 Z2016 99),Z5730,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2997,(R Z6692 u119 119),Z2997,Z2997⟩⟩,⟨⟨Z517,Z4186,Z7523,Z517⟩,⟨Z1413,Z5137,Z1413,Z1413⟩,⟨Z2193,(R Z5934 u118 118),Z2193,Z2193⟩,⟨Z3181,Z6816,Z3181,Z3181⟩⟩,⟨⟨(R Z721 u110 110),Z4470,Z7753,(R Z721 u110 110)⟩,⟨(R u32 Z1578 32),Z5306,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R Z6152 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3412,Z6969,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,(R Z7165 u118 118),(R u1 Z91 1)⟩,⟨(R u116 Z1030 116),Z4806,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1873,Z5589,Z1873,Z1873⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6435 u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z305,Z3886,Z7403,Z305⟩,⟨(R u96 Z1238 96),Z5011,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z5785,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3035,(R Z6727 u119 119),Z3035,Z3035⟩⟩,⟨⟨(R u10 Z568 10),Z4258,Z7551,(R u10 Z568 10)⟩,⟨(R u96 Z1451 96),Z5164,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),Z5992,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3249,(R Z6865 u119 119),Z3249,Z3249⟩⟩,⟨⟨Z766,Z4538,(R Z7809 u118 118),Z766⟩,⟨(R u32 Z1629 32),Z5434,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),(R Z6254 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3449,(R (R Z7027 u118 118) u119 119),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3761,(R Z7306 u75 75),(R Z164 u2 2)⟩,⟨(R u21 Z1102 21),Z4868,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1925,Z5634,Z1925,Z1925⟩,⟨Z2864,Z6564,Z2864,Z2864⟩⟩,⟨⟨(R Z347 u67 67),Z4050,Z7446,(R Z347 u67 67)⟩,⟨(R u25 Z1314 25),Z5061,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨Z2113,Z5812,Z2113,Z2113⟩,⟨(R u116 Z3087 116),(R Z6769 u75 75),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z634,Z4334,Z7596,Z634⟩,⟨(R (R Z1514 u85 85) u89 89),Z5233,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2300,Z6046,Z2300,Z2300⟩,⟨Z3318,Z6888,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4670,(R (R Z7843 u118 118) u119 119),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1656 96),Z5473,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),(R Z6290 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3496,(R Z7066 u75 75),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3829,(R Z7330 u75 75),(R u65 Z227 65)⟩,⟨(R u21 Z1151 21),Z4909,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1954,Z5678,Z1954,Z1954⟩,⟨Z2965,(R Z6637 u119 119),Z2965,Z2965⟩⟩,⟨⟨Z389,Z4118,(R Z7480 u118 118),Z389⟩,⟨(R u25 Z1363 25),Z5094,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨Z2150,Z5849,Z2150,Z2150⟩,⟨Z3134,Z6792,Z3134,Z3134⟩⟩,⟨⟨Z663,Z4402,(R Z7627 u119 119),Z663⟩,⟨(R u96 Z1546 96),Z5266,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,Z6098,Z2334,Z2334⟩,⟨Z3351,(R Z6941 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z933,Z4738,Z933,Z933⟩,⟨Z1756,Z5504,Z1756,Z1756⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6340,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3557,(R Z7091 u119 119),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3654,(R Z7147 u118 118),(R u65 Z29 65)⟩,⟨Z997,Z4769,Z997,Z997⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5562,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6398,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z289,Z3871,(R (R (R Z7388 u75 75) u118 118) u119 119),Z289⟩,⟨(R u32 Z1209 32),Z4971,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2030,Z5737,Z2030,Z2030⟩,⟨Z3005,(R Z6700 u119 119),Z3005,Z3005⟩⟩,⟨⟨Z521,Z4202,Z7529,Z521⟩,⟨(R u32 Z1420 32),Z5142,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u99 Z2217 99),Z5951,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3207 u110 110),(R Z6843 u118 118),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z736,Z4490,(R Z7762 u118 118),Z736⟩,⟨(R u32 Z1582 32),Z5310,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z6158,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3424,(R Z6996 u118 118),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3701,(R Z7169 u119 119),(R Z113 u35 35)⟩,⟨Z1036,Z4814,Z1036,Z1036⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5596,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u51 Z2794 51),Z6446,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z317,Z3986,Z7408,Z317⟩,⟨(R u96 Z1245 96),Z5027,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z5794,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3046 u115 115),Z6734,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u10 Z580 10),Z4274,(R Z7561 u119 119),(R u10 Z580 10)⟩,⟨(R u96 Z1458 96),Z5192,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),(R Z6012 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3261 u119 119),(R (R Z6874 u118 118) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z774,Z4558,(R Z7814 u119 119),Z774⟩,⟨(R u96 Z1644 96),Z5441,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),(R Z6266 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,(R Z7032 u119 119),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z181,Z3784,(R Z7313 u75 75),Z181⟩,⟨Z1114,Z4878,Z1114,Z1114⟩,⟨Z1931,Z5645,Z1931,Z1931⟩,⟨(R (R Z2890 u118 118) u119 119),Z6604,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R Z352 u67 67),Z4066,Z7451,(R Z352 u67 67)⟩,⟨(R u10 Z1324 10),Z5065,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2125,Z5816,Z2125,Z2125⟩,⟨Z3101,(R (R Z6775 u75 75) u119 119),Z3101,Z3101⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4350,Z7609,(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5240,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2306,Z6062,Z2306,Z2306⟩,⟨Z3323,(R Z6896 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4686,(R Z7849 u119 119),(R (R Z905 u17 17) u50 50)⟩,⟨Z1723,Z5478,Z1723,Z1723⟩,⟨(R u112 Z2482 112),Z6297,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3515,Z7072,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3842,(R (R Z7357 u75 75) u118 118),(R Z244 u85 85)⟩,⟨(R u21 Z1161 21),Z4916,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z1972 u110 110),Z5697,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2978,Z6642,Z2978,Z2978⟩⟩,⟨⟨Z404,Z4134,(R Z7484 u119 119),Z404⟩,⟨(R u25 Z1375 25),Z5101,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u10 Z2156 10),Z5859,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3141,Z6799,Z3141,Z3141⟩⟩,⟨⟨Z667,Z4418,Z7631,Z667⟩,⟨(R u96 Z1556 96),Z5281,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,Z6110,Z2339,Z2339⟩,⟨Z3375,Z6952,Z3375,Z3375⟩⟩,⟨⟨(R u51 Z943 51),Z4744,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R Z1761 u97 97),Z5508,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2557 113),Z6348,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,Z7097,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3661,Z7151,(R u65 Z64 65)⟩,⟨Z1017,Z4779,Z1017,Z1017⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5579,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u113 Z2724 113),Z6418,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z293,Z3875,(R (R Z7392 u75 75) u119 119),Z293⟩,⟨(R u32 Z1216 32),Z4984,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z5746,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3009,Z6712,Z3009,Z3009⟩⟩,⟨⟨Z531,Z4226,(R Z7542 u119 119),Z531⟩,⟨(R u32 Z1430 32),Z5146,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2227,Z5958,Z2227,Z2227⟩,⟨Z3222,Z6847,Z3222,Z3222⟩⟩,⟨⟨Z741,Z4506,Z7766,Z741⟩,⟨(R u96 Z1602 96),Z5414,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),Z6166,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3434,(R Z7011 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z150,Z3716,(R Z7294 u75 75),Z150⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4832,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1905,Z5603,Z1905,Z1905⟩,⟨(R u51 Z2804 51),Z6542,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R Z322 u5 5),Z4002,Z7415,(R Z322 u5 5)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5051,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2076 112),Z5800,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3051 u115 115),Z6741,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4298,Z7565,(R (R Z613 u74 74) u75 75)⟩,⟨(R u25 Z1479 25),Z5213,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u112 Z2275 112),Z6022,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6878 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4618,(R Z7824 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),Z5455,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2436 112),(R (R Z6278 u75 75) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3464,(R Z7054 u75 75),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z187,Z3816,(R Z7318 u75 75),Z187⟩,⟨(R Z1142 u85 85),Z4897,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1937,Z5652,Z1937,Z1937⟩,⟨(R u113 Z2930 113),(R Z6616 u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z357,Z4082,(R Z7464 u119 119),Z357⟩,⟨(R (R Z1354 u74 74) u89 89),Z5069,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2133 u97 97),Z5832,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3115,Z6779,Z3115,Z3115⟩⟩,⟨⟨Z650,Z4370,(R Z7614 u119 119),Z650⟩,⟨(R u32 Z1522 32),Z5257,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,Z6076,Z2312,Z2312⟩,⟨Z3328,Z6900,Z3328,Z3328⟩⟩,⟨⟨Z920,Z4718,Z920,Z920⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5487,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6318,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3522,(R Z7078 u119 119),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z263,Z3852,(R Z7361 u75 75),Z263⟩,⟨Z1173,Z4924,Z1173,Z1173⟩,⟨Z1993,Z5706,Z1993,Z1993⟩,⟨Z2988,Z6650,Z2988,Z2988⟩⟩,⟨⟨(R u10 Z471 10),Z4150,Z7491,(R u10 Z471 10)⟩,⟨Z1395,Z5108,Z1395,Z1395⟩,⟨Z2176,Z5865,Z2176,Z2176⟩,⟨Z3154,Z6804,Z3154,Z3154⟩⟩,⟨⟨Z671,Z4434,(R Z7744 u119 119),Z671⟩,⟨(R u96 Z1560 96),Z5288,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2343 u110 110),Z6120,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3385,Z6957,Z3385,Z3385⟩⟩,⟨⟨(R u51 Z954 51),Z4754,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5534,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6362,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3615,(R Z7103 u119 119),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3668,Z7156,(R u65 Z71 65)⟩,⟨Z1023,Z4800,Z1023,Z1023⟩,⟨(R u116 Z1858 116),Z5584,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2750,(R Z6430 u118 118),Z2750,Z2750⟩⟩,⟨⟨Z297,Z3882,(R Z7396 u75 75),Z297⟩,⟨(R u96 Z1229 96),Z4996,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z5750,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3022 u57 57),Z6721,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R Z536 u9 9),Z4242,(R Z7547 u118 118),(R Z536 u9 9)⟩,⟨(R u96 Z1444 96),Z5159,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,Z5977,Z2242,Z2242⟩,⟨Z3233,Z6860,Z3233,Z3233⟩⟩,⟨⟨Z748,Z4522,Z7800,Z748⟩,⟨(R u96 Z1606 96),Z5427,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),(R Z6242 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3441,(R Z7017 u118 118),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z160,Z3756,(R (R Z7302 u75 75) u118 118),Z160⟩,⟨(R u21 Z1098 21),Z4853,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z1920 u97 97),Z5621,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2811 u53 53),(R Z6554 u119 119),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z335,Z4018,Z7420,Z335⟩,⟨(R u25 Z1309 25),Z5057,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5807,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3078 u52 52),Z6746,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z618,Z4318,(R Z7592 u118 118),Z618⟩,⟨(R u21 Z1486 21),Z5221,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2285 112),Z6032,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6883,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4646,(R Z7828 u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),Z5461,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),(R Z6285 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3489,(R Z7061 u75 75),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3825,(R Z7325 u75 75),(R Z191 u67 67)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4902,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1946,Z5671,Z1946,Z1946⟩,⟨Z2946,Z6626,Z2946,Z2946⟩⟩,⟨⟨Z379,Z4102,(R Z7469 u118 118),Z379⟩,⟨(R (R Z1358 u74 74) u89 89),Z5077,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2139,Z5837,Z2139,Z2139⟩,⟨(R (R Z3130 u53 53) u57 57),Z6786,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z654,Z4386,(R (R Z7623 u118 118) u119 119),Z654⟩,⟨(R u32 Z1532 32),Z5262,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2318,(R Z6088 u119 119),Z2318,Z2318⟩,⟨Z3337,(R (R Z6928 u75 75) u119 119),Z3337,Z3337⟩⟩,⟨⟨Z926,Z4733,Z926,Z926⟩,⟨Z1751,Z5493,Z1751,Z1751⟩,⟨(R u113 Z2515 113),(R Z6332 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3533,Z7085,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3861,(R Z7374 u75 75),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4935,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u99 Z2004 99),Z5723,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2993,(R Z6680 u118 118),Z2993,Z2993⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4166,(R Z7497 u119 119),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5123,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R (R Z2187 u74 74) u110 110),Z5871,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3158,Z6811,Z3158,Z3158⟩⟩,⟨⟨Z695,Z4454,(R Z7749 u118 118),Z695⟩,⟨(R u32 Z1574 32),Z5299,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),Z6142,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,Z6964,Z3394,Z3394⟩⟩,⟨⟨Z967,Z4759,Z967,Z967⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨(R u116 Z2669 116),Z6374,(R u116 Z2669 116),(R u116 Z2669 116)⟩,⟨Z3619,Z7129,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z7135,(R u65 Z21 65)⟩,⟨Z990,Z4764,Z990,Z990⟩,⟨(R Z1844 u52 52),Z5557,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2674 116),Z6390,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z286,Z3868,(R Z7380 u75 75),Z286⟩,⟨Z1201,Z4962,Z1201,Z1201⟩,⟨Z2018,Z5731,Z2018,Z2018⟩,⟨Z2998,(R Z6694 u119 119),Z2998,Z2998⟩⟩,⟨⟨Z518,Z4190,Z7524,Z518⟩,⟨(R u32 Z1414 32),Z5138,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2202,(R Z5938 u119 119),Z2202,Z2202⟩,⟨Z3182,Z6817,Z3182,Z3182⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4478,(R (R Z7759 u118 118) u119 119),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1579 32),Z5307,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R Z6153 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3417,Z6970,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3680,(R Z7166 u118 118),(R u1 Z99 1)⟩,⟨(R u116 Z1031 116),Z4808,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5591,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6436 u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z308,Z3974,Z7404,Z308⟩,⟨(R u96 Z1241 96),Z5022,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z5788,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3037,Z6728,Z3037,Z3037⟩⟩,⟨⟨(R u10 Z569 10),Z4262,(R (R Z7557 u118 118) u119 119),(R u10 Z569 10)⟩,⟨(R u96 Z1452 96),Z5185,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),Z5998,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3250,Z6866,Z3250,Z3250⟩⟩,⟨⟨(R Z771 u75 75),Z4542,(R Z7810 u118 118),(R Z771 u75 75)⟩,⟨(R u32 Z1632 32),Z5436,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2429 112),(R Z6255 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,(R Z7028 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3762,(R Z7307 u75 75),(R Z165 u2 2)⟩,⟨(R u21 Z1103 21),Z4870,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1927,Z5635,Z1927,Z1927⟩,⟨(R Z2865 u52 52),Z6566,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z348 u67 67),Z4054,(R Z7448 u118 118),(R Z348 u67 67)⟩,⟨(R u25 (R u10 Z1315 10) 25),Z5062,(R u25 (R u10 Z1315 10) 25),(R u25 (R u10 Z1315 10) 25)⟩,⟨Z2116,Z5813,Z2116,Z2116⟩,⟨(R u116 Z3092 116),(R Z6771 u75 75),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4338,Z7605,(R (R Z639 u5 5) u9 9)⟩,⟨(R Z1515 u89 89),Z5234,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2301,Z6048,Z2301,Z2301⟩,⟨Z3319,Z6891,Z3319,Z3319⟩⟩,⟨⟨Z883,Z4674,(R (R Z7844 u118 118) u119 119),Z883⟩,⟨(R u96 Z1657 96),Z5475,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),(R Z6292 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3500,(R Z7067 u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3830,(R Z7331 u75 75),(R u65 Z231 65)⟩,⟨(R u21 Z1152 21),Z4910,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1957,Z5679,Z1957,Z1957⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6638 u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z392,Z4122,(R Z7481 u118 118),Z392⟩,⟨(R u25 Z1371 25),Z5097,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u10 Z2151 10),Z5852,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z3135,Z6793,Z3135,Z3135⟩⟩,⟨⟨Z664,Z4406,(R Z7628 u119 119),Z664⟩,⟨(R u96 Z1547 96),Z5267,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,Z6100,Z2335,Z2335⟩,⟨Z3352,(R Z6942 u119 119),Z3352,Z3352⟩⟩,⟨⟨Z934,Z4740,Z934,Z934⟩,⟨Z1757,Z5505,Z1757,Z1757⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6342,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3559,Z7092,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7148 u119 119),(R u65 Z31 65)⟩,⟨(R Z1011 u52 52),Z4773,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u99 Z1848 99),Z5563,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6400,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z290,Z3872,(R (R Z7389 u75 75) u118 118),Z290⟩,⟨(R u32 Z1210 32),Z4979,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),Z5743,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3006,Z6704,Z3006,Z3006⟩⟩,⟨⟨Z522,Z4206,Z7530,Z522⟩,⟨(R u32 Z1424 32),Z5143,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2218,Z5954,Z2218,Z2218⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z6844 u119 119),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z738,Z4494,(R Z7763 u119 119),Z738⟩,⟨(R u96 Z1599 96),Z5312,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z6160,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3427,(R Z6997 u119 119),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3703,Z7170,Z141⟩,⟨(R u21 Z1044 21),Z4817,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1899,Z5597,Z1899,Z1899⟩,⟨Z2795,Z6448,Z2795,Z2795⟩⟩,⟨⟨Z318,Z3990,Z7409,Z318⟩,⟨(R u96 Z1247 96),Z5028,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z5796,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3047 u115 115),Z6735,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u10 Z581 10),Z4282,(R Z7562 u119 119),(R u10 Z581 10)⟩,⟨Z1466,Z5197,Z1466,Z1466⟩,⟨(R u112 Z2269 112),(R Z6014 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3262 u119 119),(R Z6875 u118 118),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z775 u75 75),Z4562,Z7815,(R Z775 u75 75)⟩,⟨(R u96 Z1645 96),Z5445,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),(R Z6268 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3460,(R Z7033 u119 119),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z182,Z3810,(R (R Z7315 u75 75) u118 118),Z182⟩,⟨Z1121,Z4879,Z1121,Z1121⟩,⟨Z1932,Z5646,Z1932,Z1932⟩,⟨(R u113 Z2921 113),(R Z6610 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z353,Z4070,Z7452,Z353⟩,⟨(R u10 Z1327 10),Z5066,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2128,Z5819,Z2128,Z2128⟩,⟨Z3105,(R Z6776 u75 75),Z3105,Z3105⟩⟩,⟨⟨Z645,Z4354,Z7610,Z645⟩,⟨Z1519,Z5241,Z1519,Z1519⟩,⟨Z2308,Z6064,Z2308,Z2308⟩,⟨Z3325,(R Z6897 u119 119),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4690,(R Z7850 u119 119),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5479,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),Z6298,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3517,Z7074,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z247,Z3847,(R (R Z7358 u75 75) u119 119),Z247⟩,⟨(R u21 Z1162 21),Z4919,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5702,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2983,Z6644,Z2983,Z2983⟩⟩,⟨⟨Z405,Z4138,(R Z7485 u119 119),Z405⟩,⟨(R u25 Z1376 25),Z5104,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2164,Z5860,Z2164,Z2164⟩,⟨Z3151,(R Z6801 u118 118),Z3151,Z3151⟩⟩,⟨⟨Z668,Z4422,Z7632,Z668⟩,⟨(R u96 Z1557 96),Z5282,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,Z6111,Z2340,Z2340⟩,⟨Z3378,(R Z6954 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z944,Z4746,Z944,Z944⟩,⟨(R Z1762 u97 97),Z5514,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2558 113),Z6349,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3579,Z7099,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3663,(R Z7153 u118 118),(R u65 Z65 65)⟩,⟨Z1018,Z4782,Z1018,Z1018⟩,⟨(R u99 Z1853 99),Z5581,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),Z6419,(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩⟩,⟨⟨Z294,Z3878,(R (R Z7393 u75 75) u119 119),Z294⟩,⟨(R u32 Z1218 32),Z4985,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),Z5747,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u51 Z3016 51),Z6713,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z532,Z4230,Z7543,Z532⟩,⟨(R u32 Z1431 32),Z5147,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u99 Z2229 99),(R Z5966 u75 75),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3225,Z6856,Z3225,Z3225⟩⟩,⟨⟨Z745,Z4510,Z7768,Z745⟩,⟨(R u96 Z1603 96),Z5417,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),Z6168,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3436,(R Z7012 u119 119),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z151,Z3733,(R Z7297 u75 75),Z151⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4848,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1911,Z5606,Z1911,Z1911⟩,⟨(R u51 Z2805 51),Z6544,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R Z323 u5 5),Z4006,Z7416,(R Z323 u5 5)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5053,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2083,Z5803,Z2083,Z2083⟩,⟨Z3052,(R Z6743 u118 118),Z3052,Z3052⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4302,Z7566,(R (R Z614 u74 74) u75 75)⟩,⟨(R u25 (R u21 Z1483 21) 25),Z5217,(R u25 (R u21 Z1483 21) 25),(R u25 (R u21 Z1483 21) 25)⟩,⟨(R u112 Z2279 112),Z6026,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6879 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4630,(R Z7825 u118 118),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z5456,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2437 112),(R (R Z6280 u75 75) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3465,(R Z7055 u75 75),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3817,(R Z7319 u75 75),(R Z188 u67 67)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4898,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1941,Z5658,Z1941,Z1941⟩,⟨(R u113 Z2933 113),Z6620,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z365,Z4090,Z7465,Z365⟩,⟨(R Z1355 u89 89),Z5070,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2134 u97 97),Z5833,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3121,Z6780,Z3121,Z3121⟩⟩,⟨⟨Z651,Z4374,Z7615,Z651⟩,⟨(R u32 Z1523 32),Z5258,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2313,(R Z6082 u118 118),Z2313,Z2313⟩,⟨Z3331,(R Z6918 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z921,Z4722,Z921,Z921⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5490,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2507 113),Z6322,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3524,Z7079,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z267,Z3854,(R Z7370 u75 75),Z267⟩,⟨Z1180,Z4926,Z1180,Z1180⟩,⟨(R Z1999 u35 35),Z5707,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2989,Z6652,Z2989,Z2989⟩⟩,⟨⟨(R u10 Z472 10),Z4154,Z7493,(R u10 Z472 10)⟩,⟨Z1404,Z5116,Z1404,Z1404⟩,⟨(R Z2183 u110 110),Z5868,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3155,Z6805,Z3155,Z3155⟩⟩,⟨⟨(R u10 Z676 10),Z4438,Z7745,(R u10 Z676 10)⟩,⟨(R u96 Z1561 96),Z5290,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2344 u110 110),Z6130,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3388,Z6958,Z3388,Z3388⟩⟩,⟨⟨(R u51 Z955 51),Z4755,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5536,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R u51 (R Z2600 u35 35) 51) u52 52),Z6364,(R (R u51 (R Z2600 u35 35) 51) u52 52),(R (R u51 (R Z2600 u35 35) 51) u52 52)⟩,⟨Z3616,Z7104,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3670,Z7157,(R Z87 u74 74)⟩,⟨(R u116 Z1024 116),Z4802,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1860 116),Z5585,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2754,(R Z6432 u118 118),Z2754,Z2754⟩⟩,⟨⟨Z298,Z3883,(R Z7397 u75 75),Z298⟩,⟨(R u96 Z1232 96),Z5000,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z5751,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3028,Z6723,Z3028,Z3028⟩⟩,⟨⟨(R Z538 u9 9),Z4246,(R Z7548 u119 119),(R Z538 u9 9)⟩,⟨(R u96 Z1445 96),Z5160,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),Z5978,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3234,Z6861,Z3234,Z3234⟩⟩,⟨⟨Z749,Z4526,Z7801,Z749⟩,⟨(R u96 Z1607 96),Z5429,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),(R Z6243 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3445,(R Z7018 u119 119),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z161,Z3758,(R (R Z7303 u75 75) u119 119),Z161⟩,⟨(R u21 Z1099 21),Z4854,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1922 u97 97),Z5623,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2840,(R Z6556 u119 119),Z2840,Z2840⟩⟩,⟨⟨Z336,Z4026,Z7421,Z336⟩,⟨(R u25 Z1311 25),Z5058,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5809,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3080 116),Z6747,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z621,Z4322,(R Z7593 u119 119),Z621⟩,⟨Z1502,Z5224,Z1502,Z1502⟩,⟨(R u112 Z2286 112),(R Z6038 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6885 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4650,(R Z7829 u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),Z5462,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),(R Z6286 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3491,(R (R Z7063 u75 75) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3826,(R (R Z7327 u75 75) u118 118),(R Z192 u67 67)⟩,⟨(R Z1147 u118 118),Z4903,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1948,Z5673,Z1948,Z1948⟩,⟨Z2958,Z6628,Z2958,Z2958⟩⟩,⟨⟨Z380,Z4106,(R Z7470 u119 119),Z380⟩,⟨(R Z1359 u74 74),Z5088,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2144,Z5845,Z2144,Z2144⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6788 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z656,Z4390,(R Z7624 u118 118),Z656⟩,⟨(R u32 Z1533 32),Z5263,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2319,Z6090,Z2319,Z2319⟩,⟨Z3339,(R Z6930 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z927,Z4734,Z927,Z927⟩,⟨Z1752,Z5499,Z1752,Z1752⟩,⟨(R u113 Z2517 113),(R Z6334 u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3536,Z7087,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z276,Z3862,(R Z7375 u75 75),Z276⟩,⟨(R (R Z1197 u85 85) u119 119),Z4952,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2007,Z5724,Z2007,Z2007⟩,⟨Z2994,(R Z6684 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4174,Z7498,(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5127,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R (R Z2188 u74 74) u110 110),Z5872,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3163,(R Z6813 u118 118),Z3163,Z3163⟩⟩,⟨⟨Z705,Z4458,(R Z7750 u119 119),Z705⟩,⟨(R u32 Z1575 32),Z5301,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),Z6143,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3395,(R Z6966 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4760,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1831,Z5541,Z1831,Z1831⟩,⟨(R u116 Z2670 116),Z6376,(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3620,Z7130,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3639,Z7136,(R u65 Z22 65)⟩,⟨Z992,Z4766,Z992,Z992⟩,⟨(R u99 Z1845 99),Z5558,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6392,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z287,Z3869,(R Z7381 u75 75),Z287⟩,⟨(R u32 Z1203 32),Z4968,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u99 Z2021 99),Z5733,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2999,(R Z6696 u119 119),Z2999,Z2999⟩⟩,⟨⟨Z519,Z4194,(R Z7527 u119 119),Z519⟩,⟨(R u32 Z1418 32),Z5139,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2205,Z5946,Z2205,Z2205⟩,⟨Z3184,Z6840,Z3184,Z3184⟩⟩,⟨⟨Z724,Z4482,(R Z7760 u118 118),Z724⟩,⟨(R u32 Z1580 32),Z5308,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R Z6154 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3418,Z6993,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R Z7167 u119 119),(R u1 Z100 1)⟩,⟨(R u116 Z1034 116),Z4811,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5592,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u51 Z2792 51),Z6440,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z309,Z3978,(R Z7406 u118 118),Z309⟩,⟨(R u96 Z1242 96),Z5025,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z5792,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3041,(R Z6732 u75 75),Z3041,Z3041⟩⟩,⟨⟨Z574,Z4266,(R Z7558 u118 118),Z574⟩,⟨(R u96 Z1456 96),Z5186,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),Z6002,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3258 u119 119),Z6867,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z772 u75 75),Z4546,(R Z7812 u119 119),(R Z772 u75 75)⟩,⟨(R u32 Z1642 32),Z5439,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),(R Z6256 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,(R Z7029 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z179,Z3763,(R Z7310 u75 75),Z179⟩,⟨(R u21 Z1104 21),Z4871,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1929,Z5636,Z1929,Z1929⟩,⟨(R Z2866 u52 52),Z6568,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z349 u67 67),Z4058,(R Z7449 u119 119),(R Z349 u67 67)⟩,⟨(R u25 Z1316 25),Z5063,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2121,Z5814,Z2121,Z2121⟩,⟨(R u116 Z3093 116),(R Z6772 u75 75),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4342,(R Z7607 u118 118),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1516 u85 85),Z5235,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2303,Z6050,Z2303,Z2303⟩,⟨Z3321,Z6893,Z3321,Z3321⟩⟩,⟨⟨Z894,Z4678,(R Z7846 u118 118),Z894⟩,⟨(R u96 Z1658 96),Z5476,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),Z6294,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3505,Z7068,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3831,(R Z7354 u75 75),(R u65 Z233 65)⟩,⟨(R u21 Z1159 21),Z4912,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1963,Z5692,Z1963,Z1963⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6639 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z401,Z4126,(R Z7482 u118 118),Z401⟩,⟨(R u25 Z1372 25),Z5098,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨(R u10 Z2152 10),Z5857,(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨Z3139,Z6796,Z3139,Z3139⟩⟩,⟨⟨Z665,Z4410,(R Z7629 u119 119),Z665⟩,⟨(R u96 Z1548 96),Z5277,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2336,(R Z6106 u75 75),Z2336,Z2336⟩,⟨Z3359,Z6949,Z3359,Z3359⟩⟩,⟨⟨Z936,Z4742,Z936,Z936⟩,⟨(R Z1759 u97 97),Z5506,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6344,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3560,Z7093,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3658,Z7149,(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R Z1014 u52 52),Z4775,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5564,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6410,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z291,Z3873,(R (R Z7390 u75 75) u118 118),Z291⟩,⟨(R u32 Z1212 32),Z4980,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2035 48),Z5744,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u51 Z3007 51),Z6706,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z529,Z4210,Z7539,Z529⟩,⟨(R u32 Z1425 32),Z5144,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u99 Z2223 99),Z5955,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R Z3210 u110 110) u118 118),Z6845,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z739,Z4498,(R Z7764 u119 119),Z739⟩,⟨(R u96 Z1600 96),Z5362,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2401,Z6162,Z2401,Z2401⟩,⟨Z3432,Z6998,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z146,Z3704,Z7172,Z146⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4822,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1900,Z5601,Z1900,Z1900⟩,⟨Z2796,Z6538,Z2796,Z2796⟩⟩,⟨⟨Z319,Z3994,Z7410,Z319⟩,⟨(R u25 Z1255 25),Z5037,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u112 Z2073 112),Z5798,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3049 u115 115),Z6738,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z590,Z4290,(R Z7563 u119 119),Z590⟩,⟨(R u25 (R u21 Z1471 21) 25),Z5209,(R u25 (R u21 Z1471 21) 25),(R u25 (R u21 Z1471 21) 25)⟩,⟨(R u112 Z2273 112),(R Z6016 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3264,(R Z6876 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z777,Z4590,Z7817,Z777⟩,⟨(R u96 Z1646 96),Z5453,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),(R (R Z6274 u75 75) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3462,Z7036,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z185,Z3811,(R (R Z7316 u75 75) u119 119),Z185⟩,⟨Z1133,Z4884,Z1133,Z1133⟩,⟨Z1934,Z5648,Z1934,Z1934⟩,⟨(R u113 Z2924 113),(R Z6612 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z354,Z4074,Z7461,Z354⟩,⟨Z1348,Z5067,Z1348,Z1348⟩,⟨(R Z2130 u97 97),Z5830,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3108,(R Z6777 u75 75),Z3108,Z3108⟩⟩,⟨⟨Z647,Z4362,Z7611,Z647⟩,⟨(R u32 Z1520 32),Z5254,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2309,Z6070,Z2309,Z2309⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4706,(R Z7851 u119 119),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5480,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2484 112),Z6299,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3519,Z7075,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z261,Z3848,(R Z7359 u75 75),Z261⟩,⟨(R u21 Z1164 21),Z4922,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5704,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2984,Z6646,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z450 65),Z4142,Z7486,(R u65 Z450 65)⟩,⟨Z1380,Z5106,Z1380,Z1380⟩,⟨Z2165,Z5862,Z2165,Z2165⟩,⟨Z3152,(R Z6802 u119 119),Z3152,Z3152⟩⟩,⟨⟨Z669,Z4426,Z7741,Z669⟩,⟨(R u96 Z1558 96),Z5283,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,Z6114,Z2341,Z2341⟩,⟨Z3380,(R Z6955 u119 119),Z3380,Z3380⟩⟩,⟨⟨(R u51 Z945 51),Z4751,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R Z1763 u97 97),Z5524,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6350,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3613,Z7100,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3665,(R Z7154 u119 119),(R u65 Z67 65)⟩,⟨(R u116 Z1019 116),Z4783,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5582,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2748,Z6420,Z2748,Z2748⟩⟩,⟨⟨Z295,Z3880,(R (R Z7394 u75 75) u119 119),Z295⟩,⟨(R u32 Z1219 32),Z4988,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z5748,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u51 Z3017 51),Z6717,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z533 u9 9),Z4234,Z7544,(R Z533 u9 9)⟩,⟨(R u32 Z1432 32),Z5157,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u99 Z2232 99),Z5970,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3226,(R Z6858 u118 118),Z3226,Z3226⟩⟩,⟨⟨Z746,Z4514,(R Z7798 u118 118),Z746⟩,⟨(R u96 Z1604 96),Z5422,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R Z6234 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3437,Z7014,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z158,Z3735,(R Z7299 u75 75),Z158⟩,⟨Z1095,Z4850,Z1095,Z1095⟩,⟨(R Z1918 u97 97),Z5607,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u51 Z2806 51),(R Z6550 u118 118),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨(R Z326 u5 5),Z4010,(R Z7418 u118 118),(R Z326 u5 5)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5054,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2084,Z5804,Z2084,Z2084⟩,⟨Z3075,(R Z6744 u119 119),Z3075,Z3075⟩⟩,⟨⟨(R Z616 u75 75),Z4310,Z7589,(R Z616 u75 75)⟩,⟨(R u25 (R u21 Z1484 21) 25),Z5218,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,⟨(R u112 Z2280 112),Z6028,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6880 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4634,(R Z7826 u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z5459,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2453,(R Z6282 u75 75),Z2453,Z2453⟩,⟨Z3467,(R Z7058 u75 75),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3823,(R Z7322 u75 75),(R Z189 u67 67)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4900,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1942,Z5659,Z1942,Z1942⟩,⟨(R u113 Z2936 113),Z6622,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z377,Z4094,Z7466,Z377⟩,⟨(R (R Z1356 u74 74) u89 89),Z5071,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2135 u97 97),Z5834,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6783,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z652,Z4378,Z7616,Z652⟩,⟨(R u32 Z1530 32),Z5259,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2314,(R Z6084 u118 118),Z2314,Z2314⟩,⟨Z3333,(R Z6919 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z922,Z4726,Z922,Z922⟩,⟨Z1749,Z5491,Z1749,Z1749⟩,⟨(R u113 Z2508 113),Z6324,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3525,Z7081,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3859,(R (R Z7372 u75 75) u118 118),(R (R Z268 u2 2) u5 5)⟩,⟨Z1191,Z4929,Z1191,Z1191⟩,⟨Z2001,Z5712,Z2001,Z2001⟩,⟨Z2990,(R (R Z6674 u118 118) u119 119),Z2990,Z2990⟩⟩,⟨⟨(R u10 Z475 10),Z4158,Z7494,(R u10 Z475 10)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5118,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R (R Z2184 u74 74) u110 110),Z5869,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3156,Z6808,Z3156,Z3156⟩⟩,⟨⟨(R u10 Z677 10),Z4442,Z7746,(R u10 Z677 10)⟩,⟨Z1572,Z5291,Z1572,Z1572⟩,⟨(R Z2345 u110 110),Z6138,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3392,Z6961,Z3392,Z3392⟩⟩,⟨⟨(R u51 Z956 51),Z4756,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5537,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u116 Z2666 116),Z6370,(R u116 Z2666 116),(R u116 Z2666 116)⟩,⟨Z3617,Z7105,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3672,(R (R Z7163 u118 118) u119 119),(R u1 Z89 1)⟩,⟨(R u116 Z1025 116),Z4804,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1864 116),Z5586,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6433 u119 119),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z299,Z3884,Z7398,Z299⟩,⟨(R u96 Z1235 96),Z5001,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z5752,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3031,Z6724,Z3031,Z3031⟩⟩,⟨⟨Z565,Z4250,Z7549,Z565⟩,⟨(R u96 Z1446 96),Z5161,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),Z5979,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3235,Z6862,Z3235,Z3235⟩⟩,⟨⟨Z764,Z4530,Z7802,Z764⟩,⟨(R u96 Z1608 96),Z5430,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R Z6244 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3446,Z7019,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3759,(R Z7304 u75 75),(R Z162 u2 2)⟩,⟨(R u21 Z1100 21),Z4857,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1923 u97 97),Z5624,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2843,Z6558,Z2843,Z2843⟩⟩,⟨⟨Z342,Z4034,Z7422,Z342⟩,⟨(R u25 Z1312 25),Z5059,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5810,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3081,(R Z6765 u75 75),Z3081,Z3081⟩⟩,⟨⟨Z622,Z4326,Z7594,Z622⟩,⟨Z1508,Z5227,Z1508,Z1508⟩,⟨(R u112 Z2287 112),(R Z6040 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6886,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4662,Z7831,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),Z5463,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),(R Z6287 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3493,(R (R Z7064 u75 75) u119 119),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3827,(R (R Z7328 u75 75) u119 119),(R u65 Z221 65)⟩,⟨Z1148,Z4904,Z1148,Z1148⟩,⟨Z1950,Z5674,Z1950,Z1950⟩,⟨Z2959,(R Z6634 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z383,Z4110,Z7473,Z383⟩,⟨Z1360,Z5091,Z1360,Z1360⟩,⟨(R u10 Z2145 10),Z5846,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3132,(R Z6789 u119 119),Z3132,Z3132⟩⟩,⟨⟨Z657,Z4394,(R Z7625 u118 118),Z657⟩,⟨(R u32 Z1534 32),Z5264,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,Z6092,Z2332,Z2332⟩,⟨Z3341,Z6936,Z3341,Z3341⟩⟩,⟨⟨Z931,Z4736,Z931,Z931⟩,⟨Z1753,Z5501,Z1753,Z1753⟩,⟨(R u113 Z2519 113),(R Z6336 u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3553,Z7088,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z277,Z3863,(R Z7376 u75 75),Z277⟩,⟨(R (R Z1198 u85 85) u119 119),Z4955,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u99 Z2010 99),Z5727,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2995,(R Z6686 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4178,Z7499,(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R Z1411 u75 75),Z5129,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2189,Z5883,Z2189,Z2189⟩,⟨Z3176,(R Z6814 u119 119),Z3176,Z3176⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4462,Z7751,(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1576 32),Z5303,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),Z6144,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3397,(R Z6967 u119 119),Z3397,Z3397⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4761,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1833,Z5551,Z1833,Z1833⟩,⟨(R u116 Z2671 116),(R Z6384 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3632,(R Z7132 u118 118),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42369 ok42369)
