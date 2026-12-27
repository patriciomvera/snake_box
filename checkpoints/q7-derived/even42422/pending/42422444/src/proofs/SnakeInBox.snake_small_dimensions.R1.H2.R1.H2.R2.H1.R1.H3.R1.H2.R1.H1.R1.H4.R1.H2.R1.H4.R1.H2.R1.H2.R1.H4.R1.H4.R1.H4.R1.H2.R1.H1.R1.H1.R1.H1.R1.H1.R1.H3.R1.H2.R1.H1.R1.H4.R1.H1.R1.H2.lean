import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s27918 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 1134986279256612880) (lf 2113602) (lf 2113602)) (node (lf 8929043885775664726162) (lf 6420223621556246741008) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135158341) (lf 801715503818244104) (lf 64327135158341) (lf 64327135158341)) (node (lf 1121531563521802424) (lf 127550328455204) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 783713206245908618) (lf 819744752982736926) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 137451571470514) (lf 7896044218846057807900) (lf 137451571470514) (lf 137451571470514)) (node (lf 16711885013) (lf 76973061865484) (lf 16711885013) (lf 16711885013)) (node (lf 3490065) (lf 9002902918560800620594) (lf 3490065) (lf 3490065))) (node (node (lf 7969822190145161576584) (lf 1135001672419401772) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 112713432342661) (lf 7822239241346715402292) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810649) (lf 1044913185855160334) (lf 1810649) (lf 1810649)) (lf 3342661)) (node (node (lf 127555698237576) (lf 981886984287633466) (lf 127555698237576) (lf 127555698237576)) (node (lf 128657491853450) (lf 1098966829831716886) (lf 128657491853450) (lf 128657491853450)) (node (lf 132506789224625) (lf 1044942872669356052) (lf 132506789224625) (lf 132506789224625)) (lf 3277175))) (node (node (node (lf 1188972293469110281) (lf 918823944382414872) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 134153036562613) (lf 6420178589958019465240) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098997070630109380) (lf 9076473698983914684424) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727329366077) (lf 945864778902454308) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 114910844559503) (lf 1116982328389730334) (lf 114910844559503) (lf 114910844559503)) (node (lf 16980091067) (lf 8043537107742221467678) (lf 16980091067) (lf 16980091067)) (node (lf 16846151899) (lf 801717706734059532) (lf 16846151899) (lf 16846151899)) (node (lf 3293467) (lf 9002902928456405270596) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 963865983540813870) (lf 1302559) (lf 1302559)) (node (lf 1468220762757849154) (lf 9298113888429124780108) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1925283) (lf 891790798793261070) (lf 1925283) (lf 1925283)) (lf 3277139)) (node (node (lf 12617908397) (lf 1135017068199903304) (lf 12617908397) (lf 12617908397)) (node (lf 12322848423588720590862) (lf 882803394304573490) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727597867093) (lf 1108019656671526932) (lf 68727597867093) (lf 68727597867093)) (lf 3473789))) (node (node (node (lf 1171595) (lf 783715955829489692) (lf 1171595) (lf 1171595)) (node (lf 1515577) (lf 8043618169236979400728) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1107960283042988040) (lf 119311441649815) (lf 119311441649815)) (node (lf 137455464071358) (lf 97863783039014) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 1243022086335823893) (lf 927833893154439208) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12819325103) (lf 8043699237328807100446) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 1098955282677858316) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 9076743949046417866822) (lf 3227943) (lf 3227943))) (node (node (lf 270367) (lf 927840484519862324) (lf 270367) (lf 270367)) (node (lf 99135164195684672269221896) (lf 88520081588236) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361843598065704) (lf 945838390622994452) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3375457)) (node (node (lf 104465417232526) (lf 1117005965339246659) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436448785) (lf 945864778902454305) (lf 5436448785) (lf 5436448785)) (node (lf 9150688575524852891828) (lf 1107967979624382486) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 734172510832263184))) (node (node (node (lf 7526974222789667537028) (lf 963856087936163868) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16711622837) (lf 6420241642551826022428) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 8560235080896750436360) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 1098993765584617510) (lf 3350935) (lf 3350935))) (node (node (lf 963857191877664914) (lf 900814494413422636) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548449) (lf 7527055302971760164908) (lf 1548449) (lf 1548449)) (node (lf 1827035) (lf 7305586271203111387150) (lf 1827035) (lf 1827035)) (node (lf 3309875) (lf 9224480037820018114642) (lf 3309875) (lf 3309875))) (node (node (lf 161631833489447) (lf 981884785264377910) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107668906121) (lf 8657354772) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930637) (lf 108856349081620) (lf 68727060930637) (lf 68727060930637)) (lf 3178861)) (node (node (lf 16174686383) (lf 1135043456478969976) (lf 16174686383) (lf 16174686383)) (node (lf 50033618231379) (lf 630578717172793352) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 8560181045397803286550) (lf 2039929) (lf 2039929)) (lf 900799095143686160)))) (node (node (node (node (lf 1204363) (lf 711652308504789016) (lf 1204363) (lf 1204363)) (node (lf 33538661834789) (lf 7822194185559232315408) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762089264516544363790356) (lf 74774038609928) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1702428837122097210) (lf 891810587452260388) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1187857) (lf 900806791725080606) (lf 1187857) (lf 1187857)) (node (lf 4094124077) (lf 9297996768450533867548) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 7748308127873434304524) (lf 16711884953) (lf 16711884953)) (node (lf 3293461) (lf 9002956961756329164850) (lf 3293461) (lf 3293461))) (node (node (lf 6107389981) (lf 819750794189783086) (lf 6107389981) (lf 6107389981)) (node (lf 117111747289221) (lf 8043681235024925491252) (lf 117111747289221) (lf 117111747289221)) (node (lf 1777825) (lf 7305712371992677990414) (lf 1777825) (lf 1777825)) (lf 3342663)) (node (node (lf 19998818348) (lf 1116994970222878778) (lf 19998818348) (lf 19998818348)) (node (lf 12249052440094493409292) (lf 107762944606244) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132506722107568) (lf 1126007667169984532) (lf 132506722107568) (lf 132506722107568)) (lf 3449251))) (node (node (node (lf 110511187370117) (lf 963859940656201752) (lf 110511187370117) (lf 110511187370117)) (node (lf 34638307680295) (lf 8855148807692109463576) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587207) (lf 891787497707962376) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792886373586534460) (lf 1126008766681628708) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7674566190327676371080) (lf 774711505823563816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12684992669) (lf 8043555122140730982430) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 8560172032700990390284) (lf 6241869909) (lf 6241869909)) (node (lf 3359007) (lf 945863681135755332) (lf 3359007) (lf 3359007))) (node (node (lf 4228112399) (lf 1080959575597277230) (lf 4228112399) (lf 4228112399)) (node (lf 127008023109831) (lf 88519813005320) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 8560235084195285319694) (lf 15638241477) (lf 15638241477)) (lf 3424597)) (node (node (lf 103365905588364) (lf 981896879892283468) (lf 103365905588364) (lf 103365905588364)) (node (lf 14966972615) (lf 1125997774183022642) (lf 14966972615) (lf 14966972615)) (node (lf 1675405039931916340) (lf 882787994900398102) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 89619861889040))) (node (node (node (lf 42334217707533) (lf 819744752848519196) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639543) (lf 6715326497336932417564) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 8560090965708674318344) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056889) (lf 1044942872669356070) (lf 1056889) (lf 1056889))) (node (node (lf 30238650343447) (lf 1080956280485314600) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 8855419026968287068190) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 78067875872782) (lf 14832738461) (lf 14832738461)) (node (lf 3424553) (lf 9224416980828165046342) (lf 3424553) (lf 3424553))) (node (node (lf 1319071) (lf 1080962877555081268) (lf 1319071) (lf 1319071)) (node (lf 119310502125765) (lf 945844441829752844) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474212521) (lf 1107967979624251412) (lf 128108474212521) (lf 128108474212521)) (lf 3490145)) (node (node (lf 3288719401) (lf 1117009266760155220) (lf 3288719401) (lf 3288719401)) (node (lf 101553901283135817486237712) (lf 108862456561734) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 205616728432726) (lf 8560090973405255712790) (lf 205616728432726) (lf 205616728432726)) (lf 756694357259911184))) (node (node (node (lf 7527046286980976582788) (lf 1116982328255512604) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9150418326558640242840) (lf 8043555121041219354652) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401625) (lf 9224317867551502254088) (lf 5973401625) (lf 5973401625)) (node (lf 3547567) (lf 1099005860212703270) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 927836092177694764) (lf 1253401) (lf 1253401)) (node (lf 855787295642878112) (lf 8043591158634331406380) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 14967038111) (lf 801718802353258510) (lf 14967038111) (lf 14967038111)) (lf 3359031)) (node (node (lf 31338833174565) (lf 1135007172595253302) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 107760797122580) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639371844329504812) (lf 134148203528212) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3244399)) (node (node (lf 11879653521) (lf 7600743184681767469072) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 639585915219591176) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955257345633878072) (lf 945838392368316438) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 927820693310562320)))) (node (node (node (node (lf 9463472261) (lf 783715955561054232) (lf 9463472261) (lf 9463472261)) (node (lf 64324987297813) (lf 7379517363785671557136) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785989) (lf 675614713446580232) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980598971) (lf 1098976173398310948) (lf 16980598971) (lf 16980598971))) (node (node (lf 82209907429036952849072140) (lf 954852741804097566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074909) (lf 9298077833243826683932) (lf 4094074909) (lf 4094074909)) (node (lf 8255168603) (lf 891789696731217932) (lf 8255168603) (lf 8255168603)) (node (lf 3375385) (lf 9076843017243103920178) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 900815587818102830) (lf 1286173) (lf 1286173)) (node (lf 1026932878649892996) (lf 8043681238323460374586) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892581) (lf 9002812826777043746830) (lf 1892581) (lf 1892581)) (lf 3539273)) (node (node (lf 3288703013) (lf 927851479636181059) (lf 3288703013) (lf 3288703013)) (node (lf 14832738501) (lf 134151224066084) (lf 14832738501) (lf 14832738501)) (node (lf 16443662515) (lf 1098987168514752532) (lf 16443662515) (lf 16443662515)) (lf 3187075))) (node (node (node (lf 110512261243017) (lf 1116982327987077144) (lf 110512261243017) (lf 110512261243017)) (node (lf 65424633159703) (lf 6420241640352802766872) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 1107960283042971656) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105000128700) (lf 1126015363751493668) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12013723795) (lf 810740302842593320) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 7600878300367170224158) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 8560181039900245147660) (lf 6241820701) (lf 6241820701)) (node (lf 3178789) (lf 1044942872938086468) (lf 3178789) (lf 3178789))) (node (node (lf 105014031999119) (lf 1135002771931029550) (lf 105014031999119) (lf 105014031999119)) (node (lf 126458200129735) (lf 801729253485199368) (lf 126458200129735) (lf 126458200129735)) (node (lf 15638257863) (lf 9003056021156922195982) (lf 15638257863) (lf 15638257863)) (lf 3408215)) (node (node (lf 385063) (lf 1135019267223158860) (lf 385063) (lf 385063)) (node (lf 999913480378695822) (lf 945863679390810145) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104933028053) (lf 1098960780235407382) (lf 139104933028053) (lf 139104933028053)) (lf 98966985793588))) (node (node (node (lf 1207006484530167821) (lf 900809546141335580) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8120639529) (lf 7895918118056491204636) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 7748515291257270468616) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 1126007667169984550) (lf 3195139) (lf 3195139))) (node (node (lf 1252047979033067543) (lf 1134999476013858856) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564831) (lf 7600842277067709333544) (lf 1564831) (lf 1564831)) (node (lf 6376087639) (lf 945833992576466958) (lf 6376087639) (lf 6376087639)) (node (lf 3244331) (lf 9003056058540317540434) (lf 3244331) (lf 3244331))) (node (node (lf 1466531) (lf 1135006073083625524) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 88520215805966) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835670185) (lf 108856349065236) (lf 136904835670185) (lf 136904835670185)) (lf 3195235)) (node (node (lf 3288702993) (lf 1117010366271782998) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 115459526328402) (lf 14027448465) (lf 14027448465)) (node (lf 16712130743) (lf 7305793441184017317910) (lf 16712130743) (lf 16712130743)) (lf 783715955024183312))) (node (node (node (lf 43433863553039) (lf 756694358199435294) (lf 43433863553039) (lf 43433863553039)) (node (lf 483379) (lf 7600842270470639566876) (lf 483379) (lf 483379)) (node (lf 8120901705) (lf 639588115450806284) (lf 8120901705) (lf 8120901705)) (node (lf 3293453) (lf 7748515314347014651954) (lf 3293453) (lf 3293453))) (node (node (lf 84628054252200188107210772) (lf 963864889196724268) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1613893) (lf 8043618180232095678508) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 1044913185855143950) (lf 778333) (lf 778333)) (lf 3440961)) (node (node (lf 26940786647049) (lf 918836589504331834) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278989) (lf 10805411860) (lf 15772278989) (lf 15772278989)) (node (lf 24562761774) (lf 945853783786012692) (lf 24562761774) (lf 24562761774)) (lf 3457393)) (node (node (lf 1466419) (lf 6862891436130552741904) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 6567680476157833232392) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775456473) (lf 9003056025554968707094) (lf 136905775456473) (lf 136905775456473)) (lf 963849490866397200)))) (node (node (node (node (lf 22541666230281) (lf 819744752580083736) (lf 22541666230281) (lf 22541666230281)) (node (lf 1098981675520925874) (lf 6346382606463792283672) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134705007206597) (lf 7748308125674411048968) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072701) (lf 1044942872669356068) (lf 2072701) (lf 2072701))) (node (node (lf 97316511015053) (lf 981874339568369694) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107741) (lf 9150566931048665137180) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139091) (lf 1098955282677268492) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490073) (lf 9224471013028577312818) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736230924) (lf 927837185984978990) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 9150566947541339553850) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 8560172033800502018062) (lf 1925351) (lf 1925351)) (lf 3457359)) (node (node (lf 7315234829) (lf 1080973872671359048) (lf 7315234829) (lf 7315234829)) (node (lf 121509793800333) (lf 108862456250406) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315731) (lf 1098993765584617492) (lf 16846315731) (lf 16846315731)) (lf 3342715))) (node (node (node (lf 900812294652502148) (lf 711654507528044572) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 855785096552530070) (lf 7379481339386699038744) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 119311441748167) (lf 945830694041731080) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846348511) (lf 137447141638180) (lf 16846348511) (lf 16846348511))) (node (node (lf 29139004497941) (lf 837761894164414504) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309039) (lf 9297996769550045495326) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 8560235083095773691916) (lf 14832853205) (lf 14832853205)) (node (lf 3309861) (lf 9076897070334237114436) (lf 3309861) (lf 3309861))) (node (node (lf 999903581619609750) (lf 900818892459933748) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 40136939708425) (lf 1098966828892192776) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 82465922400276) (lf 66528037642281) (lf 66528037642281)) (lf 3359067)) (node (node (lf 104465417232526) (lf 963883575726948419) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965263) (lf 107762944933956) (lf 7583965263) (lf 7583965263)) (node (lf 139104664461493) (lf 891795194289373206) (lf 139104664461493) (lf 139104664461493)) (lf 116559171977283))) (node (node (node (lf 112711552868493) (lf 927831143905607708) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639129) (lf 9297870667660967264284) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 7748524298456525225992) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3285391) (lf 1098987168514752550) (lf 3285391) (lf 3285391))) (node (node (lf 118209782161559) (lf 810742495423397932) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564849) (lf 9297969753449839362088) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 675618011847245838) (lf 6376054815) (lf 6376054815)) (node (lf 3162419) (lf 1108000964973789266) (lf 3162419) (lf 3162419))) (node (node (lf 160532187643941) (lf 918834390481076278) (lf 160532187643941) (lf 160532187643941)) (node (lf 128107132035269) (lf 945844441963970574) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150634525732254580904) (lf 134148203511828) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342691)) (node (node (lf 7583703057) (lf 1117024659922944112) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 135250735710316) (lf 16174948553) (lf 16174948553)) (node (lf 16577781975) (lf 9002893895968383074326) (lf 16577781975) (lf 16577781975)) (lf 819744752043212816))) (node (node (node (lf 96217938927759) (lf 783715955963707422) (lf 96217938927759) (lf 96217938927759)) (node (lf 104466222637234) (lf 8043591149838238384156) (lf 104466222637234) (lf 104466222637234)) (node (lf 14564384969) (lf 76968230027276) (lf 14564384969) (lf 14564384969)) (node (lf 3375377) (lf 9224254840246463135794) (lf 3375377) (lf 3375377))) (node (node (lf 119309428007063) (lf 1080958476085649452) (lf 119309428007063) (lf 119309428007063)) (node (lf 1459212463588810818) (lf 8855401020266358947884) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1827037) (lf 801718802353274894) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 128104984289417) (lf 954865386523361338) (lf 128104984289417) (lf 128104984289417)) (node (lf 14698537099) (lf 882794047717539862) (lf 14698537099) (lf 14698537099)) (node (lf 7584194665) (lf 1107983372787269652) (lf 7584194665) (lf 7584194665)) (lf 3162487)) (node (node (lf 168229171789875) (lf 6346391609265000529936) (lf 168229171789875) (lf 168229171789875)) (node (lf 1089988771796639890) (lf 9002650693891923230728) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905641238713) (lf 97859890626596) (lf 136905641238713) (lf 136905641238713)) (lf 1080943082922860560))))) (node (node (node (node (node (lf 1138821) (lf 734172511369134104) (lf 1138821) (lf 1138821)) (node (lf 8929061900174174208146) (lf 7600815242275805528080) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 46734814781461) (lf 882780298318872584) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531562716496056) (lf 134148203528228) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 927828394321764490) (lf 837759151492251678) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 137451705688242) (lf 8043618171436002656284) (lf 137451705688242) (lf 137451705688242)) (node (lf 14564368537) (lf 1098955282677137420) (lf 14564368537) (lf 14564368537)) (node (lf 3522833) (lf 9224263847445717893170) (lf 3522833) (lf 3522833))) (node (node (lf 972878685320454280) (lf 810743601377476654) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 125908377215173) (lf 8043600170231632674868) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810641) (lf 78072573640718) (lf 1810641) (lf 1810641)) (lf 3162439)) (node (node (lf 1044936280432255112) (lf 981886979388497978) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 128657491869834) (lf 10804838436) (lf 128657491869834) (lf 128657491869834)) (node (lf 16175136976) (lf 107759387836436) (lf 16175136976) (lf 16175136976)) (lf 3375481))) (node (node (node (lf 1188989886728896521) (lf 927831143637172248) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1499191) (lf 6862900447727854010392) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 74769341120520) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792889672658419772) (lf 1044943972181000228) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 114908697043081) (lf 1116979577060089886) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685058221) (lf 6641602572536254922782) (lf 12685058221) (lf 12685058221)) (node (lf 16846119123) (lf 9002812825677532119052) (lf 16846119123) (lf 16846119123)) (node (lf 3391773) (lf 9076689904751377694788) (lf 3391773) (lf 3391773))) (node (node (lf 2080563215) (lf 981880387217866798) (lf 2080563215) (lf 2080563215)) (node (lf 118211393167559) (lf 10805583892) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990819) (lf 9002902898769591320590) (lf 1990819) (lf 1990819)) (lf 3293523)) (node (node (lf 11812577420) (lf 927853684363739212) (lf 11812577420) (lf 11812577420)) (node (lf 14027448519) (lf 891810593559330866) (lf 14027448519) (lf 14027448519)) (node (lf 68727597867061) (lf 1126034055449444372) (lf 68727597867061) (lf 68727597867061)) (lf 3506557))) (node (node (node (lf 1155085) (lf 783712101566103580) (lf 1155085) (lf 1155085)) (node (lf 3825655861) (lf 6346391615862070296604) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 7231925392399170682888) (lf 122609976631495) (lf 122609976631495)) (node (lf 16779034814) (lf 1098976173398310950) (lf 16779034814) (lf 16779034814))) (node (node (lf 1243039680132481045) (lf 954855490918711336) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325087) (lf 7896134291938117009438) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 1107962482066817036) (lf 16980353237) (lf 16980353237)) (node (lf 3260711) (lf 9224317901636362715206) (lf 3260711) (lf 3260711))) (node (node (lf 270365) (lf 954862087988478004) (lf 270365) (lf 270365)) (node (lf 99135754527523827993837576) (lf 801729253753634828) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789404841) (lf 1044917583901540372) (lf 132506789404841) (lf 132506789404841)) (lf 3408225)) (node (node (lf 12752117902) (lf 1135020366734786638) (lf 12752117902) (lf 12752117902)) (node (lf 7583965257) (lf 945864784204152902) (lf 7583965257) (lf 7583965257)) (node (lf 9298262528114529304756) (lf 7231925400095752077334) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 702640711203520528))) (node (node (node (lf 7527046280383705464964) (lf 981870486714081308) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416524441) (lf 6641602571436743295004) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 945830695786921992) (lf 5973401685) (lf 5973401685)) (node (lf 3449251) (lf 1108000964973576230) (lf 3449251) (lf 3449251))) (node (node (lf 963870386017198226) (lf 900814488306475052) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1515697) (lf 7822203208151649861676) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 7748308128972945932302) (lf 14967070879) (lf 14967070879)) (node (lf 3326259) (lf 1099005860212736104) (lf 3326259) (lf 3326259))) (node (node (lf 161631833538599) (lf 1080963977066709046) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560262142083443769540) (lf 97867339808788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930605) (lf 115454224154644) (lf 68727060930605) (lf 68727060930605)) (lf 3244397)) (node (node (lf 11879686313) (lf 1135043453861691459) (lf 11879686313) (lf 11879686313)) (node (lf 1522263958689046594) (lf 6567671468958578475016) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 66528440393833) (lf 9002902903167637831702) (lf 66528440393833) (lf 66528440393833)) (lf 918823943845543952)))) (node (node (node (node (lf 1335435) (lf 756694357796782104) (lf 1335435) (lf 1335435)) (node (lf 29140480991253) (lf 7379481334988652527632) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 1098953083653881864) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 207815952777274) (lf 945853783786012708) (lf 207815952777274) (lf 207815952777274))) (node (node (lf 9346855575561) (lf 918823944785068062) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124061) (lf 8043681221830785957916) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 9076473701182937939980) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3326229) (lf 9224317890641246437426) (lf 3326229) (lf 3326229))) (node (node (lf 6107389983) (lf 837765199141748782) (lf 6107389983) (lf 6107389983)) (node (lf 125907840311429) (lf 9298113875234985246772) (lf 125907840311429) (lf 125907840311429)) (node (lf 1712289) (lf 7748434229762512535566) (lf 1712289) (lf 1712289)) (lf 3375433)) (node (node (lf 19998916652) (lf 1135009371618508858) (lf 19998916652) (lf 19998916652)) (node (lf 100344827939109294114897932) (lf 108862456250404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577896691) (lf 945864778902454292) (lf 16577896691) (lf 16577896691)) (lf 3473785))) (node (node (node (lf 92919001391241) (lf 981874339165716504) (lf 92919001391241) (lf 92919001391241)) (node (lf 30239992635415) (lf 6420223625954293252120) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470535) (lf 945830694041714696) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067245789) (lf 1044950569250865188) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7674638256168252850316) (lf 774711499381112872) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091053) (lf 7822230222052832739358) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 882782500026875916) (lf 8389369947) (lf 8389369947)) (node (lf 3440927) (lf 9002956971651933814852) (lf 3440927) (lf 3440927))) (node (node (lf 6375596047) (lf 1116988376039227438) (lf 6375596047) (lf 6375596047)) (node (lf 1035945575865450695) (lf 74775447896072) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16443547845) (lf 945833994321805326) (lf 16443547845) (lf 16443547845)) (lf 3473749)) (node (node (lf 1433647) (lf 1080976071694614604) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 891820483057057825) (lf 13893165199) (lf 13893165199)) (node (lf 1675407238955171892) (lf 891795194289356822) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 89620667195420))) (node (node (node (lf 42334217805837) (lf 819740898585133084) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 7526983236581629083676) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 9002812823478508863496) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056881) (lf 107759387836454) (lf 1056881) (lf 1056881))) (node (node (lf 47830836387863) (lf 1080956277062393896) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564855) (lf 9150566932148176764958) (lf 1564855) (lf 1564855)) (node (lf 16980353181) (lf 801718802353127438) (lf 16980353181) (lf 16980353181)) (node (lf 3522857) (lf 1098987168515063878) (lf 3522857) (lf 3522857))) (node (node (lf 1319069) (lf 1080962874132160564) (lf 1319069) (lf 1319069)) (node (lf 128106595147973) (lf 1098966829160628236) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 2550431764) (lf 136905372803273) (lf 136905372803273)) (lf 3514795)) (node (node (lf 3288719377) (lf 1135023665269669972) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 1098987171535028294) (lf 14027448525) (lf 14027448525)) (node (lf 1684412239320891446) (lf 801723204292198422) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 756683906732064784))) (node (node (node (lf 1171471) (lf 1116978477548462108) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 9297933718055750565916) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 1044909887589253128) (lf 5973385289) (lf 5973385289)) (node (lf 3211529) (lf 1108013059601661990) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 927836086473351212) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 9150395803058917769260) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 882783596853886990) (lf 1827023) (lf 1827023)) (lf 3350935)) (node (node (lf 22542605918217) (lf 1135007169977540662) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 108862456250388) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1639378441399271468) (lf 135247849373716) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3285391)) (node (node (lf 16174686377) (lf 5829873768000938803216) (lf 16174686377) (lf 16174686377)) (node (lf 118211795902611) (lf 5534662808028219293704) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775554793) (lf 9002956946363166375958) (lf 136905775554793) (lf 136905775554793)) (lf 954852740864573456)))) (node (node (node (node (lf 13221568645) (lf 783709902542848024) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593337364) (lf 8043618164838932889616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206611) (lf 6567716504954852261896) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067032763) (lf 1125997771565187108) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 82209907429036952849072136) (lf 954849988058832926) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107765) (lf 8043735265026314502172) (lf 8389107765) (lf 8389107765)) (node (lf 8255135827) (lf 945832893064970252) (lf 8255135827) (lf 8255135827)) (node (lf 3408153) (lf 1098976173398786098) (lf 3408153) (lf 3408153))) (node (node (lf 1946329101) (lf 918829992434565166) (lf 1946329101) (lf 1946329101)) (node (lf 1026937276696404100) (lf 8043699252721969889338) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1925349) (lf 9076599803072016171022) (lf 1925349) (lf 1925349)) (lf 3457357)) (node (node (lf 4094009381) (lf 954873083104755784) (lf 4094009381) (lf 4094009381)) (node (lf 13758931085) (lf 137449758998564) (lf 13758931085) (lf 13758931085)) (node (lf 16846348531) (lf 1126008766681628692) (lf 16846348531) (lf 16846348531)) (lf 3219847))) (node (node (node (lf 756688309946753156) (lf 1116976278525206552) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 93696104730989123407855638) (lf 6641602569237720039448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 801715503818391560) (lf 65426780905495) (lf 65426780905495)) (node (lf 1139548161054572732) (lf 1099005860212703268) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161207443) (lf 819747502097350696) (lf 14161207443) (lf 14161207443)) (node (lf 4228341815) (lf 8043600158137004769310) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 891789699281633292) (lf 8389369933) (lf 8389369933)) (node (lf 3195173) (lf 1098986069003436100) (lf 3195173) (lf 3195173))) (node (node (lf 122606218043535) (lf 819754099167117364) (lf 122606218043535) (lf 122606218043535)) (node (lf 126458200178887) (lf 882794046778015752) (lf 126458200178887) (lf 126458200178887)) (node (lf 16577781959) (lf 9076842997451894620174) (lf 16577781959) (lf 16577781959)) (lf 3424599)) (node (node (lf 516143) (lf 1135019264605519939) (lf 516143) (lf 516143)) (node (lf 1712209) (lf 945863684692525124) (lf 1712209) (lf 1712209)) (node (lf 139104933028021) (lf 1107967979624366102) (lf 139104933028021) (lf 139104933028021)) (lf 100066497421366))) (node (node (node (lf 112709673787525) (lf 900805692213452828) (lf 112709673787525) (lf 112709673787525)) (node (lf 8120639513) (lf 8043492070646436053020) (lf 8120639513) (lf 8120639513)) (node (lf 135804116066455) (lf 8560172030501967134728) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 945864778902454310) (lf 3219847) (lf 3219847))) (node (node (lf 1252047979033116695) (lf 783720904101576748) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 96718788214909369626001440) (lf 7822203205952626606120) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 1044913185855012878) (lf 6376087631) (lf 6376087631)) (node (lf 3260715) (lf 9076843034835289964626) (lf 3260715) (lf 3260715))) (node (node (lf 29140078370853) (lf 1135006070465912884) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906183) (lf 801729253887852558) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063176) (lf 115454224138260) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3228003)) (node (node (lf 7583703085) (lf 1135024764781297750) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 1098993768604794962) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 7748515298953851863062) (lf 136905775308983) (lf 136905775308983)) (lf 783705504496336912))) (node (node (node (lf 43433863667727) (lf 756691603313459230) (lf 43433863667727) (lf 43433863667727)) (node (lf 8254873651) (lf 6715425576528734748700) (lf 8254873651) (lf 8254873651)) (node (lf 5973286937) (lf 7305550241306580729868) (lf 5973286937) (lf 5973286937)) (node (lf 3211535) (lf 8560172053591711318066) (lf 3211535) (lf 3211535))) (node (node (lf 84628054252200188107210760) (lf 963864884029186092) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 46734412161093) (lf 7527172396562072010796) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056863) (lf 78072573624334) (lf 1056863) (lf 1056863)) (lf 3473729)) (node (node (lf 57727112224777) (lf 918836583665786938) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214347) (lf 134151224066068) (lf 13893214347) (lf 13893214347)) (node (lf 201218144714798) (lf 1044932977064558612) (lf 201218144714798) (lf 201218144714798)) (lf 3482023)) (node (node (lf 32439284441139) (lf 7600761199080276983824) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953375891) (lf 7305550239107557474312) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775456441) (lf 9076843001849941131286) (lf 136905775456441) (lf 136905775456441)) (lf 981874338628845584)))) (node (node (node (node (lf 40133852274697) (lf 837759151089598488) (lf 40133852274697) (lf 40133852274697)) (node (lf 1098981675520925874) (lf 6641530511643681980440) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9003002018649834406084) (lf 8559964864919107715080) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727732084845) (lf 107759387836452) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 114908697059469) (lf 981871586225709086) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685107381) (lf 9298140883638609985564) (lf 12685107381) (lf 12685107381)) (node (lf 16846135515) (lf 1125976880844144652) (lf 16846135515) (lf 16846135515)) (node (lf 3522841) (lf 7748524331441874059332) (lf 3522841) (lf 3522841))) (node (node (lf 120957017759884) (lf 954858789453594670) (lf 120957017759884) (lf 120957017759884)) (node (lf 12027664488512367419458) (lf 9298140900131284402234) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1990887) (lf 882783599538503694) (lf 1990887) (lf 1990887)) (lf 3244369)) (node (node (lf 59927477723173) (lf 1080973869248479299) (lf 59927477723173) (lf 59927477723173)) (node (lf 990906280989720716) (lf 115459526115366) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16846315699) (lf 127550597431316) (lf 16846315699) (lf 16846315699)) (lf 3375485))) (node (node (node (lf 900812294652559497) (lf 756694358065217564) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1107989974287311026) (lf 7600842268271616311320) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135804250415315) (lf 1044909887320277000) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846348479) (lf 1126035154961088548) (lf 16846348479) (lf 16846348479))) (node (node (lf 46731190542357) (lf 900812295390167080) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309023) (lf 7896107270340352737310) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 945832894810177548) (lf 14832853197) (lf 14832853197)) (node (lf 3326245) (lf 8560235114981610897478) (lf 3326245) (lf 3326245))) (node (node (lf 999903581619609742) (lf 918833290969448500) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 57729259986953) (lf 725157614727577612) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 801723200399654932) (lf 62129453998121) (lf 62129453998121)) (lf 3391835)) (node (node (lf 12752126127) (lf 1080977171206242382) (lf 12752126127) (lf 12752126127)) (node (lf 5436465169) (lf 1098986072023400516) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 945838390623125526) (lf 139104664330421) (lf 139104664330421)) (lf 131952334995523))) (node (node (node (lf 112710479093893) (lf 954852741669879836) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711622839) (lf 6420223628153316507676) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 8560181037701221892104) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 1107994367903711270) (lf 3293443) (lf 3293443))) (node (node (lf 100615985488019) (lf 819749701120606252) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564833) (lf 7379517376979811090472) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 675618011981463566) (lf 6375989279) (lf 6375989279)) (node (lf 3195187) (lf 1126015363751706706) (lf 3195187) (lf 3195187))) (node (node (lf 160532187676709) (lf 927841589735833654) (lf 160532187676709) (lf 160532187676709)) (node (lf 128107668906181) (lf 1125988427059118094) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579047833768) (lf 135247849357332) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211625)) (node (node (lf 11879702701) (lf 1117024657037197379) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 137449758998636) (lf 14027399313) (lf 14027399313)) (node (lf 16577781943) (lf 9076680872263355498518) (lf 16577781943) (lf 16577781943)) (lf 837759150552727568))) (node (node (node (lf 113810124972175) (lf 783713201077731358) (lf 113810124972175) (lf 113810124972175)) (node (lf 1126004373065261234) (lf 6863008536317934354460) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711885015) (lf 76968364245004) (lf 16711885015) (lf 16711885015)) (node (lf 3408145) (lf 7748524321546269409330) (lf 3408145) (lf 3408145))) (node (node (lf 828750302635278472) (lf 1116987276527599660) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1459212463857246274) (lf 9298276000423524368428) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1827033) (lf 882783596853903374) (lf 1827033) (lf 1827033)) (lf 3178821)) (node (node (lf 101166882300040) (lf 954865381221621818) (lf 101166882300040) (lf 101166882300040)) (node (lf 128657491869900) (lf 891801246972297238) (lf 128657491869900) (lf 128657491869900)) (node (lf 7584194641) (lf 1125997771565187092) (lf 7584194641) (lf 7584194641)) (lf 3211639)) (node (node (lf 168229171806259) (lf 6862900443329807499280) (lf 168229171806259) (lf 168229171806259)) (node (lf 1089990970819895442) (lf 675614712372822024) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 136905641107641) (lf 107756703236132) (lf 136905641107641) (lf 136905641107641)) (lf 1116982327450206224))))) (node (node (node (node (node (lf 1204357) (lf 702645109250031640) (lf 1204357) (lf 1204357)) (node (lf 8929061901273685835922) (lf 6420241635954756255760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 891787497707831304) (lf 64327135158293) (lf 64327135158293)) (node (lf 1121530463204868280) (lf 135247849373732) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 927837190414786698) (lf 837756396606275614) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1548349) (lf 8855274910680699322396) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 1107962482066096140) (lf 16711885001) (lf 16711885001)) (node (lf 3178773) (lf 8560235103986494619698) (lf 3178773) (lf 3178773))) (node (node (lf 3959676957) (lf 810743594935025710) (lf 3959676957) (lf 3959676957)) (node (lf 117111478853765) (lf 8043618184630142189620) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810593) (lf 1098956382188912654) (lf 1810593) (lf 1810593)) (lf 3211591)) (node (node (lf 1044936280432255112) (lf 1080966176089964602) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1679437) (lf 8657354788) (lf 1679437) (lf 1679437)) (node (lf 16175136944) (lf 1098986069003108372) (lf 16175136944) (lf 16175136944)) (lf 3408249))) (node (node (node (lf 1188989886728962057) (lf 927825091357073432) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 31339772796967) (lf 7600770210677578252312) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269854716100) (lf 801715503818375176) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 114852675792889672658288700) (lf 108858899480612) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114910844559497) (lf 1134996726899245086) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685058205) (lf 6862963501421172195358) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967399051474) (lf 7305793435686459179020) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3440925) (lf 9224263857341322543172) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 981880382318731310) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 630578723279699976) (lf 127007486189767) (lf 127007486189767)) (node (lf 1089999768121016482) (lf 9076689875064563744782) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3342675)) (node (node (lf 103365905588364) (lf 954875282128011340) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448463) (lf 945853789087875122) (lf 14027448463) (lf 14027448463)) (node (lf 66528305913909) (lf 82465922514966) (lf 66528305913909) (lf 66528305913909)) (lf 3539325))) (node (node (node (lf 24740957921293) (lf 810737553593761820) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655849) (lf 6420178592157042720796) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068499) (lf 7305712368694143107080) (lf 135804653068499) (lf 135804653068499)) (node (lf 16510599358) (lf 891820483057057830) (lf 16510599358) (lf 16510599358))) (node (node (lf 1243039680132513813) (lf 963862690173468712) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1564859) (lf 8043735266125826129950) (lf 1564859) (lf 1564859)) (node (lf 14832803997) (lf 1125976880844734476) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 1044943972449714246) (lf 3309863) (lf 3309863))) (node (node (lf 270361) (lf 963869287243235380) (lf 270361) (lf 270361)) (node (lf 99135754527527676485877768) (lf 882794047046451212) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 82470620020756) (lf 128108608430249) (lf 128108608430249)) (lf 3440993)) (node (node (lf 1450033) (lf 963886879429279828) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 945864782056669254) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 7305712376390724501526) (lf 2023543) (lf 2023543)) (lf 734173610343907344))) (node (node (node (lf 7527046286980976582794) (lf 1080953531236483100) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16711622825) (lf 6862963500321660567580) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 9002956938666584981512) (lf 5973401673) (lf 5973401673)) (node (lf 3482023) (lf 1126015363751493670) (lf 3482023) (lf 3482023))) (node (node (lf 963870386419859607) (lf 918828892922937388) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1515681) (lf 6862999537914772619308) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 9076473702282449567758) (lf 14967038159) (lf 14967038159)) (lf 3391797)) (node (node (lf 1384489) (lf 1080963973643788342) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 107756703195156) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722466349) (lf 127550328455188) (lf 62129722466349) (lf 62129722466349)) (lf 3309933)) (node (node (lf 11879686289) (lf 5829855753602429288464) (lf 11879686289) (lf 11879686289)) (node (lf 1522266157712302146) (lf 8559919828922833928200) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 113643749955258445950812216) (lf 9076689879462610255894) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 918813493921603600)))) (node (node (node (node (lf 1335443) (lf 774708756306296856) (lf 1335443) (lf 1335443)) (node (lf 64324987412517) (lf 7527055287578597376016) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 1107960283042840584) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980599019) (lf 1044932977064558628) (lf 16980599019) (lf 16980599019))) (node (node (lf 44531361898505) (lf 918821190502998046) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107771) (lf 7822338307344378200092) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 801717702841630732) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 1044932977333436466) (lf 3211543) (lf 3211543))) (node (node (lf 155037179789340) (lf 837765192699297838) (lf 155037179789340) (lf 155037179789340)) (node (lf 1026937276964864197) (lf 8043618185729653817398) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 999920078052524192) (lf 8560090969007209201678) (lf 999920078052524192) (lf 999920078052524192)) (lf 3424585)) (node (node (lf 19998916654) (lf 1135009369000796218) (lf 19998916654) (lf 19998916654)) (node (lf 14027432133) (lf 115459526115364) (lf 14027432133) (lf 14027432133)) (node (lf 16846332147) (lf 1044943972181000212) (lf 16846332147) (lf 16846332147)) (lf 3506553))) (node (node (node (lf 110511187435657) (lf 1080953530968047640) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633258023) (lf 6641584554839210524696) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 1044909887320260616) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245757) (lf 115455969345572) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7674638256168252850312) (lf 783718705078321192) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091037) (lf 8043591150937750011934) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 9224254819355742208012) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 9076743947946906239044) (lf 3490079) (lf 3490079))) (node (node (lf 6375858207) (lf 1116988373153112110) (lf 6375858207) (lf 6375858207)) (node (lf 117661570236615) (lf 725162012505718792) (lf 117661570236615) (lf 117661570236615)) (node (lf 134155989721284) (lf 9002956941965119864846) (lf 134155989721284) (lf 134155989721284)) (lf 3539285)) (node (node (lf 4228243495) (lf 1080976068271767619) (lf 4228243495) (lf 4228243495)) (node (lf 14966972559) (lf 891820489163980868) (lf 14966972559) (lf 14966972559)) (node (lf 139104664576213) (lf 945838390623109142) (lf 139104664576213) (lf 139104664576213)) (lf 94568939282476))) (node (node (node (lf 1206988891270283277) (lf 837759151358033948) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8120639541) (lf 7600770212876601507868) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 9076599799773481287688) (lf 135804116164759) (lf 135804116164759)) (node (lf 3162371) (lf 1098986069003108390) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 1116985077504344104) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226783) (lf 9298140884738121613342) (lf 12819226783) (lf 12819226783)) (node (lf 9298154428528259072156) (lf 882783596853755918) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3162411) (lf 1126008766681940038) (lf 3162411) (lf 3162411))) (node (node (lf 1319065) (lf 1116991674574110772) (lf 1319065) (lf 1319065)) (node (lf 110514274869385) (lf 88520215658510) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803241) (lf 97859890610196) (lf 136905372803241) (lf 136905372803241)) (lf 3539297)) (node (node (lf 7583703087) (lf 981902377450422358) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 1126008769299300422) (lf 14027448521) (lf 14027448521)) (node (lf 205616661053494) (lf 9002812831175090257942) (lf 205616661053494) (lf 205616661053494)) (lf 774708755769425936))) (node (node (node (lf 25840603766799) (lf 1134996726765027356) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228341811) (lf 6862972507520915324956) (lf 4228341811) (lf 4228341811)) (node (lf 8120901717) (lf 9003056017858387312648) (lf 8120901717) (lf 8120901717)) (node (lf 3326217) (lf 134148204101670) (lf 3326217) (lf 3326217))) (node (node (lf 31337759301641) (lf 954857689941966892) (lf 31337759301641) (lf 31337759301641)) (node (lf 581699) (lf 9297969755648862617644) (lf 581699) (lf 581699)) (node (lf 14966972575) (lf 891790796242845710) (lf 14966972575) (lf 14966972575)) (lf 3375425)) (node (node (lf 57727112241189) (lf 900822190994817082) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 115459526115348) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7583948847) (lf 882803388063301652) (lf 7583948847) (lf 7583948847)) (lf 3309935)) (node (node (lf 16174686353) (lf 6420169578360718196752) (lf 16174686353) (lf 16174686353)) (node (lf 133605361361107) (lf 639585916293333000) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775554777) (lf 9076743922658138800150) (lf 136905775554777) (lf 136905775554777)) (lf 954842291477438480)))) (node (node (node (node (lf 13221601413) (lf 810737553325326360) (lf 13221601413) (lf 13221601413)) (node (lf 93091568025198314593222676) (lf 7600977371862391160848) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319301) (lf 7231799291609604079624) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846119099) (lf 891820483057057828) (lf 16846119099) (lf 16846119099))) (node (node (lf 82209907429036952849055752) (lf 963859941058854942) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094009373) (lf 9298113862040845713436) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844770185298) (lf 1044912086343516172) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3424537) (lf 1125997771565662258) (lf 3424537) (lf 3424537))) (node (node (lf 6241361941) (lf 918829986596020270) (lf 6241361941) (lf 6241361941)) (node (lf 1026937276964839556) (lf 8043735281518988918842) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1990885) (lf 7305793436785970806798) (lf 1990885) (lf 1990885)) (lf 3359055)) (node (node (lf 3020201997) (lf 963880282359513160) (lf 3020201997) (lf 3020201997)) (node (lf 14832738445) (lf 97867339808806) (lf 14832738445) (lf 14832738445)) (node (lf 16577880275) (lf 1044950569250865172) (lf 16577880275) (lf 16577880275)) (lf 3244411))) (node (node (node (lf 900803498022609028) (lf 1134996726496591896) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 135802102669463) (lf 7822194189957278826520) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 882780298319020040) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104999932092) (lf 1108013059601661988) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 14161436819) (lf 819747495654899752) (lf 14161436819) (lf 14161436819)) (node (lf 4228341807) (lf 8043618172535514284062) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 9002902897670079692812) (lf 6241755165) (lf 6241755165)) (node (lf 3227941) (lf 1107993268392394820) (lf 3227941) (lf 3227941))) (node (node (lf 855771900802154638) (lf 837768497676632116) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1646665) (lf 945844441561317384) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1098956382189486094) (lf 1908841) (lf 1908841)) (lf 3473751)) (node (node (lf 385039) (lf 954876381639639118) (lf 385039) (lf 385039)) (node (lf 5436465229) (lf 945863682545041476) (lf 5436465229) (lf 5436465229)) (node (lf 136905641074869) (lf 801723200399786006) (lf 136905641074869) (lf 136905641074869)) (lf 102265520676922))) (node (node (node (lf 95118293082253) (lf 918823944650850332) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639157) (lf 8855148809891132719132) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 882780301003620360) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 1044943972181000230) (lf 3227907) (lf 3227907))) (node (node (lf 100615985504407) (lf 783720897659125804) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564861) (lf 7527082322370501181480) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 78072573493262) (lf 6376087583) (lf 6376087583)) (node (lf 3309867) (lf 9224416987425234813010) (lf 3309867) (lf 3309867))) (node (node (lf 1315079681447624741) (lf 837769597188259894) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 119310502125705) (lf 882794047180668942) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052579048063144) (lf 127550328438804) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260771)) (node (node (lf 3288670225) (lf 1135024762163740739) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 1108000967859552338) (lf 16174948557) (lf 16174948557)) (node (lf 16577880279) (lf 8560172038198548529174) (lf 16577880279) (lf 16577880279)) (lf 810737552788455440))) (node (node (node (lf 1216014783430656015) (lf 774708756708950046) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8254873651) (lf 7379508363183486566428) (lf 8254873651) (lf 8254873651)) (node (lf 8120901657) (lf 7748272099076415275020) (lf 8120901657) (lf 8120901657)) (node (lf 3244303) (lf 882803390747803698) (lf 3244303) (lf 3244303))) (node (node (lf 84628054252200188107194376) (lf 981879282807103532) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11953868503918762827842) (lf 9150539918246993887276) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 778273) (lf 1098956382188896270) (lf 778273) (lf 778273)) (lf 3506497)) (node (node (lf 89462576903014139050622984) (lf 927843788759089210) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14698520715) (lf 135248588226580) (lf 14698520715) (lf 14698520715)) (node (lf 24562483246) (lf 97863783038996) (lf 24562483246) (lf 24562483246)) (lf 3277173)) (node (node (lf 1378133375436881971) (lf 8043483056850111528976) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1089990970954121427) (lf 8559928836122088685576) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905775325369) (lf 1098960780235997206) (lf 136905775325369) (lf 136905775325369)) (lf 981863889644314640)))) (node (node (node (node (lf 40134926016521) (lf 837753098071392280) (lf 40134926016521) (lf 40134926016521)) (node (lf 134152768102578) (lf 6862891440528599253016) (lf 134152768102578) (lf 134152768102578)) (node (lf 990910679573217476) (lf 675614718144200712) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 68727732019293) (lf 1098986069003108388) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 97316511015049) (lf 1080953531370700830) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107373) (lf 6420223629252828135454) (lf 12685107373) (lf 12685107373)) (node (lf 14967070931) (lf 1044912086343532556) (lf 14967070931) (lf 14967070931)) (node (lf 3244315) (lf 8560181070686570725444) (lf 3244315) (lf 3244315))) (node (node (lf 120958896832669) (lf 954858784151855150) (lf 120958896832669) (lf 120958896832669)) (node (lf 1468216364308684866) (lf 8855355999663247949896) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1892515) (lf 9224254820455253835790) (lf 1892515) (lf 1892515)) (lf 3162451)) (node (node (lf 59926403915789) (lf 1117002669690388552) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 127550328455201) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 1099005860212703252) (lf 16309182643) (lf 16309182643)) (lf 3391869))) (node (node (node (lf 9597722763) (lf 774708756574732316) (lf 9597722763) (lf 9597722763)) (node (lf 1107986675685277846) (lf 6715425574329711493144) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 119311441748119) (lf 74774038757384) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846151871) (lf 882803388063301670) (lf 16846151871) (lf 16846151871))) (node (node (lf 46732801155093) (lf 900812289283219496) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243487) (lf 8043681222930297585694) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 9224317869750525509644) (lf 16980353243) (lf 16980353243)) (node (lf 3162407) (lf 945864780647383110) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627843072142) (lf 918833285130903604) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259970569) (lf 76974471151628) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 882787994900283412) (lf 66527500509225) (lf 66527500509225)) (lf 3440987)) (node (node (lf 11812593806) (lf 1080977167783411779) (lf 11812593806) (lf 11812593806)) (node (lf 5436448841) (lf 1107993271278157892) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040563618513108) (lf 1044917583901671446) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 734170311808974864))) (node (node (node (lf 112711552835717) (lf 954848888547205148) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416622761) (lf 6641584557038233780252) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 891787500258377736) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 1044950569250865190) (lf 3318163) (lf 3318163))) (node (node (lf 118209782210711) (lf 837764099630121004) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548473) (lf 8043618178033072422952) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 6567716508253387145230) (lf 14967070935) (lf 14967070935)) (node (lf 3227955) (lf 9076897078030818508882) (lf 3227955) (lf 3227955))) (node (node (lf 30239724216359) (lf 954863187500105782) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 10804822036) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052578913616040) (lf 97859890626580) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309929)) (node (node (lf 11879702697) (lf 1135039058432458864) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 630578715964833800) (lf 16174948497) (lf 16174948497)) (node (lf 16577650871) (lf 9224254824853300346902) (lf 16577650871) (lf 16577650871)) (lf 837748700024881168))) (node (node (node (lf 113811198713999) (lf 810737553727979550) (lf 113811198713999) (lf 113811198713999)) (node (lf 1126004373065261234) (lf 8043600157037493141532) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384921) (lf 801717702841499660) (lf 14564384921) (lf 14564384921)) (node (lf 3440913) (lf 8560181060790966075442) (lf 3440913) (lf 3440913))) (node (node (lf 972865490711134344) (lf 1116987273641484332) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 117111747322053) (lf 8043618181331607306286) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827025) (lf 891790796242862094) (lf 1827025) (lf 1827025)) (lf 3227973)) (node (node (lf 127555698294953) (lf 963872585778118714) (lf 127555698294953) (lf 127555698294953)) (node (lf 119860593524874) (lf 1044923634303172630) (lf 119860593524874) (lf 119860593524874)) (node (lf 62129722695761) (lf 891820483057057812) (lf 62129722695761) (lf 62129722695761)) (lf 3228023)) (node (node (lf 102816619602099) (lf 7526983229984559317008) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970954113170) (lf 74769206771720) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136904835801273) (lf 108856349081636) (lf 136904835801273) (lf 136904835801273)) (lf 1116971880478695440))))) (node (node (node (node (node (lf 1335429) (lf 734173610880778264) (lf 1335429) (lf 1335429)) (node (lf 1482805) (lf 7600833256674315042832) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1044909887320129544) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 882803388063301668) (lf 2056315) (lf 2056315))) (node (node (lf 927837191354310794) (lf 900809546275553310) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094124085) (lf 9150422815860589019164) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 7231799293808627335180) (lf 14564270233) (lf 14564270233)) (node (lf 3277077) (lf 945853785531105330) (lf 3277077) (lf 3277077))) (node (node (lf 6107160605) (lf 819750800632234030) (lf 6107160605) (lf 6107160605)) (node (lf 125908377247941) (lf 7822320306140008218676) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777873) (lf 7231925395697705566222) (lf 1777873) (lf 1777873)) (lf 3293511)) (node (node (lf 3959808045) (lf 1080966172667043898) (lf 3959808045) (lf 3959808045)) (node (lf 59928551661581) (lf 97867339808804) (lf 59928551661581) (lf 59928551661581)) (node (lf 16174940336) (lf 1107993268392067092) (lf 16174940336) (lf 16174940336)) (lf 3424633))) (node (node (node (lf 92918464454789) (lf 954852741401444376) (lf 92918464454789) (lf 92918464454789)) (node (lf 65424767508519) (lf 8043492068447412797464) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 882780298319003656) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 1098987168514752548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6493974569610265067656) (lf 1134993975838007326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16980091061) (lf 7527046288075924013086) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 7748515293456293724172) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 8560235113882099269700) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 1080959579020197934) (lf 6375596055) (lf 6375596055)) (node (lf 127008023060679) (lf 725157614459142152) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 9224263827654508593166) (lf 16443580645) (lf 16443580645)) (lf 3391829)) (node (node (lf 12617883788) (lf 963882481382768716) (lf 12617883788) (lf 12617883788)) (node (lf 114912858267791) (lf 97867340283954) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727329169461) (lf 801723200399769622) (lf 68727329169461) (lf 68727329169461)) (lf 3383707))) (node (node (node (lf 42333143965709) (lf 810733699330375708) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 6641539521041959993372) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 7748434226463977652232) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056893) (lf 945863679390810150) (lf 1056893) (lf 1056893))) (node (node (lf 1237015) (lf 981877088682983464) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 8043744273325080887326) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 78067741655054) (lf 16980353229) (lf 16980353229)) (node (lf 3326247) (lf 9003056051943247773766) (lf 3326247) (lf 3326247))) (node (node (lf 270353) (lf 981883685752750132) (lf 270353) (lf 270353)) (node (lf 114912455614661) (lf 891801246301208588) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899593) (lf 1098960780235292692) (lf 136904835899593) (lf 136904835899593)) (lf 3473761)) (node (node (lf 3288719405) (lf 1080980469741125716) (lf 3288719405) (lf 3288719405)) (node (lf 7583965201) (lf 1044943976006484038) (lf 7583965201) (lf 7583965201)) (node (lf 66528440148023) (lf 7748434234160559046678) (lf 66528440148023) (lf 66528440148023)) (lf 711647910458277904))) (node (node (node (lf 7527046286980775231620) (lf 1080949679992627228) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711622809) (lf 7822194192156302082076) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 9076743914961557405704) (lf 8120901719) (lf 8120901719)) (node (lf 3514795) (lf 127550597431334) (lf 3514795) (lf 3514795))) (node (node (lf 963870386419851410) (lf 918828887084392492) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1450145) (lf 7822230229749414133804) (lf 1450145) (lf 1450145)) (node (lf 1827031) (lf 78067876003854) (lf 1827031) (lf 1827031)) (lf 3424565)) (node (node (lf 26940786663461) (lf 1116992774085738550) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 107762944606228) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 7248068628) (lf 68726792233005) (lf 68726792233005)) (lf 3211631)) (node (node (lf 16174686381) (lf 6420151563962208682000) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157846519874) (lf 630578721870413832) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 113643749955258445145505848) (lf 8560235088593331830806) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 927831143100301328)))) (node (node (node (node (lf 89070240874628) (lf 774702703288090648) (lf 89070240874628) (lf 89070240874628)) (node (lf 64324987412501) (lf 7600842263873569800208) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771155) (lf 675614713312362504) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980599003) (lf 97863783039012) (lf 16980599003) (lf 16980599003))) (node (node (lf 44531361882121) (lf 927831144039825438) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094074925) (lf 8043699236229295472668) (lf 4094074925) (lf 4094074925)) (node (lf 8255152219) (lf 882782497342259212) (lf 8255152219) (lf 8255152219)) (node (lf 3277079) (lf 9003056040948131495986) (lf 3277079) (lf 3277079))) (node (node (lf 155037179789342) (lf 900815593925050414) (lf 155037179789342) (lf 155037179789342)) (node (lf 954875284611965060) (lf 7896107283534492270646) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2900034) (lf 801718806245687310) (lf 2900034) (lf 2900034)) (lf 3457353)) (node (node (lf 1417261) (lf 927851485340483656) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 127554154201124) (lf 14027432077) (lf 14027432077)) (node (lf 16443662547) (lf 108858899480596) (lf 16443662547) (lf 16443662547)) (lf 3539321))) (node (node (node (lf 110512261177481) (lf 1080947480969371672) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633258007) (lf 7822176175558769311768) (lf 65424633258007) (lf 65424633258007)) (node (lf 47834326425623) (lf 1098953083654012936) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105000128732) (lf 1098993765584617508) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 7674638256168252833928) (lf 783718698635870248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9298010295745849426076) (lf 7379517371482252951582) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369941) (lf 7748524300655548481548) (lf 8389369941) (lf 8389369941)) (node (lf 3522847) (lf 9224317900536851087428) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614550765582) (lf 1135002774548742190) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 126457663258823) (lf 74769341095944) (lf 126457663258823) (lf 126457663258823)) (node (lf 16577798375) (lf 1044913186124136462) (lf 16577798375) (lf 16577798375)) (lf 3359063)) (node (node (lf 3154436111) (lf 1117004868713644108) (lf 3154436111) (lf 3154436111)) (node (lf 122609439662223) (lf 891820487016497220) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028069) (lf 1044917583901655062) (lf 139104933028069) (lf 139104933028069)) (lf 95668450910254))) (node (node (node (lf 1207006484530069517) (lf 837755297094647836) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3825541145) (lf 7822131141761518780444) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068487) (lf 7305793433487435923464) (lf 135804653068487) (lf 135804653068487)) (node (lf 3187075) (lf 1107993268392067110) (lf 3187075) (lf 3187075))) (node (node (lf 47832447049751) (lf 1116985074618228776) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564847) (lf 7379481348182792060968) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 891790796242714638) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 1044950569519480914) (lf 3195179) (lf 3195179))) (node (node (lf 1319057) (lf 1116991671687995444) (lf 1319057) (lf 1319057)) (node (lf 128107132035271) (lf 725162012908371982) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 107756703219732) (lf 132506789159081) (lf 132506789159081)) (lf 3162467)) (node (node (lf 3288703017) (lf 1080981569252753494) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 1044950573076250706) (lf 16174948559) (lf 16174948559)) (node (lf 16712130775) (lf 9076599807470062682134) (lf 16712130775) (lf 16712130775)) (lf 774698305241579536))) (node (node (node (lf 43432789811215) (lf 1134992876326379548) (lf 43432789811215) (lf 43432789811215)) (node (lf 516155) (lf 7527055294175667142684) (lf 516155) (lf 516155)) (node (lf 5973385241) (lf 9076842994153359736840) (lf 5973385241) (lf 5973385241)) (node (lf 3244301) (lf 7305793456577180106802) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346057) (lf 954857684640227372) (lf 48929945346057) (lf 48929945346057)) (node (lf 680003) (lf 8855256905078282829868) (lf 680003) (lf 680003)) (node (lf 1826975) (lf 945833992576598030) (lf 1826975) (lf 1826975)) (lf 3408193)) (node (node (lf 57727112241161) (lf 900822184887869498) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698537165) (lf 127554154201108) (lf 14698537165) (lf 14698537165)) (node (lf 24562761806) (lf 891810587452260372) (lf 24562761806) (lf 24562761806)) (lf 3342703)) (node (node (lf 8855234388183685070992) (lf 6641530507245635469328) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 120410819158163) (lf 639585916427550728) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775554745) (lf 1044917584170647574) (lf 136905775554745) (lf 136905775554745)) (lf 963859940119330832)))) (node (node (node (node (lf 1122313) (lf 810731500307120152) (lf 1122313) (lf 1122313)) (node (lf 103366442524850) (lf 5829873772398985314328) (lf 103366442524850) (lf 103366442524850)) (node (lf 134704738771141) (lf 7305586267904576503816) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298289549712696230074) (lf 945863679390810148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 79724190736521) (lf 963857187447791646) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107757) (lf 8855419025868775440412) (lf 8389107757) (lf 8389107757)) (node (lf 14832853203) (lf 76973061996556) (lf 14832853203) (lf 14832853203)) (node (lf 3473689) (lf 9076897060438632464434) (lf 3473689) (lf 3473689))) (node (node (lf 6241361933) (lf 927837191689322542) (lf 6241361933) (lf 6241361933)) (node (lf 1630279) (lf 8855419042361449857082) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 7748515294555805351950) (lf 1876131) (lf 1876131)) (lf 3440975)) (node (node (lf 7315234853) (lf 981894680869027912) (lf 7315234853) (lf 7315234853)) (node (lf 114912724033677) (lf 107762944606246) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880243) (lf 115455969345556) (lf 16577880243) (lf 16577880243)) (lf 3277179))) (node (node (node (lf 900812294115631236) (lf 734173611149213724) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 135801968418967) (lf 8855211858086892765208) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215052822) (lf 891787497707978760) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104597278908) (lf 134148204101668) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 115460667523219) (lf 837761900606865448) (lf 115460667523219) (lf 115460667523219)) (node (lf 4228341791) (lf 9150422816960100646942) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 9224263826554996965388) (lf 8389369885) (lf 8389369885)) (node (lf 3260709) (lf 1126007667170312260) (lf 3260709) (lf 3260709))) (node (node (lf 999887088878010510) (lf 837768491234181172) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 57729259987013) (lf 1044909887320236040) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 82465788182548) (lf 66528037642313) (lf 66528037642313)) (lf 3539287)) (node (node (lf 3154436111) (lf 963883580894396494) (lf 3154436111) (lf 3154436111)) (node (lf 5436465225) (lf 1044942876494856260) (lf 5436465225) (lf 5436465225)) (node (lf 139104664461525) (lf 882787994900414486) (lf 139104664461525) (lf 139104664461525)) (lf 113260637044803))) (node (node (node (lf 112710479126669) (lf 918820090991370268) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639145) (lf 9150296715071022415900) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 9002893888271801679880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3252619) (lf 108858899480614) (lf 3252619) (lf 3252619))) (node (node (lf 118208171548823) (lf 810742501865848876) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564857) (lf 7822230227550390878248) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 1098956382188765198) (lf 6376054863) (lf 6376054863)) (node (lf 3326251) (lf 1098993765584830546) (lf 3326251) (lf 3326251))) (node (node (lf 160531650773029) (lf 900819991971561526) (lf 160531650773029) (lf 160531650773029)) (node (lf 128106595147913) (lf 891801246435426318) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 7248052244) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309923)) (node (node (lf 7583703081) (lf 1117012565295038554) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 1126027460996972648) (lf 14027432081) (lf 14027432081)) (node (lf 16577880247) (lf 882787997585014806) (lf 16577880247) (lf 16577880247)) (lf 810727102260609040))) (node (node (node (lf 1216014783430770703) (lf 774706001822973982) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1007675) (lf 7822230220953321111580) (lf 1007675) (lf 1007675)) (node (lf 14564384981) (lf 639588120148426764) (lf 14564384981) (lf 14564384981)) (node (lf 3293455) (lf 9002893911361545863218) (lf 3293455) (lf 3293455))) (node (node (lf 119307280507017) (lf 1080958479508570156) (lf 119307280507017) (lf 119307280507017)) (node (lf 1459208065542299714) (lf 9298113870836938735660) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 106390194915959185433296928) (lf 1107963581577854990) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522881)) (node (node (lf 89464347826477860678582280) (lf 927843783054745658) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15772377295) (lf 137449758998548) (lf 15772377295) (lf 15772377295)) (node (lf 1974385) (lf 1098976173398310932) (lf 1974385) (lf 1974385)) (lf 3342709)) (node (node (lf 168228903354419) (lf 6198817656675055681552) (lf 168228903354419) (lf 168228903354419)) (node (lf 981902380739747986) (lf 639585921125171208) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905641238745) (lf 9076897045045469675542) (lf 136905641238745) (lf 136905641238745)) (lf 1080953530431176720)))) (node (node (node (node (lf 40134926082057) (lf 900809545872900120) (lf 40134926082057) (lf 40134926082057)) (node (lf 134153036538034) (lf 8043483061248158040088) (lf 134153036538034) (lf 134153036538034)) (node (lf 1098999269854716114) (lf 9002686722688942260232) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727329366109) (lf 1107993268392067108) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 114908697059465) (lf 1080950779504255006) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685107357) (lf 7600815249972386922526) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 76973062012940) (lf 138003676356819) (lf 138003676356819)) (node (lf 3277083) (lf 891820485607211076) (lf 3277083) (lf 3277083))) (node (node (lf 990895282853224588) (lf 963865988708352046) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1468220762355195970) (lf 9298077857433082495048) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1990891) (lf 7748524301755060109326) (lf 1990891) (lf 1990891)) (lf 3195219)) (node (node (lf 103365905588364) (lf 1117002666804314179) (lf 103365905588364) (lf 103365905588364)) (node (lf 5302181903) (lf 137449758998566) (lf 5302181903) (lf 5302181903)) (node (lf 2007157) (lf 134148204101652) (lf 2007157) (lf 2007157)) (lf 3416479))) (node (node (node (lf 1155211) (lf 774704902311346204) (lf 1155211) (lf 1155211)) (node (lf 1107989974220161174) (lf 7379517368183718068248) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804250415303) (lf 1098953083654029320) (lf 135804250415303) (lf 135804250415303)) (node (lf 16779231454) (lf 1044932977064558630) (lf 16779231454) (lf 16779231454))) (node (node (lf 46732801187861) (lf 918826693899681832) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325111) (lf 7600977379558972555294) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 1044912086612508684) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 9002956972751445442630) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 927840490224205876) (lf 1318945) (lf 1318945)) (node (lf 99135754527527676485877828) (lf 725162012774154252) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621357445551554600) (lf 891795194289242132) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3318163)) (node (node (lf 104465417232526) (lf 1117005968225271886) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965261) (lf 1126007669787672644) (lf 7583965261) (lf 7583965261)) (node (lf 9298276040563618513076) (lf 82470620151830) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 684626312694005776))) (node (node (node (lf 6346382602072256233604) (lf 963859940924637212) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416622745) (lf 8043537106642709839900) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 9002902895471056437256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 115455969345574) (lf 3326211) (lf 3326211))) (node (node (lf 819742003801809042) (lf 837764093187670060) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1548465) (lf 7379481350381815316524) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 7231799294908138962958) (lf 14967070927) (lf 14967070927)) (node (lf 3277107) (lf 9224471030620763357266) (lf 3277107) (lf 3277107))) (node (node (lf 161631296618535) (lf 963870386754863158) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595131529) (lf 10804838420) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056427) (lf 107756703236116) (lf 2056427) (lf 2056427)) (lf 3342697)) (node (node (lf 11879702673) (lf 1135039055815114819) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 630578717038575624) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 7748524306153106620438) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 900809545336029200))) (node (node (node (lf 113811198828687) (lf 810734798842003486) (lf 113811198828687) (lf 113811198828687)) (node (lf 137451705696443) (lf 7822257242551085383708) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368585) (lf 882782497342128140) (lf 14564368585) (lf 14564368585)) (node (lf 3457297) (lf 891810590002561074) (lf 3457297) (lf 3457297))) (node (node (lf 972878685320454294) (lf 1135001675037114412) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 125907840344261) (lf 7379517383576880857140) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826977) (lf 945833992576614414) (lf 1826977) (lf 1826977)) (lf 3293509)) (node (node (lf 127555161366664) (lf 963872580610580538) (lf 127555161366664) (lf 127555161366664)) (node (lf 128656686547082) (lf 88520753250326) (lf 128656686547082) (lf 128656686547082)) (node (lf 111225898279994892218925104) (lf 945863679390810132) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3252619)) (node (node (lf 8929061901273753084066) (lf 8043492064049366286352) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1744981) (lf 74769340989448) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933528) (lf 115454224154660) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 1134996725959720976))))))
set_option maxRecDepth 524288 in
private def p27918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13da3a0c74709ed1c6e3a284f68deb1d0c27b46f38e8213da1e4c71b07910b4e37a82d28cbf1bcc16940018cbe00021f1c2ef07c50f9e17783e68127051c049432185da0c82097c141025d3f960a78fe49f9700547e54fcd829a3f327e4c29d1f093e0e0a38fc88de311fc7c140af829e02ba054c14f0151029e0a780a6815b053c05640ab829e02aa08dc14b023504f60a4813c8273052409c4103829a040a07ec14d01f903fe0a680fe840b0544102420182a208020ffc15103fd080e0a88202826f052409b413b829204ea1b4c14f06d103660a680d88d930b4c37887890d911e1e0fd86df03151d3e30c86168def0b4c27b87870ded1ac628786b10e9d1bb637682d28df30b4c37c86f69ecf07ec0c686df9ece1b7a0e1c03d012e018a0dec1bd05b2070a363c2ed0d8d055610681548cef1cfc33b4f45836a063277dc51d001d2c7e2f185ca8f031dac3c047978ed61e5a18ec2ed06391e5630d857913bd1d4e30d850f0c121e543a9479185da2c7a3b4c77f0ed11ac63c886b102ad3bde20e85bc8daf1b5c30586eb0f313bbe1768efa8ecf1e4c3b34b1f9e8a058a3acc7590a1d2c7613b8ef6942b0bbc7774a0d941a285403989fc8ea3143c3a8831c95e72c7c5798563163919d6091865580ee000432a86749fd7050c05d824f01e91c4607a83450d371c4434d45ad8b5a16dc2924fe989c219121b4c3dd03da02b21b3c3670a0e0da27f3c3d3097614327f2c3db01553f8e2dd84c30c65047e0a5811e9fc3165c7efc0b507f93f7614c86269fb71aa43484fa1802614a47d040d981b209647e64fd988f213941e6850c9f4b13dc7d2812e9faf051c02384b502313f560a18295008a04627e9c2e105be0f5c02b80ae9fa308341088d6e8cff094c23a84f70cfe03c27e7c03f06f93f3623e80fe8d8f1b1c0b04fcb872600fc03046838d061c4637c87108d031d2c3404fc983b20f1c0484fc78b16149c29785249f8b15142924fc38a46003a7e0c44b01c13efe009834d06213ef60a2825308ea03c47d485e88d4f1d2c3534fbb869a00e2357c52b0a4919a633486ae8ee314e4128857f8ee215fa7dcc27703153ede1a680349f6b07f413e4fb3853212dc3128f930bc93ec616980f30de21a563c486949f5f1bc41694fad828a03d404a8fab8d2a1e2433e46e98f4e1ba27d4c78d0d331d2c34c4fa78082003a7cac5a31f293e9635487408cff1a543c487448ccb199433f46a98f4e1aa22e6c5cd0db61dee3c9877a9e2309d47884fa39e5a07da7d0c35f06213e7e17d8f919f2205627cec03f001d1b4633486828caf195c368818a9f3702d400746a582861a922aec59f0441156e2ae85110ab53e663c5870f8ee61c3a365c6690d953e5e78487029f2b0a4c3144f938f0a1e763cf879c9f231ae437fc73f0dfd3d0e334869a8c9f193c17b46598cb20f9a363c6c71e860c7a7c7c44b06653e36108815a94d713ac2864a6594ca0a341448a6a94cb299414b8a889f170b4c2f386630de13e0e1e98f828d471a8c08c4f89854a04760a5811c9f0f0b8c16b81b8944301c40378a209f0b076c0d24f8385fa0d927c0c3cd09be3dec286836f08fe0c527bfc3d90b113df627f82e89ef712e425d83149ef328940368a3a8ddf1bbc1694eed8a1e3bb40c44f298af215ca6b5c22b1ad51e1e334874c8d1b3ca434646638cc61e1a351c4f70d461e7c3a1474989ee10243a187278f3e1c9a333c6670e9213da7bbc7930d191b963cf86e49eeb1214301469d8efe1a727b9c52906252e4e2a886048dcf2e4c17446a58232085435287890dcd3dc62c9852481f7053407d4f6f88fe3db61e982fd06d93dae5af82e89ed31a7c7b3c76b0da53d962cd852482030534080413582920b0c09a4f6380ee3d863608f5f8efe19d27aec0b51aa53d6e3cf86a28ee30b4c3b887730de51e563bf87949eb30d2c195472f8f4e1cba38ac7a70e293d5e36687618f221d827aacefd02bd3d4e22485de9ea31b0c347c76b0d1d1c1e39f87068cc31b1c1f386610e493d3e0d7818c9e9b025c0414f4b9e361af235fc03d0d7d3d2633086d69e8f19843634f458d8e0c847a1c6610e113d061778f408ce71e4c33946538ca6058a792c22d1e4a3c827a0c32107ce1c1638287930e3d1bee17d864f8df6193c326c64d00013cfe36881570cae1ad235dc6610d753cf60a882789e7700541c983149e73068403343e585de0f9279bc15b1e361b3279acf090e393c060008f0102b51a163c886849e67044c08647238e7e1c8a390c76b0e413cc60d881888eab1d54177850e9e5f0f9432cc7210cb23c7a796c7230e7e1b82795c1b702c53ca63c986da9e23143c78881fa8d7f005400746538d7e194c36d81fa9e4f044c06241f583ea3c960b18f239dce1b6a790c22d03f53c7e3aa850e9e3b1b6478dc7910d613c6678b8f110a1d3c5e10681f89e2b083c789c50f03f23c463aa8f0f8ed61b7a32ac77f0ca93c36777818a9e1700f40424f098f221bea783c03d012e021277ecefd0d7d197628787570cb7197432d80009e0b0564781c0011e031ac43c8864c80a3044c0284eff8e0a3bf632986518ca2000277dc50f06421d463a88ef98f261c1277bc50f1dda063277ac77f0da13bae775818c9de71d4c2874ef19dca3bbe2878eed8da21dfc3a94eeb82c63ba63678ee78f261afa772c1b10319) (q (ReplayFast.packedGroup 6 0x42b6856876ca2870db4198514185a213bc09d513f897a18d289ec5a31b9901f60ef807d015544ee27086150c8144e61679124a26f0b2c3205135865e0ccc88fc4dd223d44ce2bc8568a263132408f512f898a047a896c08b004544ae73e83391ce544a6260850ca24f13ac321466d853e017a012c02505ee19b4380512589d61912891c0eb004944862a881848d93128c81b41758d9205d288fc4791fcd447614f811ca2370e441a4850ca2330b2406e84e902792d7e0898b5e9e6b3cd417d5117870a0bea79acf3507c944562178f40a2270e1403051118b3a0fe2887c3cf221b07842c4510b87b2160a884c4e9026d441e23b910589ca1432881c4a30701080e2cd8202a203166c10050ff807a025c00881c300c243f6154811ca1f701042af8380a0af174c82b50f988f6180a22cc47707d2116287bc0b3089a16541fc4b9384ca2e4a87ac0b908d203c2879c0d501fd43c612685a30bc943be27382cb0bba1902876c2ab0c6943ae2448267020543a60f680aea1cf11e424380e29fbb122407f4fc58a923f12027c199009e3f740c44ad78912181252eca2d15ae02ec52e50e586b61562871c51d0a2e1552870c4a30b32437e1c0800907f5437625d84c107f50a0e033806103ca02b2140cdc70802370a10fc28105aa0a0a10ec21f05ba08720aac19702a9436e17e837ea1b30e141ce837ea1af041c54450d5823a019a869c72307c943467c882f8a19f0eac1c150cd85d61972865c8d11192158c4544b13841e400a560c6510e8640ba554c4271f452a3e5478ac1020a2c4a552ca431552042455250c9812e00d2863c2770319431611581f6a187178c2bc89daa1830bac7aa50bf88a608ea58dcb1b020a2a6a0e1c01103851a0e3418344a17b198c38d50bb9e1e07da85cc53b02ad42de3a28568a16b15e447c465985de1962859c041010d42c677e8f2aa15f0bb432e50ad8cee01da855d02900ed42a601f839306fd429e00d8faca14b068402f50a382da057a850c21102b13cb679681f89e9705b40ab8f4b02bd1d7e0af8f470ebd427e1778ef28b93178c2e4509d824601da36bc6d70319426e0db815e81b7036c09c50998362057a79fcf3f0315425e3ce86f4a12b06c40b14f2d9e5a0f92776c1b11dd93e5e7cb831ca127000c05580a903d200e2848c4c5211f0a7c08f508d83c2161a845c2cd0275422623f847706551d862bc87610ad1421e19a8556a10b021c041908383be02ba840c4fd08b13c961388f24a0ff2df4174507d858609e283dc23102c141e616f82e3043541de14d8278a0eb08bc0fd50738272021a838c7731ce141be5a482e8a0db0f542c4506b880235a2834c48301fd419e0f385868f031e0436150658c4212ac37b5063885a0c7a027c199009d418605a8204a0bf144419750199e921dba1afc531065d01a61af901880cb01a40018064a0bb185c1658fe8a0b7004401c5059854e18da82bc25b0c0141568288060a0a702d410146578cae1ad211fc385061d08f611f82d704793c861388f20a0a30aa40d0504f84e23c52826c4150625412e0b78160a09314ac20a8314a08f08b460950458e1e1d02821d03907f5127e24c849f0a19410630b863705aa19123b0c7610c9940fe72381af1a2d40f620a903b87f240e60028314a06f16641fe50358132017a819cf0905ed40c61e78586a05f15e429f502d880a0f8a815c58d0a4e14927fdcef51ff540a633b86d4a04f077c0dd502580260d341895023868e0cba810c53106960cba80fc16b02ad40760da8188a03706d4776501980263dca80ac5312029405e11881628d5b1ab416947198e321d0280ac34b0661404e23d8600a02314a4292500f841a07da806c2dd0341172e2e5853d02c1402e0d78188a013065c0ad5007812e00da802c5e30b511e7e3cf850e8d1f03ac068868f1e3d400e32d86e103ed40060fb80bd07c53ffe10781f69ffb132c156811e9ff709ac0c54ff98f0a1e743124ff787320c527fac1971fd93fce21684311b553fc620084051a9d3fbe70e84031ab13fb60b981569fd705940ab47238e461ae27eec6710da928861058a209f4710141078fa307c53ef60b280389f77163431586169f670e141ff830e8f13100c3c44f9581163bcc337804e9ef30834510c1f70f4f3c740ad478784e21e1a357c58d0d5d1e7e39183e28f27194477c831e8f130f8c79a82fa8eff07dc346c68d01a11dd61778f008ee7166c05882048ee30bbc32e466185de1982388c4730e211dae0eb87708d47050c35147638c8e3eca33fc1450cfd1a9614886a48eb728847bc475788de3faa3a6c6491f791d2e0098fba8e7f191c7ee46eb8c923e5217dc2eb05f517a632485e88bcf19242f341198286046217ac2eb05e90be617582f885ef0bac17b45e58c921792311c6470c450c6e176831a863f0bb418f4095828e0252048c147012103d60a280f481e3051407840f3828a03ca312c6470c4918a632386288c4f191c31346ad8e961ab2000c6eb00011b8e37586e28d171bac345466d8dd619b2350c73f0d411a2639f86888ce31cfc33847198ee61c62389c7730e251cce3c487328e531e24394470d8f121c3239dc79f0e751ce63d387388e8f1dac3ba469f8ed61a7a343c76b0d0d0f263bf83c88e8b1dfc3b1466f8efe19ba3a1c7930eb519ae3c9866a8a1f1d5c28744f78e9a) (ReplayFast.packedGroup 6 0x52455a82e10a0a0a4414c8b050a8a2c6a353c14d1482052c541814f1426052455a8509027e0b4c37786990f3a19f45888b930c3e2c54258846f01761bdc09380f08cfb1a6434084731131187e2cf85b1163612dc31245bb829e284c0ea81d915ba46a458b426f8292287c30f810504de11a423a8ac71596157627f82db0a93173c322426f8292187c082814f13fe0a2c50f82e5027e0b841378aa1003207541278bd71592192c1e3854905662acc17a8acb0a7216ec7d68095017219f455686630aba17a22ddc14902960b841738043008a06a45524549849e075400c82d314fa1a04380426f8292187c0828a1f04de091c1298ab305ea2b2a2a2c5b30c6d0bd627f82db0ba21912137c26f0c3e04140a7814913fe142c17382f503b2151217ac61f020a052417a8aad143e053c4ff813f0a920a2c7d7869505a61a0444c8abd13ea2b2435386f90e5a1e9444d82e10a0a289c31b859f0b762b142588a5285eb04fc30f81050a920a2c7d78695143e02e417a80f494a702ec7eb864f0815289e30f8105235e05240a582e105ce289c566873f0ac6068455249f58a160b9c2a785889133006c1e280f50e03044c04a45498292192c3248ac923522b2a17ac1490c3e041428582e705ea192c2a2c58715910bd630f8149020a226c50f814f13fe0004380872500362af400b80b911320a2c8d78509027e052c28585050df23ebc169872d0d2a1a9c0788fd7151e27d456282f505fa2efc1b685490a8a157c292902b0b32106a4facfd7029e0524285850509623f5408c80431f2a0e6c5a682f10082459c2048b6b085e0f9a30fca1f05ca053c0a4813f02960b8428282e714a627d415b861f153618dc53485b30b6229e45498287049602f42378b2314fa297c8d48a9703b23ebc34a80f5002e006c8908a8a94fb00640ea8adb01e929a628282e10296187c54d86370292294c15b8a1f0a160b9c54c825308ea29f42c48a9715720a248d28a6897b3010c04a4ab98296053c4fa81d908ea094c324859f09fe04fc16d86f90f1e3f8253ec14b1532192428282e10c6e167c0a48a53056e053c4fa813f0a160b9c29a85e90b0e1e3c54b81d90df20a240d08a688dd313fc16d860d1f8e191230fc1490296294c15b814f13ea287c285828d0dd22a6430f8535157211d4129864709fe04fc16d86f90f1e2f6230fc25308ea29f4323814b029e27d427f813f0a160b9c16d8589152e076437c82d30f1e1a0434c861f17b32f6c2f3461f8f4a18648d7861f0c46178c5ec91b18b26157c30b461f82960b9c2858589152e1e943c7814f13ea0f1c23a82530c8e218c0a48a53235e04fc30f862509ee16842d1812b024e1d647c180f10d163c9a30fc47509fe0b6c30f8fe1a2b62f6e2e2864494fb13fc16d8a7d0c812f5e28582e70b0d29f6323814b029e27d409f850b0b8a29f429a85e70f1e1be455cc1d103b229a48338a9694fb46bc5ed814b0a160b9c53e4ab78b2e02d410285dd1fc129f62c48bd70af22a5a374c4ff05b6191414686470292052c52982b7029e27d450f813f0a160b9c2e285d114fa03241238587152e076413882338dda1ba41194a878292052c55b8107150d288e0a4814b157128760a4814b029a28740838a22a35f181c8d6c4ff05b6190a8d5cf83022603c2513c105096e2b3250fc149029605345138105143d42f6324825308ea42f42f351a98a160b9c2a68588a34f0b9c16d81baa1af199432f46ad8192091c356812e9573435c55c51a585c20b9c0d04f2583623c927c0c393002a42a41c08f810621468e004855f0946440c1fa84c12343455c2864ff1859e07027ddc4bb1f753fbe7f88feea33f12fc87e519d816213b409c82d505ae0b24161822103fd466e17782eb18a146660ca8156a2870bbc1758ea6973b46448a14b3784be120c0814b2f973a2cdc0b68b2e973b05ac0b98b9ca32f06d42b9519588da16842f2505b8156416c056519383ca02ba20cc417083214323d3c1970f4d464619883cd06653cde79b818aa31f03f423e848307e946361518216a15742ac0c6518b87020f2c1c1518980260c3a8c3c33d02e63fb429f91858e861aca8c1c3cf0b11460678f86871e1e031408481f8a2ff0d34198517d834623927fbc0151fed45ee1c9837ca2f30d2418951078796166486e8599206e441c1fd5177832a3c9c0ad86870d6d45d617586faa2e7137c1c051718a5e40428b7cef30ed23ca2797c2ef1e5d45b60dd8080a17f06740ab50a585ca052416d814d01be42fc0704ac3829e052c17082e7214928960a4814d144a0334561516b829e05240415169829e05248b3c3ab01051e9e3d381f8945b082c5164fc1829205340598fc095b71a547d74a3f85321892508c14f029a2b6c51f8019142107f60fe821680fb0f4403e5165897e047a0d3c357065d068e0d182df034d3eae01c803308f20f6c286445f84a611d40798fab0125116e22f84fb08b5458e23c8454a2c301b415e812ea2bf0f04256871aa2bb095c0ee8182a2b7094c2f2515989de04f2223c0b50b3a456c1028135826a0b0c09d844722b1456e2ce80b50592446409d915989c60ff28abc47f08ee0cc28aac2cb09ce17743224fe3854e3f8a8a9c04107560dfa8a8cf7f0b120f7401b514f808202128a6c47b0bfd452e21783e2a2931a2c380514787aa42328a2c3cf0b05))) (q (q (ReplayFast.packedGroup 6 0x7b40314b8187522a125bec00506ae00e25b8c2a303412c8e0a5814f00bd2c7e23b84249637186c304456b82b615ac58cc7450d692c5e3268f1b20112c5605a821c96230ce4868470584e23c3218dc03f08be0dfc246839d07ce1c1418d4b0d84e21e9a582c2bf05d12a161c78a8495fb14542888afc8c67184c3194afd8872455c1fc4633854218ca578c27103f12b761c1918b22092b5e281850708492b362718136959709c466e4ac984b203fa563c49707f52b160ef80ac950f2a1c66b820b1a212af60ac86b7a1761ada55cc2cf0c852a6625e862e950f08341088cca8dff0e7454c450f85d6143c37f8a86956b09943024a878a262a1c3334ab3816a0802556c43906612a962168a68950f12345434aa1897213041c0478182da08c40b08781163d2a6e2468f4095330cdc17ccf9705f12a5e2518a23220e0e0a549c4b90a192a3e1ab833095170834862442388a60cc2210c4230a021082544c2711e3116a62d48427044617842ef4a87a22e0e02542c3950a192a0e252811487c710bc1f14a81a23e0e0a53fd089083529f629a852c94f3144c53c43e38a260f8a53dc37f07060e142468f3494f33cbc8ba848d070a0e02536c0c51f1a04440c7806687c70f8c38f871d1df23c2417d90d906411ab60a286ac94d30bbc3cf464f85d6193a205c46f081515760a2855c8a8b051c2a24129828a04a2127c147049d1c460a287108ed719243b542438566090a52fc03f1f0129660a3915e94af0d1c88d4a5585d63e7a340c3cb0d01294e12590f494a314a48724a4f80224322524c52b207916be23a85ae84df14bc137413f8a5e04fa51fc4b7147d06062ce8fde82ff0604171817e948f11d48ad4a458082459a520c03f22f5289e12c90f288b3137422c4a238abe440a50fc199031128762af90e08e7f12dc39f4a17808245a20d3c531034d284e168915893ff12145c949f584ce2b5a4f8c47b20ad26061ee90e8906f02d488847a384ce3f723abc2c522751cb626390ec8e03167483046f78b3a414a368c3d101551a9e15584c30c691a062818507079a19fe188830f0a56107a33ec2d905c608e2333c4051e5d187e0db8f2b0aea18363b486c08bb711c429b85e68bab076c0dc45bb828a092c377454383d6150c8c14243850e090c32f41fd85c60b7c0fe45b9879a0dfa2d7c2530bcd102e05d80f508161c9c34945ad8d2a03ca2bfc14902960b9c16d806b036e0704522455d88ea094c7d8454583b20f1c2bf44d58292053400280e088bf00fc1c042f59de63bd4805424f849e29f2137c5270bd6154a09fc5270bd61552094c25308ea3e2a08ac14902960454094810b02122f5c52a814d142e20dc27f82db027e146413786450bb23f1c2ed80e514a229240668b7f0af22df209fc13f04df1414170863709fe0b6c32291b10c8504fe137814b022a04a4085814f029204244f58bd714aa0f1c325814d142e46bc09f859f05ea2964255828d0c4a1e8c333846908ea29442ae8a5685eb052c08a812902160524084883705c2141431a858d05ea16e4306852485eb09bc0a581150252042c0a4810917ae29540a58149148e141417086350b1a053c4f583c7029a285c41b84ff027e0b6c322860d0b8a14942d685af149e295c25480bd16e215e485e426f822a04a4085814b029204240a68a17106e13fc170850505b6134452886450c8617742ea85d91492157c29286170c6e16dc2dc8a4f148e07fc05e81f316c504a60a48129110a1972096c6370c2d04a60a58115020e142c17381290b0e2a12094c115020e052c22f8a6d0252053c4f884d5143a13fc170850505b61914321826f0b8a2a1c23a82f509562a2431b860d0b3e04b48ad85d90bb61e0c5408a7b0d52033c8b0445f8252045426a8107143a13fc0a582e10a0a0b9c16d86450c8617141378a8708ea0bd42558a890c6e18342cf812d22b617647f885db0f062a040358a7b0d52033c09742f5822a287423a8253029e052c08389f1078e0764325812909aa04fc170850505ce1bdc333878d0bca167c31b81a114c909be27f82db0c8a053c0a5810713e20f1c0ec864b09aa28741728149027e0b8428282e7029a0bd42ae8a7b01ca2a04064824716fe11a42bc907f0bd618dc5c09065144504b60a5884d05c2141425584a9151229fc2d686368253052c08a8107057a469c536411584de142c17381150b75049e7fc85e8822b05341378a410a8a2c6423a82530c3e052c541814f1426052455a813f05c2141417381d9078e04b458d86350c6e049c08a829503422bc2093c981029a29040a78a1302922ad40948125057a0aec22f8afd161a1ba400b801922ba2b7208ac127078e076437b82d3022a045c34086991f06048c078412783b2049a096c1d908ea094c14c867d024f04b4095812705a61a0434c91aa8cfb0a6425b83c703b211d412986f709ee04a409286d11f06044c33f45458c3e09bc0a68a410a8a091c380461f84de142c173864b0b77161c58b454584de1cb42a285bb029a29040a58a83029e284c0a48ab5235e1424172813f05c2141417382d30dde1a0434c867d0f3a2c443538add00321d5c58a861f0c6e181458d854b096e1cfc58b83c70ac602545788899808606a2353c26f0e5a15142dd814f142646bc8d486a7078e2c5a396c149156a0aec380c2f5161915160a5826f1506) (ReplayFast.packedGroup 6 0x6c48a54f0789ce190a35bc6b71ef91aee35d8f06a007083480151a387560cca3c3c1970f0d46761a985f70aa51a7e091869f1e3d46162de82a7042d0a0e2628282a303157c1c1517b8a0613f41e984a506f93dc62af8f709503285c1d58a8122a518ae2e085bf0c5610727b2c55f1ec942567739094a2eb185c8b4c2c50c89459e2e185bd22bf098487c4bd78abe2f5a8aec55f0b321492775c271045606c4775515b88a6112405b509b841e389a832c16d21353a1674280b520c9456677a90c69f330b3c8934f578bce3e641a245699eae15a28a5c1970311070e5ff81c318f5452607580c2a277065c7bc5135a20e343a890d185205d446e5b082d28e0b0bac382509b9dfa426a1d7c3af074e143288bc44f075e0cca888c5110666464428a83a9234534b68838d2c9fbb0b640d046fd9b1e3f7465942fb8dfa0bea883c5130a2200247cf4cd38a2614440048b6f19a5440e0918cc7836a42b23b4cd4b03621da25ebd0ff0942126c5eb476996ba144c28880091de645bc3b4839d2206331a856d0ad1e511a7e34f810ea20b0e7403b4ee584e23b92881d13506fd43fe1c18b8107013e7e8a983ab142e3e7a329c1af0ca543d60d886529e07065c7814cc78af2144c1c1839d0756465c66350e98a26144400490e8a1e7177c1659126a1db10fc19850e995424682669ccd322a60eac7cfd1350705370e6e180b51f3d43966b680b11a7943866b680b51afd43666ba80b51b2d382e70580b3016a369a6e1cdc3016639c285ecdcb0166414a82bd057016a42f2868c0b11a893a166e480b31d0943261618138a18b079c2c246b182da1ac285ed057016634ea306c5790c1942ee69e80b31afd3e5e7cb8758a173360c2948d9a9d633ac429585291dc53c5e0cb82711e061b7c78b472b8e1e1caa336c66d19ad42de69b80b31aa542266cb80b31a8941fe70d852b1c6d419674280b11bcd382e70580b11b594186717852b1c2d415e6a080b11ae1414e74380b11bd140f60ca8f00a0673aa42958ed6a0133bfc0b686bd8d7a3c6c7be4ff99ff23aac2948ed09ff3149c2958ea69b5336a42958db09fe305b48cc452d833a14b27f0c2111d253f7e0ca8f8c9fbb08448bb4d43833a3e323a9cd730162350a36cc6850db11b460f486d08927124c13a87529faf100c2008d9e9f8f079c2c44fb18416320a545ca8b1e463bfa7d7cf2303ed2bc61078af09f5b08ac7954f9f8162374a3afc57902de1d7c29f4f978d763df27cac39f036a3e2e09190aa9f0306d433a4f7d841605627aec255042d1d3e246874f0b553d06176865a8e0b065c3824eb19d66149c7584f3584e239e23d3c27104161e9a786c3d50b053c1e10590089dff05b477f4df19bb214a46f84f059e0a36142948d9c9e0b149c2958d809e0709c40c54eff8456058258cc0e901a12a6e07480c294f70cdc6164a799c1a05bc6fc4a55963215a22e6c22f0b991e661058b168e4b100c1058a548dc71b8c3cc46fb832e2882000c00123021c941f2466782e63c12012c0251e190c7e35d90a085f3101c76b4025816202d4004851305f21dc48578d8b1bbe199c854838306fe3a6c18f838518b203ac37d8ebf0a4e3aec19e817300491bee10884070186452417d466785f202d43b890af0cce14ac74d8ebd05d6065c7768e528ccf42bc3b880b5074a0be46c580b11bbe14542898ebf233a084453c8e9b0a520e4c75d85831d7a117c37d8579032e199c7c68c590d721ad4075864f0d123bd444f80c1020a062a53cc0b51d7e0bac53c81971d7929e605a8a6d8e06362a18fc009063d1bee22f83ad074a02d400280090df51d4678d8f8c8dfb42dc37e47039e063e32306c5730c1a428a37dc4a50df61404550809706d60c3a37fc16d02e630e237dc0b5000a00241b784a5097e018218fc097063e138c041464f9e063fd218fc009063d14b685c85688a1f0224031431b800a00241088a6c85f302d418d8e21016a0024289852d1c560be42958e17066e143c1bf83850c9d143e176839d0ea10be605a852d1c56145428982f91c2e42a41ce919d0a1e38b2296c0b50a4e14a417c8e168a1f0bb4004865122de3be40d5831d01020cec04b8c2a85f33d7405a8e2f080e0bb4004851305f20dfc1c286fa85f302d47ae8e2f080e0bb400280090a2a0e748ce82f9066a0ce46158097010200dc0d581651eaa37fa18dc50f063614b2333c36f093643fa296c52b1c2a35442018a7886430484041431f812e3c1c1f180828637143c295852705de02c4289831b1c323bfc6d4842f00120c7c190833b073a309c1c18f07012e020c27183e3859a04e218dc0b10a260f8c2018d371aaa10bc19b831f06361c0c1c2903287c702c400483e314f61bfc6d7450f8a2614b47138d510a1e3d043338e148a1f354420280090a52143c70a4a7b8012144c53d452d8162144c79a8f410a5a36a46d88d370ccf0e4c333845e8a5b144c296842f21520e4c1ce8a9b08bd3d06178852c9e6b02c400485130a523fbc79a8da91c3a353c217914b0e3e3be4190839d0706199e24686669e6b14a47f7800907c614a47f780b1001236c42878d36863f10bc18f4f0d816a3c3432e4a79801229e2797c1dd037d3c3617682ef1a3d3c260f281a099bb12fc22f4cd780be018c264811c97b70ba47be850908ad2f5e01f8a850a1a0e8c1bf4b9383ce)) (q (ReplayFast.packedGroup 6 0x2cc40458ef30cde01340898b628dcf030c3738793168522d65318a19017a299a3cfc199174d1e4e0618fc11746128c5d4827705da12345b1869d9e661a7477946e78dce030c374d0cd17411b9e0a7814b1f9504fe17082db0946484a061c13f01863f040598149029a037c1118bc90f0e2e2a361c04122d91ade10586b68b170b8416d921283f70bb43c9413f818602cc0a4814d01be088c09f81fa883f0c241fd41fb83ee07ec13581150946107c105827516ed107e17282e105ce0b6c13a86e6843701d47b0815e8307100458841619ee21b0a09fcf410dc1030e85781f10a12141406182ef0306086c00690cd0d8627b40b085330846114c3578335083a2ee409f8165083e2b045db441f8dd2162a09fc533000a14240a7850b05ce05340198b9d0b0e04fa0b0c9ed0186086c0c181f105ca052416d814d0476039486682ef02c2109c0f8800d000a107c45a832706260ffc3cf441fa19a2ef47928b9682c307c417282db0476142417085050a5610745de8b67172e085c20f822d02c127b60f8821b01864334006800903060b940a482db029a2dac5d688b51436039411d82ef13d9286e177850909fe11544f6c52f178e053c0a4814b1f962d1c089857f22d602041ce81ab22de2f222bfcb9909fe053c0a5850b05ce0b6c5ab83b1038206dc2bf89ed00de29c2508c42701c1086e0618149029a0384213821b1435107e5b3820b1711086e0f882e105b609e20c1c0c30a12141420f818316d62dcc0f882e105ca086c0a7814d16ba0834508840116ce3edc5948a3d000a29cc5b7817302b229d62e586b894e70d2c7b94a3d83e2429250dc11513df123432c41838186060c107820b1721060e0f882e105ca086c2828509083e053c0a582e7029a2844201840517762f2c7db8b39147a286c4f78019003629740c18a74947b053c0a581131f962d2a508c149029629dc5558107020a3cb2061c0c3178522d636186af8abe1aba361c4ff150505860a5814d02c1030e0f8850905ca052c170850505b605348528b9b000a43345b68bb3161e2f5411d822d116a030c5e9841f0436083c0b0cb01147a02ec53940c3973608b40a6814f1f6e2cd4295831307fe030c0b281610d863c3c79040c394222aec0fb86db0dc23b9c3448161003e030a45acb9b029a053c7db8b3505ca0b9c1a59211179e05bc82588b51df92c3e0a6814f219a2ecc7db8b3516da2e6c0a4842308a60d2c0728bcf0446412c3618f0f03ee2aee1058b8c949b053c0a68033006a059419a86c6940f05240a6921693e7053c0a489f3140e293402589f900e62812526c14f0292052c4f6807313d5281e0a4814b009201bc0238a4293e727cc0238a4c93e7053c0a58a07009627ca557cabb161e032c5574abb819a032455d5217846e037a774cee91e552b4600f801d13cd29360a4814b14e201b45264ab185c20b9c0d24a3b96a22d4c7758b4e941f053c0a68a3b141e00645684a25824605245128ab0a42b05ec2ab469f96862cfc138869e9de33bc45cd521384f20452908c34d03070d2c0c14fcd84c63f328fec59d016a0b0c8fe520f89060392318c6310c6e12642619202a41b180c87c848107f1482e318913f160a18d2904c47d09060fe2903c1e9015d164616382c105ae0b5411082170b220812902c2c901c604da8f8c0e302711a0e238801d0a7a1a0c049434586320d12365d06323e2003a0bbc1770d961e3a8f9c151047147c640681871021418e40d800e9107220c0074f939f2617a27a3c3dd23e53be61528216960b104c8f8470982da0cdc18e87091e8e42623bdc2551609172e177865a8ad31dec7738ef9085a08b42e59062831315a40c451a1a3420ec2901c59d016a0fea8f5caa123d541ae1e7908c9cc31d9c2ba4d639ac6391c72684051abd358e730906b1ac5398620384031cc148067bd84a4a3ff02c409c51fd85920812559c59d156547ee1ee8588a3f3165c10251f78b8e36ca8fac2df023947ce0f680aaa3e3163c1fd51ef8b1e10541fc51ed8a3614641c083fb07fa13048f5c47715b947a625c847709ba14328edd1db0625479e2b189aaa3cb100c47651e38aa607ac0bd51e1a31629ac1c14f5d8b7e177c1528f5ca3bf0a6c10b51dda23e0e447ec8382a3b70c5488f83faa3b3087449951d78a2e147412e82610ab1475649c893f063225128e9c151043944a615382189f230c4c188847722510bde7c882f6a3a30e4c18851cf924e234c2b1892e89270bbc24946ad85761ab28bdc3cd22f5444688886c8a1ff00fc87f440b8962102a2a2c64b0a892a060208a80a33b14c48ce4a978abe2a5a2c5c5270b153ede0098fb69493163c5244a8f8a622a3a211c5330845401e00890069df7010477d51cd86a63f9a77dcefb1f3d472e1ec90669e073bd47814f9f80823e7a8e4c0b11b49421e77c8ee7063a421c0af51c788ee177a8e2c4e71571470e2ac85eb83d6161a2c5c58b0bd616f28e0c1e901594346273863e8dc743446ba460b8dc6182a843c165210d46fe10b82610b7946f61688644a357170c2df8aa1235546ee01c803503d205f2329c2710ca546e68848137236f0ea41994653845a194a8dac0eb01a146ce091810ea363098c08050f5845609cc87a51af8e5e10da541c2db0a0a0b8413e8a82a357120420e51a9832e3bb28d3c1e516e1295652a8156a34b) (ReplayFast.packedGroup 6 0x1152026c3f9009a476a4f9c04d1f2127be02691ea93db01348f049eb809a2b7244cc04d23d921ce02691e88ef701343bd4793809a4772373c04d23411a7e02691cc875f01341d7469d809a43a2330c04d17ad165e02691108b17013487f457f809a2a5a286c04d1509142e0268b808833013420c4509809a297a27fc04d1f55127e026911e87cf013452b4325809a127a18bc04d1fcd0ba60268fd885cf013453542e5809a1432170c04d05d10b6e02685110666137c8c883f915fa2a4a0fdc38d03f6000c1bf41fb868e0e3482f831083830134020832d23d20e0a0c2c23723f10586070814f84b2040a0a6c5311eb1052e2888325062105260098fa6827f157c36484a300120e0a08ac59907e9013602683e680bb14c4808404d809a46b408a80b509fe142c251855f0d92480c224805d06f643ec1d8405d82a2017418385d91ec904563b891ad009a165c0a8805d03820b940a7814905ce05342af811522e22f3c09f8fb7142e2cd45ac812301162e340c2817313ed04fe3b88bc305da2e345e891a91735045602e82e5029e052c17082e705b63f2c837404d85ce0b6c1708279022a06ec246805d02c2068428885290a120b9429586050a2a013411c85df084e07040a7814b029a04fc5ed8fcb1f6e285c34e81fb0dce162c32c82711de105860b0813f89fe0b6c09f864282c3013417282db0472070428484ff0a160b9c0dd8161062e115c2bf81fb07620e7c512457f829e0524020808082c307040b08a1717463bac5cc416185ce0b840e0805d0296053c7e5869d03f605840cf812310e507ee0268a3a82c30b8402e814b029e3f2c17381a505b609e408a836f0d3a06ec172814d0afe3edc299816102f640840fd86608d3b0b8416d8279022a123417282e70d3e0bbc83741fb85ce0b6c0dd811316be2d340fd8b288cc3052c426883d030e21022bfc7930afe044c5b5441f800a107a282c00507de0c5202ed0cd00b9030e0d78f8a80bb141428580c30736197401f81c10cc20174591801116ce03ac599405d8186017456140c38382030c866855f0d3a2d5444c8b45007e288c1bf8bb3073a0bbc33a81af172d22664f582e105ce226234ed0cd01861a740e049eba19a030c0e089eb02462d5434ec041142e1a7487d8a23175a0e742469115176527ae866814f029601945a2887393da053c0a4814b10e6292c02289fc90e7053c0a4814b009601244f5469d808245aa330c1c10292053434e8809142e048c5aa40c390e607040a7814b05c20b6c0a690cd01862d14032803f031e19840c58b330daa2d9c075865b04fe20724f6c14f0292052c5538a43008e27e2061d0cd10e607040a482e105b6030c5aa89ed04fe048c44249eda19a21cc7798ef5031606645dc4657832a195c8cc4873a19a09dc5df469f809a1a7c59d479383822d0c59d8b4704e23e520e0c04d0f262d3c0da804d10e62cfc5bf81c10daa287a0e0c04d0f2621cc59f8f4116f6196c0268b4f029e0b9c16d814d05d62de47db8b2d03821e7e04587d28f2701340a78149008202040d5879310e61e7c59f4873809a053c0a590cd1f962de23cfc65b0daa287c5bf4793809a0bb450b8b7a8f133f7c0ca86568dd3164c2ef46e788920b940a482e705de2cd45e78123030a2e340b988728d87083455e469d829e052c17682eb1f962eb2337c2ed1ea919860a7814b002201822c5c14f170e2cc45ca81af0dd113565678a01003628aa0fdc14f029207ec26a81af140201bc54e44d5829e05245078a0300da2a7a026c04d0162281c1f3c4ff05b619120fdc16b02de2e3a026c04d0b15030e0a7814905ce0b6c361404d829e052417382db0d8601340618fc1094602c42ce82db05c209fc102822307ce198426a82ed091a19bc5ad827703f62c9c5268011169a1a7459d41fb85da053c0a58b4d0d3a07ec59d83391f962d52337c0c3009a02c43308fc10946167416d82e104fe081411183e705da42c2330c4d5009a030c7e084a30162167416d82e104fe081411183e716a22e7c13b82ed163a053c0a4866113f601cc777466180e23bba26ac04d029202c40a68a1087cf2d5c5e682770cdd030e02680b10292053450882e705b601340dc80b10a1213fc172814f02960b84282814d01861354503845507ce3edc008841d033e19844f78b5920de2db45c681af032a2b8c51880bb14c1198617382e1033e1414284841d05ca053c0a582db17362d045cb8f6b1706100c0ca878914ce011c50443e78a1212340a7814b0a0a19847e5841d07ce0b9c172817b05b606e43c989ef16da2e340b586e7035e2d62373c14b029a2b4c51580bb14b5198633086e70f2727bc59a46e7809a0b9c16d81b90dcd1ba6045819514091b9e0a4814d0162037c11182e5029e0b8417382db13de2d6483781af0116058c3e98efc8cc312341f3c6591735030e02680b102920534061804d016205447ce8ab1009a02c417382db037205441f38b51168219841bc800e8cc302c40a886e706ea003a1f3c04d01620b9c16d81b902a21234007837506f219845ac83e7212a1c7a330c6e70cc22d22373c14f0292052c4f98a0d0dce2b840228a6e8dcf01b40388abe8cc31984795466f97323ba47a740c38446037a026c0c3029e052c0268fcb0dd1013606186e901862d0c3738ba505de053c0a6879f215e2e8c50b8fb716a6)))) (q (q (q (ReplayFast.packedGroup 6 0x10047454a9384e6235c0d187b10a02054405d88150206025c016893905e638f417a8d0693eb24d44228109128d104e003800b0996019c03082ab1e110be647680bf107909b617c821102ce09cc28084f90a46003428b815104da130486e85c31d12065c1c8850d1cee068c8f2426d85f209cc28184f90a46001c28b800b0a4227d4549806100ce07940d0829d0826084428b800b0a4205445508f3b14d60e0473b8e99092e3a24201826c9527148466e49f585f20844139850309f2148c28b800b0a4227d4209c5c30832104c8d549f582ce001c28b800b0a4205446518197154245f418a83871ced0be613985230a2e28f42e1816702a235dc0cb82f90c36169c4fa88ed034629ae28084f90016148428689ff89360e0217cc2730a46145c2e181511aee00344e588ff03463fdc6b68401158e35c2086c6d50d4204320b3c1670a46131428b82730996170c0a88a6102ce132425f8523098a00341fd8517000e0c5413984cb0b86250c4ff8a6b1fae0be24ffcea91d6610146c1416784e6001c28b800b02ce2a4c54e8a3d128627fc0f181a303423fdc16e829d02f62aac25d893b00c22a9c0178815127202ec1798d8293ff09cc54e8a3d12860034291851714b6170c4a8816711ae065455890dd13fe3b5c6608d9f08063fdc75949ff9286001c28b85a1129a27fc1898a6b080e10147544ab1800e145c005831500ce32ac660840719012aae4a3810912692a9e13180070016019c03081e3153f00ac0bd4a9d82a2298452d82730a46145c00585211542170a54bca97041608447474a979b3a08346b946eb88e2093437585a31f252a4e139884514b6002c2908aa10a46145c0a885c314c1059e005852102ce2a1625e84c707012a0e1558a7183ce0682535cd831fae365a530ca6104163f82530cd75041a367a4facd7b041a368a136c27712f107d6290800b097a0e020b3c00b0a422a840b341ad800e002c14e81a31e1201820b3c1ad02a235d40b38273041a1ec454441ad82ce09cc29185170b8614041088951108a250c2d080bb080a101c4a6881521d627d43d1826700d2180487b8ea882cf29841398a6b02ce22c441d80bf1185059e139816702d229c40d68951017e272a0d6c14304e6129c32382990c521e9437c81ad1506082c114826d03e92a0e29185170b8605447494a7383b606ea538c2730a46145c2e18151108a082c7494a6b84e6148c28b85c31b3d29861398d6714c208444a8884514e20ffc25c894722ee0424535893494e3167c13985011286168405d894d102a1e8c875826713ea180403490f71ac529866b382730a46145c530820b04e2211449a811314d6170c7364a6b82a2001c00584c1058a09e414e8067193d29860a88e408c17148c28b85c31ad109ce29185170a42054451e8a5b23a616f413082730c1605442918a5b147a145c8e985bd04c2085c16a8a609497054410f460ba3be3eea139ca7114b6292c51e8503099a29cc13988e511fe20f446e860b008e1f34535856111ee29de0f6858694d7126c0a8827104ee3a52305ca4b14b609cc47f8a7114e6237447280070016019c2818a670ac228ec2c388f684e729cc5258a5b000e002c5388067147a1334305886d1362262c0258a67093605441398a6a8c1729cc305897114e22154003800b1496019c2818a770ac626ac51d858694ef0414445914114ce29343f18079030e244a533c15104e23282305ca5b14e228f4266849b0ace081c51e8a5b14e2001c0058a4b00ce13342468a7302a2299c13b884d0096328430581f894cf299c662804b1099299e53381951c7129ce0a8829b14b628f42918517237e474a538c52314b628f428b91d30b7a0984537c1511df109ce0cb8273191929ae0cb8c9a94cf054466282731941298627c864294b712f42638a5a94bf216c179885494b7002c290838094af23b402589a4949b011402388e49497474c52684c70996292a526c2a3147a148c28b8151237d292e0d18a43800e002c03091a700cd28f6290800b154128ee0a882df05c6085a515c86d0ace2152512c2c320ed287e0a88d471ad208ac6bb4a1b8a46001c28b81510a3a140427d915711da289423d847908fa110421f88fb11c2203411e8a1f11b6286c27f803503d205f416b825d027a235c2e088750b4a02f40648d46944b145c003851d22ae45e4291800d11e20cc42428355090e23ec0bf880d115228ac51d90e70bbe236c51285c7019a14e46ed8c21230e36ca51dc51d0662121c406848511f6094c1aa833322ae23b42308507001a054412a8a3b018e0384164823b0b8a28f43e6801901e61a643c69195148e23fc2cf9128947b054403d80ad05be085a51dc151059608e2518c1ed0b1128ae0bf88a9101a23ec47685230a2e054446b85c10b4a02f44fe8d5902e63672512c487101a121447d88f10a46003428e90e70bbe236c2e380cd1be5287e28e85211f3d286e0a8817f115214f400f8a19987631bc1168c48942f094429c85e6942307640494a0f89be0b92506d0171413048c7b14a0780120ccc28d83f8829f120c0a74a0589c613a40c0416382c63d44069471f8db61c7c8004a0384ee06c436b4a0189960ab408e49fd93fa3094617820f17f927f64fe8c4b042230024fec20d0416302a4fdcc6d185a083462449f987960d64188404d8b1e105402649f788ee) (ReplayFast.packedGroup 6 0x25220bacdb91b8210b46dd4119805a0b941b1867b083903d62fd802d04ce001c132803900660f6c17285ef0bf2167c28b815104c2096c12082dd05c626fc13683150d4a025c7c38119042a03d40ba893312061ec4458884502ba015471e88d7030e3c4a0bac0070066005c169881902ea22ca169c2d302a21b9405e8d87045a35b2372c80b02ba2042169c1511bf6357c1058e3c842b001c00581111e7103d62cf802d01ea084e08e884481eb001c0198017042a22cc40588ad1076051423780bd0572015407a88a90d261a6414781c70dca0b4c1098b61045a2dd210ac1751032200c408815d00aa20340a98d4b080637fa0bac151028a11bc05e80f50d261a643728175051e16ec424815d1aba08246a54175842a054c2dd81c902ea212646d8055109116ee4698055108105d60ae82b92235046602180070066005c4ae89431186209c4d2891b028a07240ae82b90232216c02a88ed02a60a3c5c2817482330a4405c84b502322d847ad85ba8d4b17e4133800704ca00e401983db0bf6145c12d82610bde09b418a83630a420b8c8a98fe484db0034003802d007200cc1ed82e5137e005c2cf824105ba0b8c1368fe5033e44c435282f1069a29ac52d80e3150a27144ae894311da209c42d80cd0172054c69b4a85801a038c542840b109220f4422885f02a6182c0668d36950b205440688290c16054c6ad8ff31aa51a96290851d1f3e0d8a136c02d000e00e401983db05ca167c120804300b2015c04b8f8704da003400389bf0072005c178834d14d6296c07186a5123625744a18827138a216c0ae80b915091a9600680e30d4a2104424884510be200c0ae860b150b033469c46a58962102c40a880d0c16054c3524a6b9186202c205883a94b713a406f845a9497169412685e493eb148c00689f4947b0d3c17243af805a14741988441075d164651d800d0b2206ea515c259059608ea21ec43d027127d623f847907f126fe291800d109b0fe426e83fa8f7336cc003800b031e06540318c8a8cf7148c006851d08860ccc26f83fc8cdf05ac3374551802e006c00c8939116215440bf43c1878212cc04886270f3a19ea382c17f1161182e05f80bd1005162e003800b0a420e3c1bf83d100c11336291851702a2087412f9184893314741d4832e84db0f4c13683628827145c28e83d307aa154a1ccc17f0a2e1474243826323c50e566a58d4f17fa355419e816f11750bee00680e313922714413895d019a47da17cc8c9119a14dc45d429d800e00d4418881f101614f4616801d0f7909ce0f1817a84db00b41e982e50a4214741d4858b093e0cca0fac9bf063226720d6d205027500b60058521154200b20b3ce0f1c6e083c6ab402d94b600b40b382730a46145c2e181f5035a356413682fb05f20a741c38ff703450a760168273001a07d429185170b86059c0d68d5904da02fc0a883fb0932087c14e884c85f706b413985230a2e170c0b38e37005a09cc00681f50a46145c2e18167035a356413680bf033228ac64c90dd1fee0e1a136c1670a4609cc28b85c3035a272c1368e370332159c1ca8c9884db09cc29185170b86059c0d68e3711da09b42bb802d04e6001c0fa85230a2e170c0b381ad1ab2216c05c88270f72380c280800b034629c417a8ff705ba33d470e810305f6025c889426d84e6148c28b85c302ce06b44e589c704da23b41cc856103460e561ca89a48733059c29182730a2e170c0d68e3684db158c71b41ad83ea09b40d68395099906b613981670732148c28b85c304da3fdc1c381ad12f2126c14e41ad800e002c13681f5097606b40334399805a059c291800d02a20fec24c821f053a262c2d3897884db07d41cc826d005a059c0a881a311da03fc0cc820f1c1d0e6601681670b4e21b405f81a301fe23fa136c02d02ce054463c820f191907d6290800b097e13241c0402d94b6059c1398523001a001c28b81f50b86250c01684c9097e0c541fd8386805b09cc0fa89430a46145c2e18167000e09b4525802d1ef612641c3402d83ea09b4525860704e6001c00688451286148c28b85c312a2059c4a383fb099a0e1c1cc83130346235c07f80bb102a00b4083887c805b059c139850102a2289c01689330482099c4a685a108da1d8c701822d1c2103fe6ab819918f100b60b382730a0203fc08180d7005a25143ea83e1008a324a136c273000e07d44a185230a2e170c0b3893504da3dec1c38499053b09dc14e43879fde385c71784071aa50a760a882711c2509b613989f483eb09cc25c84c513ea09cc4a88273098a2114260893b02ce001c00581ad11ae019c2b3804b192d059e0b381f504e6065c46b81a304da0e5449d426d82ce07d41398a5b032e235c4a8826d0ac225240f381a1053a09c449a41f584da082c106816704e6148c0068517032e07d486e84c70982182c2e18d9905de3bb20fac00b0a422a840b381f5082609b4105820d04e6148c0038517062a170c3828d8483eb059c0cb826d041608341398523000e145c8be81f5147a0c542e18c83070e3612136c00b0a4229ac542826c94d7059c1398a6b032e235c1ca81a294d7059c1398a6b0826068c0cb88d694d709cc49d81670a46001c28b800b02a225442b085671292235c0f381a303420b74154829d108a01844fa84b91ef6170c4a18a931ada35dc53584970c36)) (q (ReplayFast.packedGroup 6 0x96c13082650b3e17e42f780f503a605c42fd802d099e0b9435681190d46256a08cc5f901ea096c13285ef03a617ec01684cf05ca0b5c120826704c2167c0b886ad0fe60f6c08c47f383a6134c26b825b04ca17e42f785fb005a133c17282d70482099c130859f01ea05c4356851d065e1a8c291851712c2257c32084550c1e0fa42e146ad82a2007c00c82f10b62134c35683db1346265c0f9875712d91ab63ec87f303e61d5c3ed45b1931e0f6c3f3446f82de08b471a42f194f205ac0b98e3e82e313d427984f1099e0034003800b02a2206440a880b1046134c41586410eae183c3039063106a07cc15982870e3e189453c87a502e21be20e9c26705ba0b8c0e982f108dd15a600e881e85e3099c0e988590f7a0bc441082651016098440a825b103203d42f785f90bf6148c28b851d02a615a42e18f6d065e207c00e8a5b14d515a6132826703a6202c130881502a6063c42c87bd000e002c16e85b1104e335c2b446a3946e1c7a34acd4b02de35522b4c02d023e200c305804518f10bc613382651016098440a802d000e002c16e82e3070a0bc42d888270d2a0684406806302a6047c3058c7885e31ef416e82e3106a0bc4237c1a110190bc61c280070016063c0a980490ace018c64b41d390b203d42f785f90bf60544132826104b60b741718569137e22cc45888c10f920eec0e9819f11520a3c17888bf009211bc2d888d10ace327c650822d198511be458802d1186047c23780bd095a20ec59e86a285e300b428e83d305ca0dac273833283a709944df88c110b20984458825b116615a407a85f90bf600b428e82dd05c60b5c54988bf07a60b941b583331efe068417884e9119222a47c388710c96074c14786ad11592a4e003800b05ba0b8c1c28abe937f26fc2b4885901ea17e42fd80070016098412d82dd05c60b5c00c87d90faa2a4c5588abf8342018a558c7e70fb200b428e82dd05c60b5c1e982e506d60ccc7bf81a105e213a43fb87cd1f0e1f1432581d7051e1f44356c0730d592a4e3ea8151033e1f340a98a7903e609e43ed49bf8ad2216408cc0f50bde17e42fd815104ca098412d824105ba04642d889bf116622c44618a37017a30024dfc71f152628dc4df895d017a301c0b68bfc95271c7c01689330faa24fc5588943077607546208bff08de08bc05d80f3108a1a5c08f866517b104662918517001614842e18a93082a0464555c3d306fd2a4e016800b0a42436c20e4a37937e08b455f8c30937f308c1058bfe8e3f054451b456990b203d42f785f9000e145c0a8851d04ca098412d832f15260c4c4df83ff0e3e255c45d8aa7155628642b4816d18491c7e38f801f154b006c3e4471f8a3a0cbc0a88aab0ad231346228aa5188d15a65588569157e082c459816d180d15a65fe8c29186230b4615822d085a15a438f4ab1926622c450c822d02da30c2555c51d065e310461b8aa518712a4e28e832f10b203d42f785f902a20994130825b15562a4c55888b30f92006c53d8a191586082c55f8bfe9587310c19b8c44957f082c1168c0c9433054450c4a93926622c45538a9d14f62aec5498c3a957705b461a8337186d2ac65538a9d14f6082c6038aaf82da2ffa53dcc2914f6309a555c0f50bf20544132826104b6255c45d8939154e2aac4b681f3146f28dc6124aab82a20b7416b8278954f006400f87de953b05445358a85146d2a4e1168c6e946f054451b4a85a2560cec19e8e6e94d705446128e090676383252dcc31045a308a51bcc3302da31224dfc0070a2e41324d5c8ad02a6234a42cc5fb005a002c290836307ae0b9442c89a989c60e0a4d2c22b045a35224d1c8b3003e255a42cc0f506c60f5c16b82e3015a002c10a484989c227b2178c02d05ca002c17847b182a219ec314801f186e31146028c292012316a314c8b3019a23121cac957117626544c980cd02ea02f4255839488b7116c352867b0c511a96352895f01922252352c0cb019a220233dcdd11bc20cf460b462988b62abc45d899502ea36ac0b58c16895705ac5fd43bf90a2217c18c8858871702f405c885a86c71484005837e85e313a410ac1bb010d03d62f785f90bf6167c016800d000e0994130825b04ce090416e82e3002e00cc01c83db05ca133c07a85b1042a19ec1b182f105fa105452d80e30d4a1ec41c589d3106a2344066846902ea03cc0ae8691125e1aa47c3807900d6229415d812e8717001c01c803305ba0b8c14984ab077e208441184b3076a1a54424862907161c4c3d048498ac2159c7bf81a1146d1a560168043033e047c406804b100512ae01682dd05c626dc4d384b3076a12ac31487a10e260e2c021819f023e23c4025885e89570b7417185610ace3dfc0d08af8877f051400b824105ba0b8c066846902ea03cc34a83bf096612ac25b88bf135221540ae91651226025c7c343bf8c8e1c6c7bf83bf13460ee44d543bf876a0efc4dd47b1903225644b4895f12b6051425983b50c8e0a4c23486f50f3a18a42b085671efe068457746a5801614848b9467b805a001c01c803307b60b9433d874b083908560168007007200cc1ed82e50a3a09044588951042a0d8c27391b685a70b8c136c2d7037508563238815028a24cc2678017001a0bf41a684151276296c25980e3128a033423480f30d2a05d438d815d076a0efc481893f221e) (ReplayFast.packedGroup 6 0xb7c0df4a379f0a076c16a81be946b3efc1a6905e9467077c05549a588320b941c8830c86d726941b58d38943314ac2c790429423104450883152086000c28f838094231044289851521bd26fe187830d000a14541fd49a387ea0fdc28a9038932f0dec1be851300060c5239fc143096e425c39f454f83d6153a4a3c35b1ee5231e18c83a0855b251c16a8643055a0aac1538a6305422b9430788c68be317c41724947854e0aac1508ae5055a251a2a7c54f1efd251e531810502122a8c2718ae8918f042457440bf817e28cc05d8ae6817f02fc05c8a3490b301b40e580929043032412380f288db11b452547bb82820eec03784db1f491b2e1338489020104f6161813c81ab0354356c4ef02711a8e26083d305c918962e790128bfb0f1c50845fb8bea38940cc8c908beb065c0ca8cb28be73f6c2e64569817a15a22e6c0cb01e515a61e2824b214d152e1c2856705e60c3c65544458b2a11141fe42d3836a33fa132cf3b10e6290212dc17322423fd2119c3d1240d05c644c918b08960eac1d483f715421b9a08cc5cd20e903d60b884eb02e200b4132825b04ce046440c81d3134603d20e9c485079a0b9207ac26104b60464499826701ea001c0a88265046504660b8811901ea00b428b851d04ca098413381d305ca0f441e683cf0dca155c279862512920b4c29d893885a730ec169815d120513ce55385690f79074e08c80f50a460034003851702a2099412d82670bea11ec24284810bfa038c01c831307f2134c10a82f103a603ac1b5c22f1ad50856279871e82e30464016800d04b6099c2fd82150be61ab4351871f02e20b942fa847b09e6038c2784171842a17cc08c86a30e3e1ab42fd80f502a21474130825b04ce13ec2a5836b09e20cbc1158171186e20548ea80c909d221f2351c5fb005a001c13282670072121435146ad84b6256c2f985fb05c60b5c35682e30b110e560a88395208e30820ebc1d7039e23da356c9630ada06ec48345f38bf617f43564551801a001c00586ca8a97003406f84e901c50e560a884f30462313210ac5fb023203d4016851d04ce005c1ca82e5042a154441187bd003a207c1b5854b105a17cc00582e305ae18a60dd80848be73e1c2b688588aa317ec016839505ca085400b811901ea147412d8267154e0dac2f984e700321f64291800d0016147419980e30fde033427084ef07fa020c0ba8f8702ba21621b5c5ff06d6113c19943958aa2005c08c80f50a46003400385170a3a099412d82670bea11ec24284810bfa0ccc071831307f2074c00f839483a705441788819104e074c6b1421585c617ec00b80ad00160b5c10a800b0a4226a22a8c0170bf6046407a802d0a3a098413382e3102a154400f87d5127202b424282e50c521eec2a589488f7724fc17182d7037615b44814629890a17fc88b836a8bf7046413082670c5217ec40a8551003e1f541ed89388c53002c29086290f6f0f5c1bf462984ce098413286e50c52096c499811905c60b5c0dd87d5127e002c481808502ba01c45f746e5800e00cc1ed80388bf7099c12d826502321b9407a815105c60b5c0dd85fb10420bc40f987b70f76231c408881f0ada007441683dd0f79231e00f8aa7121e0f742b689988f77208c00f898e8f6f0544178800b07b60f640428859036a1eec6738d050f6e3c6242cc81100321f423ddc1b50ada339c68287bb1e312086132800b0a422aac28b800b0a4214742ab87a587aa0dfa372c819134600641ed87d88bf71b940ae801f0032243c1ed87d083b306c44834171986630fc1068c2282330b5c2fd811902e207643564233807227f20b8c1d90bf6099407a85170a3a1e940b841d983b2098413288b101ea001c12d826708f6121401c82328f4b141c1e683cf0aae17fa2fdc5f504ca00b4003815104ce0b7416b85fb0f4a00e41ed82e50c721384277827b118e21c408588b68f4b07641308265116218a607a862582a227f22fdc26503b2098445880f5000e0544133803313f90ace3e480070066230440588b3001a002c06f8871010603240378bea8467202c006815101c618a46078c13041a307a0ecc26504ce202c0a282611162096c459824105ba0b5c3d286250b8a17cc2fd83db07b21f2446481d90c96173c3148f3d116e07cc1598287046517ee40585fb1166001c28b81510a3a0cbc45d801b0f920f5c1888a8503e609e445b462584ca099c40587a50bf6189407a85170a3a17fc410855711760f7455248218016148455547f39b8a10b46e347b189ce0b923d2c6250eaf05c4356c02d0d470b94005852109c20e0a312c01704ca099c405800d000e145c28e825b08f6121424085fd01c618a445d833106261ec419c833b1ba917ee1e883cd0bf31f242f7c01b117513d61058c2c89e708bc1158c4089e313c460d44d389a62864278cc0f02da3042269c15105e2074c6d2846f82e636f20e9c16b08dd05c601682e681eb0b5c2f7912501e9046627e864481eb17bc2fd802d0a46145c28e826504c20b5c0e984cf05ca03d446084d709a6231446386410c1e170c1f484552046107207ac5fb005a074c26782e509ea13cc27885ef0b3e148c28b851d04c2096c12082d701ea24cc49f84d709a625144a386410eae183c30389350b862544159828d07d2189422a87a5065e1be41ed81d50fa903d616b824104ce))) (q (q (ReplayFast.packedGroup 6 0x47cc4af85df08ea0a1a145c09f010102960528007001606f40ee8b39006d0a1e0cf82270c7647cc4af8895174a25f415b8151050e369c6da81b1123e06ec53981dd03be078447888c50fde273c0cb8193048a05b42a24287844e067c31d91f312be2e941454227974a25f41388ba5050e27444e6860f0bc225f44e9828d0c8e283c0a8823d12be225415b81411b9e369c6da8dc5044e041442f8ba7128a1aa437681c5032241444784ba780d606bc48f82cf227206e40ef89b700de1fba4a2c151047a257c44a84db1ddd17860a8823d175111d60648ba6850f067c5d28475050e183c4e642878bc2054411e895f12fa148c28b89d3050e25142df81f30b462eb2143c895050e25f223ac19f174a25f444a89cd0c1e11d414389d30bc2148c28b8151176e251223ac151047a257c145c97d112a07cc4a2828794de041442f419f912a2e944be82b70282148c00385170a3a0b5c17182dd048203d44e88bb310520a1c4a2825504ba257c35285df118a2ee423a828b05120a3442f88f113a6067c02a8a83006615542694bb9839206ec48f447588ea19240a886f90aba1e3c00b84d30a6a08742cf85e8850f2ecc41480f513a2192417182d7112a2e944be82b702a20a1c5dc823d04ae171446281bb123e072409485350a7214f44e78f7f13292ee61038bb3105203d44e88ba512fa148c28b815112be1a940f989cd0c1e274c5dbc5bf22792ece07a89d1174a25f4291851702a2147412c825f12be177c4a281f3139a183c4e985bf0b4637345d6ce4304623a5a4e6c97d112a042c4e64ba98d4a2e9e3d18828974b2254162829f8c2a27340a8810704f20a7c42f4ba382a208f44ae893313ce206405e8a9496bf2d7c105820d1b212d7e84d8d50941f14741988485141d2716291800d000e145c0a880e10906121c07b8489099a27141898399128a17045af88c49743172c3704b9f841a17925cec33307520b92507c02d0a3a4644507833297370b945ccc3a503792e5e0d88d62972b225444788871723119418c83b7235e1bca5c7c5650ace27720b3c15114c2059a5c6c7d100de245a25ac4b3096a21b25c5c64b0c9227625c4cb59171205cc0b58e48971329ec6294b87801614848b983b094f72aec53d4b8589ce45a25c1c06f09b512ae69c84ab1a6d2e0600f853b219a314a5b5c14509ae032c7d24aaf82262f924f4c4f309e11a565578b6b0d29279e09084270d4a033c40c46f5828e119437a49e589761374172475b8eb627a44f2807313cd0bde6ef8dd305ee30625abc01f16ae314c0b68c3496ff137c24d83a305c916be2d784751f5203c25bdc53308920caa506c1b714191fd649287f507ae28ca2d9c1f10b66083c1068c7896f3001400483810a260c520e9c449075214cc0e9833096ef3d140da8e610d9d2dd62ca83fc821b3ee413b810c96e7434c7c64b6f84be41a2163c1dd058e06ea59ac34b16690f8e04183e30109013600480030a5601325b6c1b5203a40647944b6b82d605cc6b24a959a7e2a546a44b0b9616351c6ec84031bd52c2e5858d41080e374a5b3c173152d2d8e6d88da7041e34da585c405080234f214bc13b01c90a3e14b8af7051e2c2a14bc29705262b9a37ac3c50de92c8618c806f1a4919ee18c867a952b10b46a04a91894a0dea546ca95151a12bc2588a90951b2a5454684b716412a5625684b3096a2a525b0c20b042237325afcaf913f9086615382189093212417245f9817202ec4a142b381d217e41594b5d83d605f25adc87522c21f325accb5714f60cf419c8e2295bf073c0e48ade96af309c70c816f1bf52abe6038aaf17f92d565ef8be502da2f82517c46b08e628ba133c48904ce180a19bc33718292d4e7018c3f02e639a2309cd711aee10046b645b399323ec465142618c2644fa10cc2610b66086253bc3dd14ed2d461bf84a103a51dde24f84dd002a0e5c4f9431f842240140b6831f0eed1a2e79385ab0d161dda5a7c55f06f52d361c682e49587157c85491d11e760f345614b4b836e45ba0fdc3a303f52d26020857e968f110c5a2c41105c92d0e1c8838d07520f9c29990ed05c92d0601f800f167a148459fc3d106fd2cf6030919f00c507f60fe829a9677144428d85c096730f341ed8082966b14a4198832f13f214a456e441f8a5610542c7830d083e0c4a599cf3b072600fc598c51306fd2cb628e802d0662464487382e496333ddc58c4b298dba07e201ec03d2069058e1188162964f0ccc81182649647138c8454b1d8082433a588c00306260c3c2888373065d2c3e1058e89080639da57ccd6302d60e1a3bdcf071fd20ec421f8661807e198214dc29b0ef52bbe3798ae98e5e10d2572c4df07960b92571c63f09c2139c1fb4ae185de194256ec4e513e5069e2948013151e01a47df81a708ee130427289f905c92b4e01f857e959f12048e34ac788a20ea41964ac38abe106417e84a107011b660fb86d922912afe2ca83fb07f2125c21d82e49563003c28e851722ae0c4a053c1e9014d08d607a82350bbd013e045804e954f06742b542f7867205ac17b4aa59c42083475f42db8896145416d83fc95470ccc8c882e69527128c1fd4a79830227bc90146ad85a21ab2535c1eb04ae0b82531c29b057e3ed24ffc55f13fd296e1e2885882ef14e40bb8a169497098c0bd44db8576136c09741bf85aa) (ReplayFast.packedGroup 6 0xbdc6d642bb9bda08b46e341d98c7a076415bc00b056d0a7e07b815f02d2067c104800d01ce00b40058521053e212215bc1bb037a077c041429f8a46003400381510a3a121424089470bee0cc41fc8a95043a2c2c4a18b6116c505a601685230a3a18e42f885de82bf067c07b8209001a039c0168523000e145c28e815f01ea05a431c82e50bda2b3c24283f906260894585817f0366230a0b4c0f5041200340738523000e145c0a8851d1eea48343018331090205d4189822502fe06cc0b488bb150a304a112c007237505a60bf81b31166202c45d8395045a116c19c8dda82bf067c07b8209001a039c29181510a3a177c0b4815f02fe22cc43888cd10160aec23385c7049230846e78dc11b6607b4348878301e21794105859f043a22c20f6c4d90d521cbc0978437035e19ba0afc51d0a4603dc2ef819f04120034073815f053e0cc40dcc6c902e9057e00b81690a3a148c07b85df033e082400680e7000e054415b831f1b9e07b401c803503d205f416b824104ba06e423480f30d321e34112815f12ce2e7c499422591422e7c43e41b982a2373c40a820b1a91057e26c822908d2173434886a9025e01ac0d7815f037224aa0f6c51d0a4603dc2ef800d01ce067c104831f1be605446e78169056e005c19e84031bda3794214842b03da22cc43888cd101608940af85cc83db10ac2148335002e054401781ed044a0c74450880701e61a643c685e50b3e0834216887c863b0894215842908de150441887fb0eba17343838691063a1aa45c1446f844a08a40a8815f0b9a1ef420386ab0cc617942cf820d102a10b612e907902f9101e097916100de204489c882282bf089411486910d321aa43c6812f0bca06bc138820d02be3c8c0fc41ed910220644b381ed04a617ca18fc01702d2147429180f70bbe067c104800d01ce054418f833d08061fcc11688811032259c45984d908d2094c2e6802f1fb607b2201c02d0a3a0d54551433d801a40dc4fa8324863f03dc0b482b7033e082400680e70a46001c28b81510a3a0cc401c803503d205f412e833d1b8a37242168dc7206e0fe430783ff0b7e373418f8d3a867b08b440c896712ae24cc105820d0e9a14dc8fd8962856f005c28e85230bbe067c104800d01ce145c0a88db31b4e36bc11688811032259c45984d908d2094c2e685e30d2236c435481ed03d200bc0be833104ba3fcc2df8dad0c1e40da0f6c88100161f648b08907059e44e40ee8083037105a628e852301ee177c0cf8209001a039c003815102ca06cc0198039053e05a46d98da71b5e08b44b3853912c607b48a84169801a039c10481b3002e147429185df02a205b40b48df31b9208b4440881912ce11a42e686990f1a17a42cf820d23b10a7e00680f701ce067c016851d053e2a8c172817509c240da14fc35513ea05d20d9c4f103660ada104c9e70d4a201a07bc19f005a0034003851702a2147416580f705c6090407a825704aa0964070823d0b8a18e417281bb08c208244fa80390ab21624094829e8413148c28b81510a3a0824528855908fe0d842e0833d1616250c4618b6316c212aa104c4610a46001c28b8589053e04a401c835d08fe1704104833d87322e5c44880cb104d082628b85230b82054458589431392271c5b18539152d04a619e812909e206ce0b5846e82532cbc5c58151073207240d881b30806032c450887d113a14e471f82090251100e5c58151102a20c44168539142e38fc3c782090df10e6643c80cb10210cf615b83990196228443c833d11390e66418882d10220cf629c81b11c010ade2788da502de36ba14fc871101622b4065829f0362369214fc80b11622334291851702a20a7c17c847f0b82230c5b085a51a8d0a7e6e4820b0b5d03de165802d0a460034003851702a2147411c823b01c218e42e882e5090e482424180f70662133418983990b82156411388cd1162230c45d89fd070e169454b8b0f067a3612113c5170a4617040038313044e0e1c5ac8992844f1a5428b85230b82001c1898151044e24e45b389fc844f145c29185c1153a2e241058943129a101c201853d1da1067e0168523001a05440cf80e701c20b2c12c823b0c72089c17292091389089e006819f01ce038412c8227112a0b2c0a8823b0b8a17444e8829f123e0af41d986490282002c23a82e102f60a1446282511772197c37c86650f1e15142f089cf056e176c3418b39132917868fd8f7f0fde265400e88588a8b145c28e855907b2438a23ac91f08ea151446285e10d0616048714683836a15562aa816f02e6339a2f0c00b014202022aaccf102d634022a2c2df123e2254003800b14d607a40f1817f139e1fbc04088f1082601b44d380630aca012463b447585be247c28e91910446225428b800b08ea059453581e902fe1fbc040855300da0cd45f786c717e511d648f851d2322225400385170016231415b858122160f3c1ea8995136e021c1888a7b00e62fd215bc8c513a2145c28e89cf0aaa14e40d88c3a853f0ecc111800b035606f416381bb03be07840358b39010623140e287ef139e26541ce82510d0611c400e879102ed0a2e0da81510515089e006819f01ce054416580a5123e089c14381b5051706c467c428780160a2a113c895001a067c07382cb04e20a7c4be40a5814a06ea0cfc8950a4614740cf82270c76)) (q (ReplayFast.packedGroup 6 0x1cc03787d0812705a408080f7033e14748c885d1006204a404987a30dc9024e00385170a3a1b2c04983db07ae0f442ab8311036622ec33d88c08127002c2908175000e145c28e855713d2202c3e488bb0126006c1e58c1b182e0c4419b412980161484052c3cf0f49024e159880a806304042e8863b01ea05a407b819f04121b2c00b80a5025200c401580930a9a2d72049c15310f21f1444e80930ada223a049c1cb07660034003800b0a42181c1e5888b2316183c30a88a5110612cc2b0828d0c4e1e8433281b50125054e1d9800b0a42050426c80cf120e258c4ab87d90c96119452d86650e8215b44ad83cb12b2462c259860f12d104a61438007053e04a40a980cf120e258c0ae803707a215b44ad415d801614840ba415380161484440887902ba054c0bac3cd1555054e44e85170a3a221c2ab853b036a3402094c00707ba0f6401b410182d204bc28e80f72322067c29181ed0462040431d85df037a47cc12b824104aa09642a283990dca054c065846910e204a41e783dd07b2223c27987c5110e0c640388bf282a71b942a280070a2e202c418846702520f3c1ea83dd07b2208c18884f3053a207c18c8abb18b5040611881ed02d204bc28e80f72322141c0cf8151047a08240a982630202005c018802b02ea033c4ab87d904920f3c590895a8493255c4b385170a3a154c4b1817d0a6e07747358d33035e241a0bac1750a2e054428e88811142221c124825f0aa6227429b82bb1cd5097e1d983cf16ba223c29a817786323d5a0a9c151047a151414f8153002e097c44088a10492119c0de887902ba07240bb8e6b113a14f41ec8886857708ac748425f8a8a033c4b3846704be06f4483425f84a2005c27e80070392191416c915112c614e40bb81af1a65054e0a8823d053e1514283810105c60b7412f8f870576033c48389330342236c0a98e05035e33da15dc88110f208540ae8e0502e639aa118c16901ee13f4118429f9166033c43841ed82d203dc27e81ed046307d4167823083db06f40f68169025e054414f8dcf050209c4485429f83da05a407b85230a3a18ec2ef91f304ae09642a286e5036622dc456827105150a066e081af19c908ee1eb83108463148c0a8851d0c8a06ec33e85de83eb002c04083d1010d07b607b85210016076630a918a82d303dc0b485210016462a0dcc049030700745aa417588ce11944ce4169801a039c0a882cb01c2096411d85d1018e04bc07b83b3033e002c29086070c1e18540b481750372060c0ec811106fe2e642c583cf079a0f440d18b8b03da2294082898a83db0444546800703da1364448888b110e1f1443a80470a9507b60a184f70e7e19a48e78b5b0ace479a0c1c1b90a0e13f41d9831707960f541eb82b703062e2c0f681f511221f142578147172907d60a0828103ea271c11889ba8503264c487898f0fbe12bc15e87ba83eb05040fa891b122e08c62578b9083eb050415e856d136a1f9c257806d1f4907b64e189dd0ada24ba0ecc1b9001a039c07082590766076445289cb10da27844d8814109b212b453786490e362544331846c83b3148c28b85bd001614841bf83cf03b207b4016800d000e2d0408d41ed90aa2114432856102cd076600684cd01c106e623384631391060e26c84d7111d05d6283802d000e002c290841d0d020e341bf4169801a1b22097c00d02a2171409780e714560382097c00d0d9204ba0afc06d159504be2e28151047a147407b9191033e05a40ba40f7833e148c00681510a3a03dc073812f02be0cc43ab84892412177c0ba818302d305a43d9865c8307147429184890bbe0cc4003851709060c4c85790cd1d4505d60ba81831cb610bc7314183886210cc7294169845a08c43f9415f825e00b40058521090e2122097c02d0a3a057c097833106a62a8a097c29f01ee057c0b48535033e082400680e70a2e14740c185590aa607ac0ec81b908ce04ba0dcc1d9053e057c0c180f702d2067c104800d01ce07d40f681b883eb057c07b8169033e082400680e702a2373c36487f283db08b46f281f5227206c4495412f82ca05442e382491b9e37046d98de50bce08a43c186a903da201c40f84d9063204bc20381af043507b62f3878d0d321e0c2d780f30416005c0f6817b04ba21f20ecc29f02be14d40cf80f704120034073852302a220644b381d9206e0fe4307832512d2103c10e893316c6168c5b0874c83b303dc40c829f12ce094c0cf8469110213640c1895702be145c28e85590aa607ac0b281690a6a082400680e702ea076427d828112b644e4483864507620af416b806b02f604bc00b85ad0d550a060a883191b8a36ac36186b70e99076601682e505ce07620c1c29f01ee057c0b48535033e082400680e7005a001c303833d05ee183c30a84e105ca118423f894706c2060c40c896712ba25a44aa8253051a12bc2d081268307148c28b85bd02ea054415d8395063a0a044e482fb1396171c0b585a31bca060c6ed428185760a04200822d1bb50c766e6822d1bed0bde0cf80f70412057c0b4800d01ce0cf40ba829f0a6a00b4003800b0a4205444f68383070211fc4a3836122720e1417b82bb072a0c7c1f0882b13ae248c12385c702ba373c18e8db2863f05444e482fb104e171c124816b1b9e0c762d787251bb50bde0ba888112c225745d183e1040e) (ReplayFast.packedGroup 6 0xcee2c3855284270d144a141cd80620b4428e852301f208c401e802d05ca09248de800d05ee177c06a85c5018e0ffc1a2894d091620540e682c71206084c0be82df03c607b446b81871269084e016853506c2060c0bd85f905be084a0e6c0f9001a00c4118803d005a0b948de82f7068a0b4428e85230bbe035440a848b0a2e170445883670676294487181cd05190d9e003835d006606e4146433b805a001c28b83670d2a0c542fc88450726046a17bc2d1091217448f842e182fe054410e80070a2e0c4c4fe82e116be0cec4c982f711850cee0a8838715f22a5c19d88ba868b148c28b8151043a085c31685bc867b200c40680450f790ce62d28a1e866f1cec3984147828e05143de4325807a0c7e51d8588863b098c2fc8814862f0c4421042318062002c29084ed135103e611882d7007a00c401684ef05ca03e409c42e785ce0bee27987c90bde202a17bc151003e2d645b3881485cf145c28e855902a227f4458893504e21c7a170c151150a0bc445d42bb9ac625e4476818712350ace41388c300321faa14fcd63053a06c4456429d9ac60e1c0a88af902da27f41b08a96851b11fc4818b9712850a1e28b851d0ab2001c01c8151101622c445d82f90f92006c4fd425f805a0472120c82d101a158c41a42318062090427682d7027208c4322424184be095407a85230a2e002c29082410b7e0a063078382848300c416e81ed04be00b429185210c6e1ab4118905c824f03d4120885b1396272425b85a3024d098e305838b104d097e01884ef05ae00c400691f084931ab40184235879e0dfa0aec2d51fb90406080815d11c907b60a8907c83af01fc0de41b9859a409a0cfc19f13b214ec4ce419f8a7214f44cc418384a616ba0afc8c9115a04a62b688c0807b067c01e85d10252147428b800b0a42057c20985b90aa5057e0af838d000e145c18883cd06c505d641e88d7017220320afc00b0a4205d40af415d8202057441e415f801a1b240af819f007a1744018851d2322141c01681510306106c10e800702a2289c01a817f044e1f2445d88b11016006c4fe4183833e00f42e885070a46145c315819f007a1744283815104aa085c01685230a2e18b477b415f8a42002c1eb8b3e825f065c6494101820201140c141018f82012442a40ff81fe06540cb8c80807b1484005810100620b4401e9141025e00b40af809b0235057e01680070016057c031811a82bf00b400583cb010a47d40dd412f805a43f2081cec5067231aa01ec51d0a46067c2ef80f5025200c400680070016181c01e812f02be068c081806082bf181c018819f0252147429185df007a04bc0b280070a2e002c03381d7079a0f442ab81b902be29340c1c15d0fc5057e0b28007006e147428b855703b2057c57981830fc5057e5c7815e83b3327c64b816b17cd06e60b28007006e002c03387c1107a21540dc885083af181c018819f0252147429185df007a04bc1b1415d949a012c3e6410385a2141c27e914123e2027c081412f82ca03d428e91910a0e0ecc003851700160f2c1e983d70aae00dc302859f03b2075c02f815d046a04bc32384b7147e1e843ce866503da011404a810309e507b6478824911d10766168800b14e6097a01ec5210016076401e412f834604bc4e1403d8a3a148c0cf85df005a002c2908617007a0f4c5a8403d825200c4003800b0c0e00f41e583d100c24504035807f03da25c4489818722f907b6003800b00c2068c0f68281107a2994436804904c50a060d18a4d050223fc4c58b8f14cd0a060d18a4d0532098c47b88dd0ac2299a131c1d1171e0f020f6c1a30fa21f6c0c387cc81431f3400d880c807b1474291819f0bbe03d409485c500620b4427e803d07ae02845098297018e07b446488c5117e230445d883b0c96135c25a8143172107b60f48a9e814314748c880a1013e026c0bd81a303d900f628e919100620b4401e800b04bf02148a0424991c2135c37a4235907a0efc2fd403d800e06ec0de8a7303ba00f40f6412f93a623fc09789a08463148c28e82348413065c63541ed918a22a4460812f117507360f081ba833f00c427e91bc82d3001c131803502fd057e47b856111fd05763f787cd0fce1f7c097c3190bf50406307918a81ef14f473540938452435a018c1510a3a067c07b8507232204bc0b4810101ea00c411e860301261e8c10440939bca024c0fa8ce5050221e40ae83cf07ba2e320aecdc11b66145c28e815d073a0f2c1e683d1210e1ee42ab86b31fd505761cf8916812713f416786448063040407a81690a3a03dc8c8819f0c7617440188129012605740af81dd0375057e1e883cd07960ecc0068007001614840a8860703ea462c307861502be227444588a5110615841388dca82bf07b40af81cd0462242a0e6c4d902820544565806d121e244c4978465051a07320afc151130a057c49341ed89b205043f187df0ffe1f6c232828d0fee0736259864b0ac2425c313415d856e07d40ae888f122e26ec32581cd03da1f9c118c06d0362336a0f6c95b122e0ae40a0808903d216c40bd82e108ca005c0158285104620841238ada82bb0adc0fa83b302ba054c1ed81e902f605f400b802b0a6a07b40398907121e204423283450d3620820f6c8790ada22720a9c15310f201c43e2415d801614846708cdb063206c4555890e82a7))))) (q (q (q (ReplayFast.packedGroup 6 0xb4291851700161474049804300c2017c0ba81ed03fa170c04a81e707aa068483682e505ba11ec1398558812b03e404a81c503c607420fec031005a148c28b851d08ee0b941cb83d515ae16fc07a82730b9e155c30141ed82ea002c003809300be018402180f101ba00c42748a83055606840e281e303a211dc28641d18a3a145c2ab8007006a03e434a880b1166232445d87c9145e091c1e190a682eb002c003809300be28ec5b841478a46145c0a885bd0439024e0a88093043a024c0788007006a074428b800b0a42054428e8147043206e42ac8a3b20da08d42c44147806213a4049814701e2001c01a81d10a46145c00585210c2e0b440ba85490b7a029443941758a2e14742ab81b90b9e457a0a3c1511449025600380350a2e147404e8553012a05fc134409d8a2e147407a847b242a1812049c0310126027400380f1006a145c28e81b901ea05ec2ab85cf21f1024e01884e9005a002c290809308ee0294172409381f203fc049409d800e03c401a803109d200b429185170016147416c81390276051c0f581e1010a0f3c1d782e508ee11ec21e85590139051e01884e905b203c42a481b8814303e407f4095800e00d428b851d0172156434a82868127068c04980f1000e00d406e88db11c21f3441e80a108e602540e888a9040e238428b81510a3a08740a380bb11da16d42ac88fb0a7a2aba0a3c15118022ff45868c08812b20f40a8817511ae2ffc6008bfd16560a4411481f3049e3cfa049c0f101ba00c4274881903fa207c3de83c51006001c01a8147008a02540e8880b09e6091404941d184ba28ec0bd40958f7a200c02281d1031e207c1e28007006a051c40a809509e6202c109817b05ae0b7407a813b03da20c4035881b0c920244332824284270b7c0ee81ed0aa107f60d1880c83af0b442a44093964a024a04ac09517be082c5ee41cd82a231f40ca8d4c830708ac1168182812b0544612819517c5024e0a8829503a2011404a8be101262f8a0dcc007006a145c28e855302fe068c0dc88bb101622a43e482f91076006c0228be48373068c28b851d0aa6001c01a84f316aa067c61d8c6b03321eb40cc8eec82f300b408d417798ee325c64f8cbf195632cc1cf870881f3098c18e884481e300c4290800b005a0ba4274847915560b9206ec03109d200b4005815101ba4464164867d01e20ba423c82e507b618a2078c03101ba054411e82c904720964003825509d2095c01684ff0ba64464006800b01aa0b94078857f08ad03c628e83a7065d035628b851d0ab2148c23b843f087602762e0803d844e0b844584031801a1b24018403996be3a047e88e0880672d7c74040318a3a148c01880f9046200f401682e5049246f404e8331090a003424381ad0666075c596834922ae171428b83450b820a340198038813b00c4168851d0a4603e4118803d005a0b948de800d05ee177c06a91410b8a118428b8151039a00cc4148831049a00e4245881f013a02e42ac880b0d2a14f407882f10416083c5ac84191c6503c627a871e813b207c0038017006a089403d853510460edc0bb4039906201ac016847f104e11b43c5866500720b1c2a78811105a15b4411807b0f7a17f47c18017008609cc08d833c807320c423f88270b4a081c28b85230b82054428e880b053a29441ae89fd16a62d9c0b78e328067081c01882d10a3a148c07c8231007a00b41728249237a003417b85df01aa450403585c5018e11840038517049600e424585c102f203c400b836106ba00cc079809d03721a648a8829f0f1a271c4e48a17118503c607c803d005a08c41728249018e00c48de85c5228201ac00682f705a2147429185df01aa00e42458179040e145c2e0800b0a4205444fe80f104c602f408d82b300ae01ec1bf40f18496118407886990f1a07f423685e7118614d434a41fd840e145c29185c10a3a2724466829d14a21a520bcc24b08c200b42a781fd02f605fc13982df03d214d408e826301e2060c3498f5b02f107f61258461005a005c017836101e605f434986970d320b7c0f18f5b0cca1e3408e826302f211b44e385fd0fd505e64e488690ff623ec2588fd480730b4428e8523005a0b948de800d05ee177c06a9141018e118428b847f007202e41128179067502e628b851d02f605fc0f58552807317140168523000e145c0a8851d00721564109899d117607f434a84f30172214408e8a011fa63d7418b4213840e148c28b81510426007c34a89fd03fa02e42df8a0110d1084e46688c503fa006c3e4807b11820c6426b84370e6e1cbc7a1878314a643c441d8a0111a107f6125815113fa03cc2cf86990f1a291a0e6c03105a2147429180f9046200f401682e5049246f400682f70bbe03542e280c708c20734109847f03fa253440a893904a6090407986990f1a179c29a853d044a1c12120c017003e006c45887d503d205ea0fec03d005a08c4172847f00620b4428e85230c0e03e412491bd001a0bdc2ef80d50b8a031c23080070a2e05448c6821703fa087451d8591050a0a94153859f08320d9c01c8559064a2e2c12082b5133a23345c089d8856b051452382530f0a1e343c7879d0d3203cc1c590cb239e007c56f896d056a1be21c5c623134227745c088d0848320c4408881f1006202c416881b0482050c1e182b50ed50d9e28b851d02fa) (q (ReplayFast.packedGroup 6 0x2e417d855901aa27f443e89331162205406484d280e700f400582d705c645b4050405f806200b401582e909ca0f2c172800d007a11f406f8055000e145c56e839b0062139401683cb05ca11ec1748043000e145c005851d00be07a403982d70142025c0d040a18062139401681750c8901ce0f485170a3a05f4818855280ab11dc23e8151000e087407c847b084e00b428b851d09fe156406a86951166040c50f402b807a00ac16782b6805700f4015805514ee037202ac00b007a021c0218151014201cc005803d010e09c43da890b0362341478c8ce6805701cc021802b00aa002c01e808700860544050cce90516234c0cb8d0e80ab015405088e9030e245a050c0a111ee061c49340a182a215b448381f3013308744814055930a242c2b68974805700c401580f50c4900ae078802d0c6e00f4018804300e600b409380dd028e03c405681e90a2e14742a9817d04ba0154006817f0056037c16b80a30016148c29086070c2e3fa43db802d000e145c0a882e513e621cc230843b023a0aec05082630132184a056c5170a3a154c0518151033e02b410e805481e31474016803100e6049c01e80dd028e002c04385230a2e148416a82df05ba03c415386170a92154c0be836307ae279423e905a81e300b40188073024e00f406e81470146002c021852100aa057423d80f082bb0b7416f85170a3a154c0be819f0159051e23c83db05c902b60da8151121626ac0f98e0c80e7002c290814680ab240c49f807310f9010e018802d0086015423c83db0f61028e440895b00e6241a02ac04303ca015405680a3201a0892081c36b1af235cc6a68d3b0f023572051c1a30086016402a80a3006200b4005852108fa0b94272837e815b068c02180550146145c018802d0a3a02b42a9847b0f6102b60d1804300aa028c0f2858680ab05740d18043015a068c021805500b200f4018802d0a2e002c28e81f5010e1394172847708f611f40b481030ab2071434a8a4301f107160038517062220ec461880b117622fc05d82f3030706c46af4169800e016428b8311031e05442dd8913121e246c495881105e602ec6a78d5f180635b400f88ad1e9609cc0c18257120d02b602a81e50b1602b2030c1b119f9010e01e800b008606ac040803100c211e4003847d006a145c283847b0a3a040c2ac82fb02d207147e3819e838b06bc5fa41698062018423e8479000e00d408182fb0a2e11ec28e85591876067c018806108f2145c23d851d000e11f401a81030ab2141c7e340438062018423c800708fa00d427d85170a0e27cc23d847708c2068c021851d02d2078c0d0c33b02fd05a60038035031e145c28e855905f6068462982eb02d205760ae8a728343145c28e855902a6076c2c4819f833e0be20b4c5170a3a156417d8007006a30b43e8890f1236204445681d50ad23c020a9c90f125614f4456410388f211ec28b851d02fe09cc2a982dd14e10186030802d0062002c290860f13d502460d88d0080c3068c01680070016049c172806107aa2e4c82a406d8016020c0de80dd0aaa02ac5f6816d17dd0186016812705ca00f4018800b02ba018408183cb010617542a483cb0826054c0f1816902f901860d1812702ba00b417283b3008600f401880070016181c03082a90342071417181e303b61524537806d00160204291851721c616fc0e881d7012207344d7893b0a7207b2048cb8b113a27643fb894913ba050415e825101220a4c86b41cd8a46145c2df81cd12a225342b085391a5d07360f685390ff607344f041ed82a23434678820d1a61075e4818927125e1f440e6891283a300b406e81b505d2240c493892f122624ac487819f09661584375406d90e21f2445688d1117e2324458806d039b0a4c2b083c0820700c423c810282eb0f2c1d8815f887e0b920a9c007006e438c005808101ba054c0af4129825223220a9c19f0155049e2738030820700c401683d30f6103760a981b5122d02ae2aa8bf48143264c4e3828f1286272429b812681270b9423e80ab015207a427f403da282024c005852100f60a0401e409984562c2c4a181f312f100f6018810308ee148c23d85170b7a11f423c80a1149e13a4168843d012601ec28e832f02a2087404c80b90ab200f204cc031020611e428b847b0a3a11f40508a4f02a211dc29185bd043a0374134817f0aa6024c04c81cc8143068c018810308ee148c23d851703a216f4049807b001614840a880a1043a05e415781478c2a0e0a050c031020611dc291847b0a2e07442de84e905a210f423c80070a0e27cc23e846101ba181c0eb814702ea028440688db11fe23b447d883d11ae091c2d18d63045a1d8a050c031020611dc23d81d108fa075c0a380a083af00b408f41758a46145c2de814702e90746049807b00161484140417581f205d20e6c5070b0d05d60a881cd0c2623b2081c09300f600c4274802d00161484078c7b705c9035e28b851d0aa6067c0818b88812b145c28e855302fe076417c8cbe812700c4078809301ae3f34018847d000e00dc07e4093812a024c152825e812b024c500809301e200c427485230a2e02540ba81d70b7d05d60188477005a148c00385170a42046c88e84250c2e1ddc1884095800e00d4018802d0a46145c2e1811d223a0b7c16e817b0c4a0b9a049c0f1000e00d406e803109d2) (ReplayFast.packedGroup 6 0x2c46ea90af1d3a03c4883839d1f02346207ad0cd01ee3a9c6c080b51ce603d48578e9d03f2441c36e80f91a31040636e80f99dea3d1207bd0cd215e3a748838d1901e20e7407b8dd505de3e0207bd0cd01663a9c0588e731b0203d45d081f881eb082c70c40f18a220cbc289851100120ccc1c1849f06fd037e8e18552803313545688a0b003228e206ec1b5036233ea06dc49705c9035e32185930c89035616480da817f31d40ca8cee81730c642328340815b1a0481140ab82e60562052c0b302e1028e01f8ac281430d24558409f817e22d204ec4d7118d02661d581c0812b10145b94093882a2862048c5991525020629489f880e700548e8406d8a4e4672033c2a104c1018e05982da80bf11fc3514057897a18ca02ac0b10309010e27791bc805f0f6c01791c0806b3e9c0078035007e424a01bc0050a622cd2015c0050012021c041802b0476420a018c22f1c9d00ae0048b392109002e0ce901e800f145c29180310056002c23b847b0b82164401585230062002c23d851708ee16f431685c1008613ec23c847d02a200dc4698217121e2044016800704ba475c27f88ad02a6007c03640378056148c018800b08f6145c23b85bd0c5a17040a8803704ba085a01ec057073500de01e8031001611f4033847908f6118427d802b0b3e010c01680070a2e054428e855909fe017c21f8441143608f40e380631716067c01b8871119a202c45982bd04a617a4064878f1b5e064c37c4037801601b40e3803108f211f423d803d00aa007c01b406d841230b202ac151047a201c02a881880c7002c018847b0a2e11e428e85590a4600ac23b85c10a0e0c7a02fc031001611ec28b84790a3a156401e847d00ce00ac29184770b7a010c23085070b3e160c5c5819f00c621c445488cd10160af40e382530bd21e3c37c828900bd018e005850709f600c423d84790a2e14742ac80430b06001c23e802d09fe27cc03188e101262032031c1c90062002c23d8479033e001c23e84fb005a13fc28b851d0ab2141c4f9803701ae065c5ac40378062002c23d8b8b007a11f4033802b0a46145c23b85bd08f211842cf8887133a207c15e82530bd21e3c30886f9051225b2005c00b0a4200dc1bf8063006200b400585210131018e018802d00161484040803709fa01b201bc09500d602440398043006200b4003800b05d2139417283d1079e0f2c0318037037a22b44698913124e1f442b2804903b102560488073006200b404a82e909ca0b9428e8517079e155c00383d1006e0e940de88ad124e243c29d80aa812b00c404a84e700db0244039803d005a001c28b800b0a3a0b941b183d307ae00dc2ab808300da06f44564095805a002c2908127012902661ea89e513d502563d282e48123002c018802d0a420244040c08105c9024601e809100e6001c28b851d06c60f541e983d70aae00dc0368128812306d40d58073007a00c4016800d0a2e002c28e82e909ca0b940fa83cf0aae02440cf857f0746173c22a4073806200b4005852100e6020626e89ea80e701cc0d5803d0062109c016800d0016148417281f50afe27ac24681b50362196467f40738056010c01e8031005a0034005852100e615fc4f584a105ca02040528926810300b417281f5001614844f588d3000e145c2bb8081122e0ba457283d107460c4448987d100c611542b2804904de05da040c577005a0b9443c80070016148428e839d06fe0f4c1eb832f0fa2037422a845704de031c0bf8017006a17f406c8679120e1aa426d4073807a00b400581bd00e6049c172809f1732020a033c141028a201a02fc611116d01560a881b3042a03241788831103e08bc11580f6805700c48aa8043000e002c290802b00be0154031806707a202041c0803109ca00b408e82d50ef50206018802b09ca00b400380430016017c02a806307a20b9423e847b00ce0ba4527808105aa0b7415280b901aa1912049d0cd16ad020600380430016017c02a802d21a901563038031008600ac02f817900aa06f4035807d000e00b41748517062213940a8821d01022c7c07c847d173502060a8821d0202001c28b831118fa320c63c8c7f0b660bac78f88d70faa24e4422893b0e8e0a540cb819105e60f042d5405582f2001c016803100560ba428b805f06221394021803d001a05440408017012a0b9423b847b08fa015406f803502ca087404980f90132001c28b8311013a060c0508a5701460bcc02588e08147054410e893b12b20ce44d740a194be214204ec8d31082012c4894099838631fc0d890c0812b05441e883cf03ea040404a88d3124e244c2b28167013102560da81b118e102060bc805f006200ac272802d05d2010c01e8081012a015417283d1079e07ba02ac00d08fa037c02a409589ca00b417485170a3a02541e7918305ca11ec2ac4095800e00b417485170622139428e8557013a02840cf83d1020232546548c9d012a0bac8d440a1805a0b94057847d037102060bc805f006200ac272802d05d2010c01e85170016054428e823302fe040404080a1149605ec07a825d0aa60f3c1728b870dce10fc07c8c8518f63c9463e40a1805600b401882e905c6189405c407383ba09b40bd405f805a017c08d805f001a00f4018802b09ca00b41e582e508fa037c23d847705d2001c28b81510a3a015c01a8073068a))) (q (q (ReplayFast.packedGroup 6 0xc429490af19a63632031c0ef00c600c4295852903e22a5c586406380c605b407780310a5614a40a0815302b2055419a82ff069a0d24181817f02ba37ac58a8d4701fa082c7be8a5d15aa1acc500874315b2158429f415d806214ac05987a71b310566018852b215e3afc0598de282ab00c42958511066205540ac822d0f0d056676e80b31bed055622484231bd5054e0778eff1e061b020a0c3df03e2050405b4145873a2d2a0a0c2ef02da00c429590af028a03bc0b6814105de14441988335158105061ef82ef006214ac8578511000a00240a0822d1e221adc6d18d91015a114422082e5072227fa0a0c2ef006214ac8578141028b3e5c6c8414185de00c429584531f2e3682077c0310a5603bc0a08e6d006214ac8578ecb0a523b8c88390651a6905060778a8882531454289874f07c903be018852b0a524334177806301de3b8c81980b31b3e40246fa40ef85de03bc545816d21123df478e8af081df00c42948d9b020203ba093d10b228a0cba092c1e10b0903d62bc8eba818b031433a40ef806214a48578ec5220e34ba074c0310a5242bc75d91071a5102ae018852b215e34b475f4063806214ac0318d69041a14a46b28d67215e35840f8821d0a22034c3268f1b01562ffc1a6832f073a45bc0da903d02aa332463d8165200d018e01881f10a56087429485110416018c0748e6d1cce03bc72f840505de3e5c5348173084e45fc61e40ef816636fc077910701e20ea46818137018903be018852b151239b2074c063041600c429480e90f320bbc72e80b3220e03c41d481371b7a031468040e98416018c58b80d3806214a407891450af2252a062c12310fd018e10580310a5242bc28980091cae395403185790eb2252c2c1838d0469018e85786bb1cad00c60778063219a1dc409480c5006203a46e180b51ff205148194031818a04a43b880ef00c64334093803120c2391c7fc8153206500c609490cd0166034c07a80310a4e37c2069d0cd01de018c09480d3024a02cc0628127028236dc6d48153836e18320a0d0cd01de018c09480d3028204920a2c127220505060918cc7024e03163b890cd215e03140698e9f0f4e3852094c77101de018c86690af0252031474d8e450166034c6e8820f1f5a08ac7d7412982821dc4866812901d202d470b412981de018c0da80ef00c61dc48668129020242ea094c0ef00c6049c8668031024642b40948e4a82032bc4138810082831dc48668141028a00c407490e1016a391c75491a5032e1d4436641458b3e29f20a0c14101661dc486690bb1b8603dc72341418ee243346e190bb01ee36da094c0ef00c606dc7d686c50cee03c40919104824f0e7407841259d6241fc72581b702da1af485140efa20e03ba07bcee50dbe2bc2077d0cd215e385486690af00d603bc07480c5004a0bbc0698ca501ee03d42938e9f1d42067438140f780d6009486690af194a06543588e4481df433485780d304162c3474f4063a19a42bc68a8ceb219a441c3b88d17016a018c07480d319be00c48048cfa81d3433407780e91b8503be07b90cd01de341c1778e75032e0bd471e4103832e2db207bd0cd1c0d03be86690af220e39ba074d0cd1c0e42bc8668e6f01e2441c1ce8d07036a048c03b86730d9e452c73a40c5a19a42bc0744095880a08440cb8f8d012a1ae435a86891dea0314084818a81db29d485040e99cde02d474d40d3a19a42bc6be80d321c243940789107073a33340918d5f036e01dc7af909e81a743346af90cd1dd63b9450a90ba81a30014004866c806303d429390cd215e03dc07480311d3e3c5c75040318a22433407b80f501d200c41ab85150a8e00342898fc501a20d4c06380fd0a4e2c5429390cd01a603b462b8d8501d605ac51640ed841a149c8668abd02d6040a069c527219a050472540d1844608ac1178f531c9d00c607a80f701d2149c86685110662109c2248031024e03441178f171d69034607a80f701d2433429385110662109c2248031024e08341f583f3162a0f7c80786db1eee04a485c8c0316d22d9406880d31ef22af407680ef003e04940e7819b0dde2c24583872709521022094d00f0db63ddc29390cd236a040a093cc571d723614075822f04161dfa018c0f70a220cc41f583f3089203d40748527162a0f7c06381f1219a08f40188129002e4334857820d16022c0c57f812708d612a4204872b068500c61158030824f14441988427201e049c35b40e98a4e2c5486690af0a22001470a8e1d1a9e083c6fd822b1ffe1b6c3708f771dce054c1988427089205140688e1f184e03a47de907a82a7353c063835306ae309c07e80eb102e196a0a2c0eb084e112470f822f0d1a3ffa07bd0cd028a03dc1158dfa828b03dc11590cd1c9603dc11580f50a4e43340a0cf171c9904760ac86b51dea452a07bc0f50a4e433407b811d1d5244ec755411d81ee03d486690af023904a629390cd215e3a846c28a8f04161adc21381f7024f059436d8b1916f90476293811d024e44ec37d8d84824f07c47588a6118aa360c20286d8823b04747588e9f1b062aa4547411d85de065c51090031e09040e62b8f1718a903de07a8527219a385c07b8c271c3a353c1c3820f0db103de86685271c3a42bc70a8a8f084e3e8c6a740f5a19a03d407b82711ce503e678f8687229103de05a9143219a) (ReplayFast.packedGroup 6 0x2de05680f1073a441c012802100c6382c1778023016e33a2031c031012a00842958063018238bc07b8dfe8183008c2bc8021004a00c404a852b03e208742888529015a049c86680b316c636a44a5904e80c70bbc056809500460084018852b0ca21d9c031820f0af2441c0788cf5073a465a031c0950046008403182ef015a008c01080310a56380c88380f1028a33d2031c2ef1e3e3c3c0fc826b0e8e1c84202900500c616ac094861b1c7502b604a802500460084018852b215e389c6d580b301623884704849305de10143aa8b5f1c523c54390874704d604a2055c025004247246fc4095804a00c401090b705de42bc6a885291aaa1da40114025804600840188529004a02540568d55220e03c41ce80ab220633a205bcb4b1bf102b604a8025018e00840188511015602dc06080ad184a0d348bf832f09ca0fcc1f589bf07960e4417240ad812a00c42948511024e00940188529004238340118579018e14440188095016e030406286ad0159031604a80250042048c8838ce881830d2455640ad818e005c07580fd145102ae3b880b5006214a40108e2b012a008c88380f119de0e748814095a15e00840128e09016a1dc4710406385de1454288820f080a2c4c2d4902c804b009485780211dd637f2012ceeb006207c4295821d0a5200840118e031a96380410780d30cb9008e0108d57004242bc7128023220e33ca000c2ef0001008e01090cd20fe008c0808e0e8047008405a87711c590086018852b215e008401280b50046363c7658ebd05de101405585cb0c9a1ae4342815c80470084018852b215e018c72c8197004a02d40118021215e02546c582ef203502560318025016a008485780951ca5018e0cb8023004200c42958529215e06bc80586cf0d9a3b9c78d90a31d8e3e346c640258042018c85780ac8047008c01240ab804242bc2fa8702804b008403180310a5614a48578ec71b1a39f405a802501563aea011c02100c642bc01180ad9ade008401890af00c639fc0cb852b1d02084405687751cf502b60108031215e018c73f81970a563a047c686b51dea087410880091f723a0c78088d903460e4c51140238046008485780b5015a0bbc72940ada15e008401880250bea02d429580ad14da3afa056c023015a00848578d60815b42bc0108031004a14ac72c80ab8422025420291771965008e01090af02da008c01285f502ae022635a8ef51e61008e011816d0042018c018852b215e3a0485086b51dea00848578063234a39fa011d0af00c600846c78d6f032e02d46c582ef0d61008601081970046031405a80b100c600c4294910701e20e740448e8516da338a044c0f1073a008c01080c5016a022406880e88113031405a80210046065c078839d0112441c0558cd11f1a15e435987670add02ae0b88020811300c429585291da22db40554023804200c4295852905de008c0cb8095220e022480d8d30811300c42958021032e008c04a910701e20e7417785110c9e040c5fc834d22fe109c05640238042018c01885290a22008c044834d065e0e740608753028203460da8178818314440188023011245fc213834d0042065c056c2ef006200143b08fb314d102260188529180e008488380f102d22fa2011c2ef0042065c01885290c9e196c35c901f1ac9008606280b100c600c486680050012008485c90d905de022419a82ff069a30240b9865b15c21ae43358fed0046063c28780fe81130bbc288832f073a441c66a81b502a9008601080c5016200c42958511011202b46fa8167183902b628880310a56008404482ef220e03c41ce80ad02ce3e0469a40ad9f022fda044c021018a02d405880310a2237a4631834d22fe0cbc1ce8089220e3e0469540898a220cbc2728031018a02c405a8de90a523b3c00280ad220e1a740938d2b23720c3c0ac8123113e2d0c8af88890a6e228a010c0c5016a02c4018852b0a5203447678ed71bd205cc10880eb21421acc35c866b0d12008406080890222044c7e58cba81a3031405880310a5614a428a851105de03b47718df502e603ac570865b0cce19ac35c8207224600847f69199066a02240c78cc10662034421381ff04461a3a076c2ef018a02c401885290422101407680f91bdd03b60b980ec82cf059c8bf417587260c3a0b3c42702cd031603180310a52144c00280c502ea060c0cb910703f603c41d4869d1a1a2fc412d857902e60cd411f8a5483070314031913482fb05f40c18af50b4e2bea0c1c5a50b462bda0becaed15d616845734175818a018c89a8511006245fc8ad852b043a109c06280630a52065c8838d0d1a22332c5438d1302ce178c6858f01087217fc4a740c580c603140ba80310a5205c46b94179a29640a484e4175a1b21b8c177812301e20e740da8654818b05d403180310a5614a410e821102f23a34078839d036a031417790651c81031603585111d0e42f405991b9018905e60ba81971f1a05de35a8ef5203905d603180310a5614a47478e9302e303c40b4c39d0205059e2028211205a059c38e81650d0a2a6c3a54167a1421c8c816415d87260c6a0acc2ef00c600c42958529219a05640ae821120ae43640a98d9482bb0bbc768903302a637aa0acc2ef006214a44a5887f02463a142bc905282ab19d46a241538af203be091889e80c7018c78b80ee8283)) (q (ReplayFast.packedGroup 6 0xe7427283a307560b9468b8441087e374c7568a0d1c8d02263f685a50b421f5c82c880080bb014417780a305d6017428a85990b360224048ce7105d60bbc2af81691a2e3aac0808d7e8113126c281855f072227fc1bd800306462b7202ec0510a0219842af81690936140c27c82ef0146001c048861704d605e45c2853308a6149409e800101d227bc26284c100060dec1ce8323018601740d180b7006a055408e8cff1a5202fc63a808919dd04760918deb023a35041088dac82ab0bbc0aa888d107221dc0258cba81870bac17780c281d3157c028849b01220bbc30b84f9058a15240bc816901460bac07483911d560bbc1758d17037a06d448e892d0b4224c2074c0510abe126c04882ef0c2e2e14229817904d605a417589ff06f60e741918b110187345c6e980c31c8d024602885010cc2157c0b4849b05de0bac26584c7098627fc1bd8a1d073a0c8c5888ea91a2e329c0cc81b5203a1b3c339807503460112028c0a305d60bbc176842709ce03a40488ebd1d3627dc75f8ec108aa458c23d8e2100a214a475d85e30b92267c3be87790e8a3c6c0c8830f070a0e4c2968cae83230bac17682ef1d3600546578d431b15014617682ef05d63a6c7108f3b061a32bc1c2819d1b16350c02886b8823300140008312812303a427380070122001400080b307d6117423c8313023245720adc11310710246251809115a62d248a0814182820bb40d185fb11ea042c08388df212220fa0a0c2ed034617ec43b40e98b2617742ec80071ee2000407482070402028c17680ef089a2b4c5a486ad034617ec43b8b5f1b8a048c68440ef85de0bb45528e7a81d317640038f710002177405182ef05da03a4710844d15a62d246d586ad034617ec676812310ed03a60038f710002157c2c982eb05de0bb40748ebd1d36065c055901104d63aec1028579043a252c86288d881d30bb42518ad3034617ec46c815b043a1ad47fd8ab681930ab431b40ab832e3cda051c55f0b1a0bac17680a3000214ac05584a301222b4c2db81a301d2185c0bc8d7d194a17ec0cd40ab8146149c29585110abe167c17582ef05da40cc7fc8e9b1f3e45548a0857901561984283847d0882160c4178dd312ca032444f40ab85de167c17580a31ff240cc29582ed1d3615e4288855f1f3e345c8a090610a4e1634653819d0156114c6e98123113e431443b40ab85de0bac8aa8001170a08140a040a38abe139c2c6800705de0bb429285d90342064405180ab195e03bc22a40ab8322028c003855f0b1a149427381fb064e02ac4d24191800e157c2c685250bb2139c17582ef05da3aa474d8191065219140218ea705b20b3c2bc85852166037449441a1800e157c2c6852505d60bb425180f1023227bc1f5803f01d2068474f8d7d194a044c0cc81a3107d0686251855f01e2001c2c68525023227bc0209141034200fc1f580e905d6112c0de8c871a7a03740b641a1800e157c2c685250bb2139c17580c7037a455432280dd05ae242443d90690192204a08cc4a30bb2157c17582ed084e0244901800901660e0c1948ea31cde37441388118833f046c0d1819b822620fa078c04d01261e4c20f40a3802a028a028c67100a103be17582ed05de3a6c2958ebd08f211ec23b830d0b7a2cec1c28619040e2a9c71040ab8a0e157c0c885830882001c17582ef01560eac19486af1d52374c7538d170af2442407740ab8abe0644220847d08ee11ec23c84fb0a0e16342cf80f10a56409458885bd061a3ff48c080ab015b0f8c057908305b241ca055c1a3070a05fc17781bd159a02b4027819b017e02ac695419b85d606d43ad8843125a006448e8253081503c628385010736454c078404f9d9e34a465c8c61036a013a0c9c579105d06460038531205506261c88b4c830f048c43d418584ee431c7b491b283070bac17683bd067d012610f890c808b0124022804711cd012642b8049107d05e62248b8482e32844172416d8226210a078c2eb05de109c21c8441087e03c20b4d15309762c720b3c3ab158e0e34196844105c9040e298919102060cc20b1c5d7226d057625d839a81b7127406d415984ee3cd20abc1131afd055643b88a70ace22320a2c2e5073613741bd40f19ba6345c7568e47207e03c208ecc191b7637a46d681af02d604720a0ce711c8e345c3298eac825306640cb8c8e822313041cd410386a60b92005cec302063b540888eaf034e002a088c2eb1cca065477641039cca0654044c0891fe1002e6348edb02061b3478d800a820706547988e648017002c73240ff88ee483a014c029090e0db207ecaa108fe0b9207cca05219103de0cb8f3e81e3048c0b140ed836e28247d640e9823612fc58240d3802a0e5c18740b789062dbc8348ac905ae0b7405b827881a311f44f240c587ae2792060c4d70632119457740b7a20209fa056c3d7015102ae2bc8535070a0e3489985830eca23e432d409583320622031cc2b19de15e464980a901161fe432e40318002001400483931e7601cc0188fcf1f7e052c8ab834707560ea414182e480630004284851906ee2c9a012c00100123cec03990a9154211fc011c3ad05c9008613b8b76800300c4294852b0042009404a80231c6636bc05980b11c563834202820f0001008e05680f1073a441c012802100c6382c1778023016e02c466c8b4b0155) (ReplayFast.packedGroup 6 0x238c0b984a9076e11ac822834081e32c444f580c58a320cba061c00b05de0bb423d80c31d7a051c71040c3806a059a04cc00b05de0bb42728099031211ec0628e210652030c093805d1c550316272818908f603141c88393070a002c01a80f102ce051e17782ed195e3aec0ce805d0aee3f1c52a88e30a7a23f2078c47b001600d4528852f21a1031600582ef05da3af419480c3024e0174767409987221394172843908fa11ec08c8385001600d4176839306e60dc41b780f114f222641fd8a510a2a27cc009821d009a17ec45588e3101e236400f89fc809b0bb40c78fc700ba3b247628d8d1d8e388c30d8098801700d4062800b0146051c272804d02ca05d40b4839307220dc41b7818905d203c453c847b08fa046431783fb0a2a27cc009821d240e05de17681a30bf605f447187cf101e006c62f4169818a002c0a384e502ca05d40b4847905d2036c508417588ee2d120b4c0c502ca051c272800b014600d41768119061e26fc1869189157e005424b852b0a52481c8a6811b1532068c2fd890111de1f3c47e85a1008a32d20b2c147018a002c0518503079a0f441e583cf02d2034e18680d30a52046c17681a30bf61f3c0b288f882d303140a383cb079a0f3c1e883a50a06013400580a3006a0bb420a83e913de18bc28980730622068c2fd80131202239c3e788f90ac232cc62e808b1a4101360a384e5018a002c051803505da00fc020804d06f20dcc3688a1105d218bc4df81a30bf611dc48088e70f9e0b9408d8045079e04f46594147818a002c0a3850702ea144c85480a302d105d600580c5028e141c051826502d317ac0af4147818a051c0a9c4e70311051e062814702a60df40018311001603142a78fcf0146057a0b2c2ed008a32cc2bc8cb082bf0bb40d185fb014d054e06281470016028c17683e901b63cec18681a30bf60f64053c8eb014e23e20a3c0c50016028c01a82ed0a2614ac29490a906f60dfc54c8ab5034617ec1f480db0006239c477890111fa0c3c2d083d91d9604f62b088f88147028c221843903120e8c1918b4701b626fa051c4430872062401885192046110c21c8189168e036c4cb403183f6036c1bd400b818a028c005802f807e00c400a8147001d002e01a82ef05da00bc65e800b1c6100be13b802e825f0bbc0de88d501ef06c416940e9827a0664097402f85de059401a802f1db603dc71840a7806a15b48e288d4805f059417780e901ee057c0b280f702a6029c24680a3005e031417582ef03161b4c3cb8b1b20c205a422c88730a66408a0b4c0a3005e03141779025034636b46158fcd1aa603ac407415385de028c0b283ab034603a407b8c9319de06640da88df11aa0b0479740e99976195c71640a785de028c01780c502d20df41bd8a350082146419780e9204246e4053833502a637a465d8c631a56048c04587c682a705940a9819903161b3c3358743205e0bbc694912d18c1054e1778c8918ea054c65c41698146031401a8391071a059e08090d082bf0664649413d9976065471640a385da0bbc051402f85da0bbc01780a39ca600d40518ec2805f00bc062844108a20eac0c49021146a05fa017c13d05da0bbc710813d05da0bbc0178caf1a3e3af40b290bf033a05da017c0c5028e00541c9803f027a00d47ce800100e600bc0ad8b3d09ca0df20adc073002a0e4c01f920106fa0f341d84147872600fc2908517005a0dfc1748072827b00d409e4145806200547ce413d88a6434208ec44921a1031617682eb018a04747224125832e385208ec2eb05da031401a8ea50147059484c81b10145031606282eb05de00d42248eaf1d52059413b80f71c2d03a60f5854f20620d7c2c240c5806a434205fc04107c6051c19740b7963a031452240a3a2b21b0204cc2110ad50226091815a80bb01744ed899f0a76233a02ec05d117a14dc465405d8a7a14e44cd403580a2028c2af805d006a1664221844909462e14820403580ba01442af80b703f61ec4028805d016e026408e855f03f6040405180bf0186001c23c847708fa046401a8089002a05d2044c58305de02a404480e9133620bc3fc801b18ce178c632408985de3b446948cb918c2022c0444035802600d2074c0e90af2178c76b40998abe07ec0208b1d07563e7c8a98a8101321374854851102ce4094056411d80a2157c02e80b703f61ec402880b70abe07ec051805d017e030c2c189db000e11e423b847d08820464588883305de04746f382ef001e365400980eb18c104762bc8de9001e365c00980eb18c50406227815e81d33b642bc8ed2818714c41a5852901bd02fe0fd847b05ca13942279021229902de02e805105de157c05182eb1d5602dc0618ead0a66114c7cf8a7f1ba6442468b8123017e173c45140c385de01441758ea90abe028c2e280c301d23e7c8a985311d4e45342bc8f0d13b503a606185c505de0bac05b805d0abe014468b80e91ba6442409188a308f61984840814481d3030c2e280b705de01441758ea900ba028c22884410cc20b9465380e906be391c753914d036e15e4496812513b503a602880a305d60bbc0a38351069e31448a6808b0ff9030e17782eb016e028c755805d0abe01442f18ea70a623e7c53f8d17017e374c2288441147a0cba05fc0c70246442444985a50b4221fc82c88a6816f0bbc175805100ba)))) (q (q (q (ReplayFast.packedGroup 6 0xf2c1b7804300520bac17682ef1d3600440c08e6f06e601ec17582ed05de3a6c0598dd11dd6391203dcfc307f90046002801102220fda036c2ed001e17ec0d187ac808700a41c982ed05de007c1b78391031201b4657807b008601fc6ef8d8b0236044c43087ab1072032c0678123100a212c68f8259029203ea03fc3cb018e01fc2c18089090e0382044c2ef05da031c03f8ebb195e362c08d811310a6219c29b886b0912038203fc2ed05de32bc23082eb0a6a0d6c6c5811b02262184431885309a210d439a870f06860cfc00b83c3078a219c4c087c280870b4403d801f07960dbc014818900da0dc41b982ef05da4504021912701ae0bdc00391710292003c75d8583060205fc02e407b80520e4c17682ef003e0dbc1c8818900da32bc5e28ebd070a02241ff847f0902120c20b8d8b1d7e023c16891ff1cf6083c08d91410d5a0354089868b00fe01ec063884b10a621ac42188050f86188415c81cb00361572047c02906de007c17682ef1d7e362c2418caf0236044c402886110c620e4065810b1bbe213c05880ff1cf6083c423907905350226000800505da0bbc0368ebd08c20e744a383131d760cd41ae848718b2362c17682ef195e044c08d808910ba21844318805095213440758495066e10d2044c2ed05de32bc5e28bc10236044c42e886110c6201425480bd09a203ac6ef843501621cbc73d86f304ea15f404783c9165101b62068115011100de0898cb6805300dc00f80290c0e0ea404c850100da0286299859503a643ca04cc36f006e00a430383a90796007c17284c101130fd42ca863e80db181c31f40378052181c1d583a905de0bac1e5801f006e06242858ea91a2e391c65381b701123a9c547919b0152022c55c87d2806f00a41d583a905de0bac00f80371a2e391c0db82eb05de0f2c75480891d4e2a3c1a9919b00da17ac8a383690fa6244400e88ae80db0bac1778ea71d521404303806d1d5618bc30d8ab91261022630385350af2451455c8928806f0eac1d483730796007c1c983e7202a00dc03140778ff21f8429b87fc806f022408c84830e961b447db402987560ea41b9836f0796007c014839307ce062403b803701124054031c39d05de45140318d29197239746308e2b036e022c0b5821a8113004c050406385de02a40bf806318c634ac72f8cbb011605bc3e5406385de018c2bc86ff119500de00f836f00520ea41f3818900ee0e441b8803702322d0c19891450902105c28d80890c8a0b54162812c81130bbc76d8ed51dc2430c76f4077881a04641fb402987560bac1b8837306de0e7400f802900ee060405280890132347473c8ddd01da394204cc0a503020eac1d482eb000e165c08a915d026e12042418533047a06f4490887b125a204c48480cb0b8e376a044c3ab01b901de01483ab05de0bac68b8089036a140417583ab05de345c1b7839d0aea1db43b786771e9201dc84e8dd3223a0bac177818d04e2042c738892500aa44e2044c01f06de00a404482eb05de3abc00383ab1a2e0ea48a080990246374c198848701ca038416580011ee2191204cc2eb07560bbc68b839d1c8e06dc03b80918cee1db42ba408985d60eac1778d170a66391c0db8043227221ec492802d820e210a014c3a905de0bac1b8837306de0f2c00f850b05ca131c26484c101123abc014851b0a6645d2014c2eb0a160bbc00f836f06e60dc41d483cb05ca13242608089194e0eac68b8eaf094e00a40638a1305d60bbc091889b112e20e444984d10226118c24a84090e521cf2014c2eb07560bbc68b802d07520dc41b983cb073a007c6e9833101223ab431d8f710002391c007861f04461ba414b85470051024617582ef1ba6171432282c505961dcc7dd809081130eac1d482eb014a04546ee8d1d195a362409b8088809b01742ad8e9c803f007c02682eb05da0bbc74d80351d4a43bc78390d1058a11343808dd11cde43d4722404d89ce00d4026801f05d60bbc7838ab921a20b5416c843f0892143472381a503622352034c5791d39013617782eb003e02640cb8e17009a007c1758099088601a204cc2ef05d6013400f8ea9088610e42868cab032a386a034c4390a1a04a2026c01f05d60bb40928e9e803f0e3400f847902a5007e1c9801f098211dc17284e910e6050400f830706122b74260804d08ee0b94274838500160bbc5a381010932160c034874b04ce0cbc02e851919723b3c0d180b7033204ba034c58308ee2d1c56e8069015200ac7d3406985de002c522804f034603a445588e30a7623e2026c01f060e0c2456e835f0726007c260847705ca21cc2748140803f02641c2800b006a0e4c1c880c3014601a409380db01a211ec05d8313023614ac026801e8177030c04c812701b611ec08c84dd157e03441f88393072201a40518385001600d4185811b003e1cb48b3804c803f0bb42fd82ed11d622ac47788e311fa203c41f83b704a214f400f80bb0e21049e08c83fb0a3e14541c18003062501a605181191ee6000c03480db13d6147c1fd406980d214a408c800b006a11ec23e8a510ab6146c53b858705be0b8c90585bd044205da061c09901864084078c2ed05de388475e8393195e06746c58391033d030e1c8839301320e1400582eb05de0bb4061818913ca133c0d180f1178a2f047108ebb0bf623ac45588f511de) (ReplayFast.packedGroup 6 0x25fc3da8885019e003c0598dd0805305447cd401b803a0104034802b05da0bac0198c4f001a007c02c813f1d4a00f40148077030220dc24686f1010609dc4b7801b1039020e0d5826b218e1b543508321021d01de17582ed1cde3a9413a80ad0446087c4bf881d019a374405980e2805300f400e804100d600ac006801f00b204fc17582ed00663a945d78bab00d206ac03b8e6f00b609d44bb897f09ae0eec1d087150106048486386d50d42043c246848f00521bcc378846512dd01de2ce80b5106e2cdc0a7820080b704fc10f403d8056003400f8059027e0bac17680331d4a016c10f802b00b200cc00f800d05d60bb409f8ea500b600f42ce80b50302482424e80db0a1a0f5474f80671f921fe440085630f9d016e13b87dc807b003400e8041003e020c02c813f007a031c07c821e807b0074006802b0066010400f87f10f7e11a43f484d70f52016409f82eb05de0bb46e884350166038c39b800f14c63d0c3eb8a530f86132402d908e803b00ac006801f00b20bac176803300d23454046801d07a61bc41b28029090e2c8c01e87c70246374405980e0807b007c0068069011a00ac175803305da345402c801d0de200a4591808f027e3a9441b8e6f04ea0f4c1b28487014a02b417582ed044603340728dd0803b01a4046802b05da0bac0198c4f001a007c02c813f1d4a2ebc5d582ef007a13ec24e818100fe087c4bb898312fe25bc3ee83bb091e007400d80c11172207406391b0807b01a4046908b007a143403b403d807a00348458069011a00ac175803305da34546278489013e029400d899100de2222052c80900de2092046c3d7158900f6845802b05d600cc1768d1500d200f4562801f001a016401582eb00660bb468a908b007a02942308069189e04fc752808f013e023405888890036202424188371cde09d410f888481630bac17782ed025601bc09184351322270439a870f067e14d429b910d1379027e01982eb00560bb40068e9f003e3454047850100b204fc7528baf17560bbc3f087e90f8e0edc09180c10c3a200404bc1bf0c6901de00f800d00560bac01982ed1a2a023c0348c4f00b204fc7528baf175606ac1778ca501161f843f487c7076e048c060848f022e1fd43e181bf22c900f6034802b05da0bac0198c4f003e003417783b307aa0f5c1c7808f194a022c3f087e90f8e01dc232833f09ae048c574870a8067003400f803300b2007c00682eb013e127425d837500d204fc01580db08c206f403591a30a3614c41968f6f090a121c41b83f901660f8c0ef8a31012e00f40dd8159043e0ac4427897b12ee25fc4c4881d130e221425883b90c922daa056c1ab1ecd029606d82e5098200a204bc07921150226386871680d3005c006801f00b204fc034832d011213f455c4089801a007c02c813f00560bac1768bab175e3a9474f9147012e036c0c0808900fe087c2bd8977130625fc4b780b90922123c2329044812f13ec55c4069803e016401582eb05da0f4c0528e9f003e01641e980a500560bac17680ad01b60d840348096815b007c006805907a600ac01484c100be0e6c01f81bd09de3d32052c35501b6027e04f81bc812f451c006801f00b204fc0158089093a2ae2044c13f05d606040ac821f130d0166015801f05d60bbc1768e9b1c8e022419a80a51d5201640d580ad2346027c29891430ebe314404b8355148a138c28640ad837a0166052803f05d60bbc01582ed1d36003400f8059070602a628c833280b30164175802b05de00340528ea901120f4c1768e9b1c8e3c2c68b81b712321f4c037887b09c61a7c8a185830af224a202cc2eb00560bbc0528ea91c8e01640d888d5032e385a052c08907a60bac177802b05da3a6c00f80a51a2e057404f40a585d600ac1778ca71c8e01ac0db8ea9037a066404ac1a311a9022617582ef00560bb474d800d003e0cb2019c3d3065900ae006801f006600ac17e832c809f103406d402b8066003400f808900561274014402b803e00341c9803301120cb41a682ff060200ac0a6838d070a013a015d1a3013e1464271802a809f160c177804f015206f404a84ef014902561778d2b18ea33fc2bc81b10129029617780a50af2318c72f8cbb03621e7a052c9bd113e01bc3fc409f963a026628c91a2805700ac77d408f8fe226e4037889681130f9c19640439b1e364c30d8d908067007c00680f107220e4c08d8043027e00cc0c0821f034601ea03fc27104ee3a0a03dc8f5107e042446f4033803e003407883910726046c021813f071a0dd424e80db081a20dc10f8033016604641ae80ad159a068c41f88df020a21da019c00d003e03c409f838d01b6103441b83910726046c02191ef153200cc10f82ed0346087446f809f04ee364a019c2ed0912068c10e817d00662362021c2ed072617ea014c3f707ea002428f8382801b13ac006401185da349c6908c731a46044c30d886e801b0bac17680290086007c1b782ef1d360604737837107960044627807b001a00040598d7d1ba201fc751863f045e04541ff84c10db20b94107840f1d4101fe17682eb189e35f46e880eb1d3e0bbc74d85950a4a463c2978e9d228a064a03dc02905d6010c1768e9f05de3a6c1b783cb003e1b245ba83fd07ee3a94751858f09823a8431782e50c3612044ea89e30b8e058c4b54011803e)) (q (ReplayFast.packedGroup 6 0x2c1be8a4106f60024020811b0a3e017c0d1807a801700f4206841100460064005818109ca05d41e88447223a3f2c0a0403b858a190a00cc019007a104420680230062105401cc00505da087401c8937120a0b040df827a803300f4208840d004600c4176826b00fe002e20a8411000a0bb437b87010302095406c89f1001613940ba82e9079e0f4402e855b0076088462d81bf003100f601882eb05da3a9413b82ed05d600c47528005007a123436b403d800a06343678767007a00c4006805300b20e741be8fcf0012010402fc13502810166002857480a700140c686cf0ece0bac1768e9f0ae200344b985650ac2237c353898c807b00c4006851f0b3a0fb401e804b9f320dea01ec00505da087c03f890c8053003402c80290ac6159c4d64029801a26cc2b289de803724544988561125100160298005007a0054030801b009600c41768e251d963b346c78cb304ee1e22002c0610036012c0028053001a0bb48248029082210347128ecb1b1e08440348071043a252c2b689410046017a034c053009600a41ff800d2092018400d82ed1c4a1bf476540298096006c0028053001a00a2030c04b00360014029800d00da0184014c029061e0c54289851500020fe417490a902bd01860258053001a01b4824801b0062001417684110c5e01a4030803900e201da034c053009600340369049043a01a4038c03f00e2013c59e83db07a22cc41884071881a10440c089eb14820ba4289831080d3006c025803100a600340369049082218bc00282ed00d201c2036c01b009600c4029803d00da10443178015000a0bb403bc1a300e317ec02c406d80a600f4036801b009600c4002800d05da00a40308039156643bc41b403d8096006c029800d0a56105401e830c80db081c02980150096006c00282ed043a01a42fd8059055a18c2034c2a304420b8c0d44061801a24f44a585610aca03244a9405f836a3482011c3a5004501660068901027a239a012c0250d7d012e036801b80a6001400682ef003e0164017804b22a60eac28c8a350036408c8c9805b81d2029a025c053001a007c0254059801a005c025c2ef01ed006e0d582ef229e03da009c0450fca1f0c02587ce800b014c00680050016004c013901502fd004e0068053000a153c01981eb00160bbc176805b0106161402f83810a523e841e784df061a292c0bd8419009e095c12e8ebf18b238846c580e30422377c0758816800b014c0068069000600540098981000a0c1400d805900da00a403082e9093a268a036c2ef05da01c2030c053000a0f64006802905ca0d6c885401b80a601b4002c06900a60034177800500c20eac00d8331014603da00dc0530a62006a030c003018a0dfa002c05300d2004c00a898100060014818805983560bb40428060800b014c00680590a520c340348013002a001400182e303ce160403c84150822103402782e51132111430080de80b301a40018053001a161403b830d0a26016203bc1e700a601a4009801500ee105403c407780a601a400a82df03ce44bc0298069002600544c0800303560bb42c1914500f2140c04280310c6e06d40088cce80d3014c00682ed00d20c442898529228a01dc041837e80ef014c0068069062214a48a2905e80d3014c034806d8696442a034c00d00a601a41ec82ed010601b403b4083808201860da806080db13e4029800d00d20f64176910b2396161c7d082d905be2e4c0368079016a0fbc018811f04fa01ee2fd807a80f30bbc1768e531d7a32bc62c8e21033a05ac455407788fe014c17782ed05ca1044038c1b11ca501a618a85292215017e0f5854f06fe000c2c285290621016e029800d0a9e07ac17685130b0e01cc818858507660f742fd81a30a6a153447e87cf11ce23cc47588e308e201c426b83a10112060a02cd14506fd014e17580dd001a0bac17782ed00820164029915306fe3a6c1d680310c7d014e02c82eb05da157c029800d21a2005a02cc00d05d60bbc02c8017089206c4723405985d60bb4029c1b11c8901468a983ab002e14647c780be809b022c3e7403d801a00a42958a4901263cec23c82e901b60f640af4033800a00041884031801a0144015ca2300121b22014c4971421009e7df851122fd007e00f840d0692046457e830c803f007c0fd803101b60ea40b8401f81461464289851f20761034208801f068e2e7200fc5190661006e28c81fb0b05005e04c9152801f0584073400d803e003402c800f0036060441b8375002e02141eb80db0902007c00680590036060424e883700be005c196802b001e0dd404280b502a200cc0148fa703d20f5c0298027015d00ce0068059003e003c00d818106ea127400b80b50b3a04fc1ea80db2412021c8fe813923e208dc320402985d60bb4026401780560bac06e801b003e003402c84470302127441b805f016a1674007813f00560bac17782ed1232248443d891109b211941db801d00de1f4c1eb80db24121204409892d0196094c21a87370e6a3d0c38780f3067e005c29b83691251007617582ed1a2a2dec31f401b801e003400f8059027e00ac175801b02b2087c17580dd1219006e020800f001a021c006801f00b204fc35681330262190a007c00d003e016409f802b05d60bb403480331d4a0074020801b07ae420c03c8053005239bc13a805b015a) (ReplayFast.packedGroup 6 0x4600582ef05da000476182eb1d36003c75e85030a2614ac29490a91d7e18bc75d910f0f29003e00082eb05da0bbc0058e9b000a00340078a4108be0e742af8ec3218e1b3c3b38058801f000400582ef05da0bac74d84e1001e0ec485485130abe056a007c015001e480428985170049003e003855f0049002e006800b002e454c1d580410a320df419784dd08f2003c5228085059a004400c82e5097e29cc0324019801a002c00b80010756454c28c832f008200d48bd4011801a002c00b803500820eac8a98519065e00048bd800b075601040078085001a005c1778001211a068c02d400f801a002c00b804107560df424691530a320cbc01a800107b6004400c8a352326420c007401985d60bbc7578ea9194e06640ab810c8023002c020800d07560df400b848d006a0bbc1758001000a00bc75782770dad002e0de800b0002068c007400b800a06f43d781450015003e00282ef01d22352005c0010016003c8688453037a0bac1778dd31a2e00148848186801f000417582ef00163abc00783a9037a0bac1778eaf000a0072007c2ef05d6000400683331c8e14641bd848d1405002e17782eb00020014006855f006a002c0078b4f06fe06f424d8003007e245448e891912420ccc1da84d708c6144418a8bb1176a329c00c81130236210a007c3a3006a001c000800d001e009c80a814500c5003e1d4839d001600d42af82ef05d600040028d17001e0044090813b21560b0c164827120e1004617582ef1a2e2ed45d88607000a0034010812b002209ac0c686cf0daa19cc3b386a100ea15cc1e381bd123a2484231891505d60bbc25680190e821bcc389873907121254799401185d60bbc68b80210256031c5da8005001a0bb4008897b12fe25cc0c684630d9e10d4339873314b201d2008c0c705d60bbc0028271021604147388dc30b3601543b98203037a41744928843097a3e22007c2eb05de345c0028dd301224272005c1bd000200d4006855f00160dfc55083a30752001407e891107022dfc240892d0022001c0a281030dce003c8a14011800a0bbc08186e7001e32e408d816d1b29003e00285370a7a24a42a188ae801700d417782eb0002001401f800b097212841bc832d037a11fc172834706a20f6c68b919b0f3e329a005c03f0012000c00680350c0e00045a783a30752002c253850109861314008908b001a0bac177906b146e006c0aa8ea91a56009c091800f1bd10046002800d05de24544988921124a210c268849505321ce43cd86270ace006c83388d48017001400682eb05de0b943738483029606b407081bd1a2e21ec0918dd280030034000800b003e004401a802a803f005c1d5804107d20df2008c00b0022130c04b800b1fc60034000801f005a1bdc55982a1057e09fa008c00d0002007c0de802d037a0004005801107460ea40118181092e028431f402d800a0bac0ac80488047001422583e90652442449286e710f613140164011800204740068005037a24c4000801f00221274054837a80230034002891505d600c4494801111aa159c0114031801a001448a82eb0ac2008e75b801d84ee00ec4864011a396079c19585310b09002e00680010016127424b8051037a0004006801f143a002c24b849d00a20044018848d06ee14647c78023026e001448a891910f624c42b3856111aa24a483383dd07b21f4c037801c806300141758067227e06fc153890d0dee0562008c00d0016125c000849d00a2123450e801f000a00441bf803f140e112c0118031003644fc0df82ab122a23542b28928803700140068029146e006a018c001001a28740058497093a0144008837f007e281c2259109004210e4172801f000a3d1c1ec81bd003a246403787d2804700141758eb71bae061468d4021800a06f443d4011801a002c0008a1d003e0bac1d180db087220dc0ac801080330bac17784ad0e9100460068a1d0016127400084970746036c0288439106e001410f81bd1219002e0068a1d0002007c00282eb2406056410f890d0096003400082eb003e28749018159043e0014486851f1f320082000c00b0062001400682eb05da00040088ea51d3e431c13b86d30f2e0064289851f004212343048b1b0c323a842e1820701563852010c3fb00120df200cc005218e1b543508277001a0bac176837b06fe123401f8ca51e6635f2008c00b00022ccc000800b001a265c24e8031000a0bb40d185fb15722352000c031001a002c00c800100222b8c2ca884d157d0006000850516f1006601882eb05da3a9400290c70d9e1d9c1ce857480230e74005803105d60bb41d280111d4a008468a401187a20f341e78503001a034a005c031001a0bb401e8411082a18bc005804f00220de41e783d10032046c0d185fb0052239c41f87cf008e32ca00cc0151679004601e800b009e003400880410032005404d8b3c803300f4005804f002201ac1d983e9093a00c420884150c5e046c00c83db00822ae40424019801a0bb40d185fb11c6239c41f88eb11e62404232809d0966050c26b86470e31004600583e9007a013c24e848d082a1044018800d05da004400a807100fe00e2008c3b30c5e001400682ef05da046c0d185fb11aa239c41f88eb11e6240484584b30286191c0218877002200dc03787cf07b6238c0c280c0801700f4208800d05da))) (q (q (ReplayFast.packedGroup 3 0x3af42fd85130a5600a41bd8a9100ae032482c820301dd005600082ef05da002c0068005000e077c65782eb1d363af40cc80151f423aec2c290b4802b0004003800d000a01f41bf855f06fa420c281801189fa1292007c00703450016000800b05da0bbc75e800100160bb41778007195e0014710819d0129001e00082eb05da0bbc0058e9b000a003c75e8007002a42a4289807306b20f640084015800e002c00082ed05de0bac74d800f1d7a005400283cf0102004607a8928800f002c00082ed05de0bac74d800f002a003400880070abe42a41e680331f390046005800105da0bbc1758e9b001e00fc008917b00e5) (ReplayFast.packedGroup 2 0x400582ed05de001c65780090082347c75e80030332013462c4013801a004a001c00105d60bb4177800b1d3600347d08003001200140038caf1d7a06643e780451ffa00a488683d90a06141c33f4009800a001c00082eb05da0bbc0058e9b001a01f40ef8015000600240208a331e8e3f9428184fd0622)) (q (ReplayFast.packedGroup 1 0x3c000800b05da0bbc0038caf0012004c7fe80030002002c17682ef000e32bc0048013000a003475e802920d607841bf837d0abe161c25f80108007) (ReplayFast.packedGroup 0 0xcba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27918 : (runProg 6 (evenMask 217) (s27918,get4 s27918 0) p27918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h21 h50 h51 h55 h57 h67 h74 h77 h82 h83 h85 h101 h118 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s27918 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z4043,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1304,Z4785,Z1304,Z1304⟩,⟨Z2144,(R Z6753 u74 74),Z2144,Z2144⟩,⟨(R Z3101 u128 128),(R (R Z7495 u82 82) u83 83),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z347 u67 67),Z4206,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1517 u77 77) u85 85),Z5142,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u112 Z2280 112),(R (R Z6912 u74 74) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3397,Z7702,Z3397,Z3397⟩⟩,⟨⟨Z616,Z4363,Z616,Z616⟩,⟨Z1751,Z5591,Z1751,Z1751⟩,⟨(R u112 Z2477 112),(R Z7101 u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3641⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4534,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u101 (R Z1922 u97 97) 101),Z6282,(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨Z2885,(R Z7251 u74 74),Z2885,Z2885⟩,Z3855⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4086,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1359 u74 74) u82 82),Z4923,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R Z2186 u74 74),Z6777,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3176,(R Z7532 u82 82),Z3176,Z3176⟩⟩,⟨⟨Z389,Z4242,Z389,Z389⟩,⟨(R u96 Z1549 96),Z5203,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u101 Z2335 101),(R Z6987 u118 118),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3447,Z7738,Z3447,Z3447⟩⟩,⟨⟨Z724,Z4399,Z724,Z724⟩,⟨(R (R Z1791 u3 3) u51 51),Z5800,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2517 113),(R Z7140 u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3703⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4582,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R Z1999 u37 37),Z6494,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2958,(R Z7290 u74 74),Z2958,Z2958⟩,Z3877⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4134,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1413,Z5007,Z1413,Z1413⟩,⟨Z2224,(R Z6816 u83 83),Z2224,Z2224⟩,⟨(R (R u127 Z3260 127) u128 128),(R (R Z7583 u83 83) u118 118),(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4282,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),Z5280,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),(R Z7028 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3501,Z7780,Z3501,Z3501⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4439,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1840,(R Z6050 u83 83),Z1840,Z1840⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7181 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3758⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z4639,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u48 Z2045 48),Z6573,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2996,(R Z7330 u83 83),Z2996,Z2996⟩,Z3978⟩⟩,⟨⟨⟨Z295,Z4167,Z295,Z295⟩,⟨(R u96 Z1452 96),Z5088,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z6863,Z2242,Z2242⟩,⟨Z3328,(R Z7615 u83 83),Z3328,Z3328⟩⟩,⟨⟨(R Z560 u67 67),Z4330,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1650 96),Z5422,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7059,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3560,Z7832,Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4494,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1864,(R (R Z6183 u74 74) u83 83),Z1864,Z1864⟩,⟨Z2748,(R (R Z7218 u74 74) u83 83),Z2748,Z2748⟩,Z3810⟩,⟨⟨(R u96 Z1236 96),Z4722,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2084,(R Z6718 u83 83),Z2084,Z2084⟩,⟨Z3052,Z7364,Z3052,Z3052⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1312,Z4806,Z1312,Z1312⟩,⟨Z2158,(R (R Z6759 u74 74) u118 118),Z2158,Z2158⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7513 u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z353,Z4215,Z353,Z353⟩,⟨(R u32 Z1521 32),Z5146,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z6925,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3418,Z7715,Z3418,Z3418⟩⟩,⟨⟨(R u13 Z628 13),Z4375,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨Z1756,Z5612,Z1756,Z1756⟩,⟨(R u112 Z2483 112),Z7119,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3651⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4543,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1946 u37 37),(R Z6362 u82 82),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R (R Z2892 u118 118) u128 128),(R Z7256 u74 74),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩,Z3861⟩⟩,⟨⟨⟨Z182,Z4098,Z182,Z182⟩,⟨Z1371,Z4933,Z1371,Z1371⟩,⟨Z2191,(R Z6797 u82 82),Z2191,Z2191⟩,⟨Z3184,(R Z7538 u82 82),Z3184,Z3184⟩⟩,⟨⟨Z401,Z4254,Z401,Z401⟩,⟨(R u96 Z1559 96),Z5217,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),Z6995,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3460,(R Z7749 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u13 Z738 13),Z4407,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1808,(R Z5962 u74 74),Z1808,Z1808⟩,⟨(R u113 Z2551 113),Z7152,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3710⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4602,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u101 Z2014 101),Z6530,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7310 u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3895⟩⟩,⟨⟨⟨Z263,Z4142,Z263,Z263⟩,⟨(R u32 Z1420 32),Z5061,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,Z6833,Z2229,Z2229⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7591 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z518,Z4298,Z518,Z518⟩,⟨(R u96 Z1604 96),Z5303,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),(R (R Z7040 u74 74) u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3510,Z7786,Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4454,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1846,Z6074,Z1846,Z1846⟩,⟨Z2670,(R Z7186 u74 74),Z2670,Z2670⟩,Z3762⟩,⟨⟨(R u32 Z1206 32),Z4662,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2053,(R Z6582 u118 118),Z2053,Z2053⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),Z7347,(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩,Z3986⟩⟩,⟨⟨⟨Z299,Z4178,Z299,Z299⟩,⟨Z1463,Z5097,Z1463,Z1463⟩,⟨(R u48 Z2249 48),Z6868,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3339,(R Z7620 u83 83),Z3339,Z3339⟩⟩,⟨⟨Z565,Z4338,Z565,Z565⟩,⟨(R (R u96 Z1658 96) u128 128),Z5438,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2434 112),(R Z7084 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3572⟩,⟨⟨Z991,Z4506,Z991,Z991⟩,⟨Z1868,(R Z6195 u74 74),Z1868,Z1868⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7224 u74 74) u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3821⟩,⟨⟨(R u96 Z1244 96),Z4743,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,(R Z6731 u74 74),Z2110,Z2110⟩,⟨Z3078,(R Z7378 u118 118),Z3078,Z3078⟩,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4066,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1327,Z4839,Z1327,Z1327⟩,⟨Z2167,(R Z6766 u83 83),Z2167,Z2167⟩,⟨(R u127 Z3135 127),(R Z7519 u82 82),(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨Z377,Z4226,Z377,Z377⟩,⟨(R u32 Z1531 32),Z5163,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u13 Z2311 13),(R Z6950 u82 82),(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3432,Z7721,Z3432,Z3432⟩⟩,⟨⟨Z671,Z4383,Z671,Z671⟩,⟨(R Z1761 u97 97),Z5712,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2506 113),Z7125,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3660⟩,⟨⟨(R u21 Z1096 21),Z4559,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1955 101),(R Z6390 u82 82),(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R u113 Z2928 113),(R Z7262 u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3866⟩⟩,⟨⟨⟨Z187,Z4110,Z187,Z187⟩,⟨Z1380,Z4952,Z1380,Z1380⟩,⟨Z2205,(R Z6804 u82 82),Z2205,Z2205⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7551 u82 82),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4262,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1572,Z5250,Z1572,Z1572⟩,⟨(R u48 Z2361 48),Z7003,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3488,(R Z7754 u118 118),Z3488,Z3488⟩⟩,⟨⟨Z767,Z4415,Z767,Z767⟩,⟨(R (R Z1815 u67 67) u97 97),Z5986,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2604 113),Z7160,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3718⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z4614,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R Z2028 u119 119),Z6541,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2984,(R Z7317 u82 82),Z2984,Z2984⟩,Z3923⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4150,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1431 32),Z5067,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2233,Z6841,Z2233,Z2233⟩,⟨Z3319,(R Z7596 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4306,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u127 (R u96 Z1608 96) 127),Z5332,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2402 48),(R Z7046 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3521,Z7820,Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4462,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1851,(R Z6118 u83 83),Z1851,Z1851⟩,⟨Z2674,(R (R Z7206 u74 74) u82 82),Z2674,Z2674⟩,Z3767⟩,⟨⟨(R u32 Z1215 32),Z4682,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),(R Z6634 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u127 Z3032 127),Z7353,(R u127 Z3032 127),(R u127 Z3032 127)⟩,Z3994⟩⟩,⟨⟨⟨Z310,Z4190,Z310,Z310⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5107,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨(R u48 Z2259 48),(R Z6888 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3378,Z7690,Z3378,Z3378⟩⟩,⟨⟨Z588,Z4346,Z588,Z588⟩,⟨Z1712,Z5459,Z1712,Z1712⟩,⟨(R u48 Z2456 48),(R Z7089 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3616⟩,⟨⟨Z1001,Z4518,Z1001,Z1001⟩,⟨(R u101 Z1900 101),(R (R Z6214 u74 74) u118 118),(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u63 63),(R Z7241 u74 74),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u63 63),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u63 63)⟩,Z3829⟩,⟨⟨Z1254,Z4757,Z1254,Z1254⟩,⟨Z2121,Z6737,Z2121,Z2121⟩,⟨Z3086,Z7385,Z3086,Z3086⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨Z158,Z4074,Z158,Z158⟩,⟨(R Z1355 u82 82),Z4906,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2179,Z6772,Z2179,Z2179⟩,⟨Z3158,(R Z7525 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z382,Z4234,Z382,Z382⟩,⟨(R u32 Z1535 32),Z5184,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2327,(R Z6956 u82 82),Z2327,Z2327⟩,⟨Z3437,Z7731,Z3437,Z3437⟩⟩,⟨⟨Z697,Z4391,Z697,Z697⟩,⟨Z1770,Z5744,Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z7131,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3684⟩,⟨⟨(R u21 Z1105 21),Z4574,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1968,(R Z6414 u83 83),Z1968,Z1968⟩,⟨(R u113 Z2936 113),(R Z7275 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3872⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4123,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1407 u83 83),Z4969,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2217,(R Z6811 u83 83),Z2217,Z2217⟩,⟨(R u127 Z3249 127),(R (R Z7560 u82 82) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z471,Z4271,Z471,Z471⟩,⟨(R u32 Z1577 32),Z5266,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),Z7016,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3495,Z7766,Z3495,Z3495⟩⟩,⟨⟨(R Z773 u77 77),Z4430,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1822,Z6018,Z1822,Z1822⟩,⟨Z2646,(R (R Z7175 u74 74) u83 83),Z2646,Z2646⟩,Z3733⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4627,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2038 48),(R Z6550 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2990,(R Z7323 u83 83),Z2990,Z2990⟩,Z3947⟩⟩,⟨⟨⟨Z289,Z4158,Z289,Z289⟩,⟨(R u96 Z1445 96),Z5071,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2238,Z6849,Z2238,Z2238⟩,⟨Z3324,(R Z7602 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z548,Z4319,Z548,Z548⟩,⟨(R u96 Z1645 96),Z5350,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),(R Z7054 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3553,(R Z7825 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4478,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1856,Z6142,Z1856,Z1856⟩,⟨Z2678,(R (R Z7212 u74 74) u82 82),Z2678,Z2678⟩,Z3774⟩,⟨⟨(R u32 Z1221 32),Z4710,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),(R Z6682 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u127 Z3042 127),Z7359,(R u127 Z3042 127),(R u127 Z3042 127)⟩,Z4002⟩⟩,⟨⟨⟨Z334,Z4198,Z334,Z334⟩,⟨(R (R Z1513 u77 77) u85 85),Z5122,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R u112 Z2273 112),(R (R Z6903 u74 74) u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3392,Z7696,Z3392,Z3392⟩⟩,⟨⟨Z601,Z4355,Z601,Z601⟩,⟨(R (R Z1736 u2 2) u50 50),Z5495,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2472 112),(R Z7096 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3620⟩,⟨⟨Z1034,Z4526,Z1034,Z1034⟩,⟨(R u101 Z1912 101),Z6254,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨(R u55 Z2841 55),(R Z7246 u74 74),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3850⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4769,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2133 u97 97),Z6745,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3093,(R (R Z7490 u82 82) u83 83),Z3093,Z3093⟩,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4050,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1305,Z4791,Z1305,Z1305⟩,⟨Z2145,(R Z6754 u74 74),Z2145,Z2145⟩,⟨(R Z3103 u128 128),(R (R Z7498 u82 82) u83 83),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z348 u67 67),Z4210,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R Z1518 u77 77) u85 85),Z5143,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u112 Z2281 112),(R Z6914 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3399,Z7704,Z3399,Z3399⟩⟩,⟨⟨(R Z617 u74 74),Z4370,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1752,Z5593,Z1752,Z1752⟩,⟨(R u112 Z2478 112),(R (R Z7102 u83 83) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3642⟩,⟨⟨(R Z1040 u83 83),Z4535,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u101 (R Z1923 u97 97) 101),(R (R Z6350 u82 82) u83 83),(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨(R (R (R Z2887 u118 118) u119 119) u128 128),(R (R Z7252 u74 74) u118 118),(R (R (R Z2887 u118 118) u119 119) u128 128),(R (R (R Z2887 u118 118) u119 119) u128 128)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4090,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1360,Z4926,Z1360,Z1360⟩,⟨(R Z2187 u74 74),(R (R Z6793 u82 82) u83 83),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3180,(R Z7533 u82 82),Z3180,Z3180⟩⟩,⟨⟨Z392,Z4243,Z392,Z392⟩,⟨(R u96 Z1556 96),Z5209,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u101 Z2338 101),Z6989,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3452,Z7739,Z3452,Z3452⟩⟩,⟨⟨(R u13 Z735 13),Z4402,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1796,(R Z5887 u74 74),Z1796,Z1796⟩,⟨(R u113 Z2519 113),Z7142,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3704⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4590,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z2004 101),Z6498,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2959,(R Z7291 u74 74),Z2959,Z2959⟩,Z3878⟩⟩,⟨⟨⟨Z247,Z4135,Z247,Z247⟩,⟨(R u32 Z1414 32),Z5058,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,Z6829,Z2226,Z2226⟩,⟨(R (R u127 (R Z3261 u119 119) 127) u128 128),(R Z7585 u83 83),(R (R u127 (R Z3261 u119 119) 127) u128 128),(R (R u127 (R Z3261 u119 119) 127) u128 128)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4286,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1601 96),Z5286,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),(R Z7029 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3503,Z7781,Z3503,Z3503⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4442,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1842,Z6058,Z1842,Z1842⟩,⟨Z2661,(R Z7182 u74 74),Z2661,Z2661⟩,Z3759⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4642,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2047 48),Z6574,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2997,Z7343,Z2997,Z2997⟩,Z3979⟩⟩,⟨⟨⟨Z296,Z4171,Z296,Z296⟩,⟨(R u96 Z1456 96),Z5089,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),(R Z6864 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3333,(R Z7616 u83 83),Z3333,Z3333⟩⟩,⟨⟨(R Z562 u67 67),Z4331,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1652 96),Z5424,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z7061,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3561,(R Z7834 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4498,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1865,(R Z6190 u74 74),Z1865,Z1865⟩,⟨Z2749,(R (R Z7220 u74 74) u83 83),Z2749,Z2749⟩,Z3813⟩,⟨⟨(R u96 Z1238 96),Z4723,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6720,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3054,Z7367,Z3054,Z3054⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4058,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1315,Z4816,Z1315,Z1315⟩,⟨Z2162,(R Z6761 u74 74),Z2162,Z2162⟩,⟨(R (R (R Z3131 u53 53) u57 57) u63 63),(R Z7515 u82 82),(R (R (R Z3131 u53 53) u57 57) u63 63),(R (R (R Z3131 u53 53) u57 57) u63 63)⟩⟩,⟨⟨Z354,Z4218,Z354,Z354⟩,⟨(R u32 Z1522 32),Z5152,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,Z6930,Z2292,Z2292⟩,⟨Z3420,Z7717,Z3420,Z3420⟩⟩,⟨⟨(R u13 Z634 13),Z4378,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1757,Z5636,Z1757,Z1757⟩,⟨(R u112 Z2485 112),Z7121,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3652⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4546,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1950,(R Z6366 u82 82),Z1950,Z1950⟩,⟨(R u113 Z2921 113),(R Z7258 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3862⟩⟩,⟨⟨⟨Z184,Z4102,Z184,Z184⟩,⟨Z1374,Z4938,Z1374,Z1374⟩,⟨Z2200,(R Z6799 u82 82),Z2200,Z2200⟩,⟨Z3190,(R Z7546 u82 82),Z3190,Z3190⟩⟩,⟨⟨Z403,Z4255,Z403,Z403⟩,⟨(R u96 Z1560 96),Z5240,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2351 48),(R Z6996 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3463,Z7751,Z3463,Z3463⟩⟩,⟨⟨(R u13 Z739 13),Z4410,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R Z1812 u97 97),(R Z5963 u74 74),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2556 113),(R Z7153 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3712⟩,⟨⟨Z1148,Z4606,Z1148,Z1148⟩,⟨(R u101 Z2016 101),Z6533,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7311 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3903⟩⟩,⟨⟨⟨Z267,Z4143,Z267,Z267⟩,⟨(R u32 Z1425 32),Z5064,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,Z6836,Z2230,Z2230⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7592 u83 83) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z519,Z4299,Z519,Z519⟩,⟨(R u127 (R u96 Z1605 96) 127),Z5304,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u112 Z2390 112),(R Z7042 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3515,(R Z7788 u118 118),Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4455,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1847,Z6090,Z1847,Z1847⟩,⟨Z2671,(R (R (R Z7202 u74 74) u82 82) u83 83),Z2671,Z2671⟩,Z3763⟩,⟨⟨(R u32 Z1209 32),Z4666,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z6590,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7348 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3987⟩⟩,⟨⟨⟨Z300,Z4179,Z300,Z300⟩,⟨Z1466,Z5100,Z1466,Z1466⟩,⟨(R u48 Z2253 48),(R Z6869 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3352,(R Z7621 u83 83),Z3352,Z3352⟩⟩,⟨⟨Z567,Z4339,Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5440,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7085 u82 82),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3613⟩,⟨⟨Z992,Z4507,Z992,Z992⟩,⟨Z1869,(R Z6198 u74 74),Z1869,Z1869⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7225 u74 74) u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3823⟩,⟨⟨(R u96 Z1245 96),Z4751,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2113,Z6732,Z2113,Z2113⟩,⟨Z3080,Z7380,Z3080,Z3080⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4067,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1330,Z4854,Z1330,Z1330⟩,⟨Z2168,Z6768,Z2168,Z2168⟩,⟨Z3141,(R Z7521 u82 82),Z3141,Z3141⟩⟩,⟨⟨Z378,Z4227,Z378,Z378⟩,⟨(R u32 Z1532 32),Z5173,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u13 Z2314 13),(R Z6952 u82 82),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3433,(R Z7724 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u13 Z676 13),Z4386,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R Z1762 u97 97),Z5720,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2507 113),Z7126,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3675⟩,⟨⟨(R u21 Z1100 21),Z4562,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1957 101),(R Z6398 u82 82),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u113 Z2930 113),(R Z7264 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3868⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4111,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1383,Z4953,Z1383,Z1383⟩,⟨Z2209,(R Z6807 u83 83),Z2209,Z2209⟩,⟨(R Z3207 u128 128),(R Z7554 u82 82),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4266,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1573 32),Z5253,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),(R Z7004 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3489,(R Z7760 u118 118),Z3489,Z3489⟩⟩,⟨⟨Z768,Z4422,Z768,Z768⟩,⟨(R (R Z1817 u67 67) u97 97),Z5990,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2615 113),Z7161,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3719⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z4615,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z2030,Z6542,Z2030,Z2030⟩,⟨Z2985,(R Z7318 u82 82),Z2985,Z2985⟩,Z3927⟩⟩,⟨⟨⟨Z286,Z4151,Z286,Z286⟩,⟨(R u32 Z1432 32),Z5068,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2235,Z6842,Z2235,Z2235⟩,⟨Z3320,(R Z7598 u83 83),Z3320,Z3320⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4314,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1642 32),Z5333,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),(R Z7047 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3522,Z7821,Z3522,Z3522⟩⟩,⟨⟨Z894,Z4463,Z894,Z894⟩,⟨Z1852,Z6126,Z1852,Z1852⟩,⟨Z2675,(R (R Z7208 u74 74) u82 82),Z2675,Z2675⟩,Z3769⟩,⟨⟨(R u32 Z1216 32),Z4686,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),Z6642,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,Z7355,Z3035,Z3035⟩,Z3995⟩⟩,⟨⟨⟨Z320,Z4191,Z320,Z320⟩,⟨(R u21 Z1484 21),Z5115,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2260 48),Z6892,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3384,Z7691,Z3384,Z3384⟩⟩,⟨⟨Z590,Z4347,Z590,Z590⟩,⟨Z1723,Z5464,Z1723,Z1723⟩,⟨(R u48 Z2459 48),(R (R Z7090 u82 82) u118 118),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3617⟩,⟨⟨Z1005,Z4519,Z1005,Z1005⟩,⟨(R u101 Z1901 101),(R Z6222 u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z7242 u74 74),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z3830⟩,⟨⟨Z1255,Z4760,Z1255,Z1255⟩,⟨Z2122,Z6739,Z2122,Z2122⟩,⟨Z3087,Z7386,Z3087,Z3087⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨Z159,Z4078,Z159,Z159⟩,⟨(R Z1356 u74 74),Z4908,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2183,Z6773,Z2183,Z2183⟩,⟨Z3163,(R (R Z7526 u82 82) u118 118),Z3163,Z3163⟩⟩,⟨⟨Z383,Z4235,Z383,Z383⟩,⟨(R u96 Z1546 96),Z5185,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u101 Z2329 101),(R Z6958 u82 82),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3439,Z7734,Z3439,Z3439⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4394,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R Z1787 u3 3),Z5745,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u113 Z2512 113),(R Z7132 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3691⟩,⟨⟨Z1113,Z4575,Z1113,Z1113⟩,⟨(R Z1976 u118 118),(R Z6422 u83 83),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 Z2937 113),(R (R Z7278 u74 74) u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3873⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4126,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1408 u83 83),Z4971,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2218,(R Z6812 u83 83),Z2218,Z2218⟩,⟨(R u127 Z3250 127),(R Z7566 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z472,Z4274,Z472,Z472⟩,⟨(R u32 Z1578 32),Z5271,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),(R Z7017 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3496,Z7776,Z3496,Z3496⟩⟩,⟨⟨(R Z774 u77 77),Z4434,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨Z2647,(R Z7177 u74 74),Z2647,Z2647⟩,Z3735⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4634,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2039 48),Z6558,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,(R Z7325 u83 83),Z2991,Z2991⟩,Z3959⟩⟩,⟨⟨⟨Z291,Z4162,Z291,Z291⟩,⟨(R u96 Z1446 96),Z5074,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2239,Z6850,Z2239,Z2239⟩,⟨Z3325,(R Z7603 u83 83),Z3325,Z3325⟩⟩,⟨⟨Z550,Z4322,Z550,Z550⟩,⟨(R u96 Z1646 96),Z5353,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),(R Z7055 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3555,(R Z7826 u118 118),Z3555,Z3555⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4482,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1858,Z6166,Z1858,Z1858⟩,⟨Z2679,(R (R Z7213 u74 74) u82 82),Z2679,Z2679⟩,Z3794⟩,⟨⟨(R u96 Z1229 96),Z4711,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),(R Z6686 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u127 Z3043 127),Z7360,(R u127 Z3043 127),(R u127 Z3043 127)⟩,Z4006⟩⟩,⟨⟨⟨Z335,Z4199,Z335,Z335⟩,⟨(R Z1514 u85 85),Z5127,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2274 112),(R (R Z6904 u74 74) u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3393,Z7698,Z3393,Z3393⟩⟩,⟨⟨(R Z612 u74 74),Z4358,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5506,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2473 112),(R Z7097 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3632⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4527,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u101 (R Z1918 u97 97) 101),Z6258,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨(R u55 Z2843 55),(R Z7247 u74 74),(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z3852⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4773,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2134 u97 97),(R Z6748 u74 74),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3094,(R (R Z7491 u82 82) u83 83),Z3094,Z3094⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4051,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1306,Z4799,Z1306,Z1306⟩,⟨Z2146,(R Z6755 u74 74),Z2146,Z2146⟩,⟨(R Z3104 u128 128),(R (R Z7499 u82 82) u83 83),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z349 u67 67),Z4211,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1519,Z5144,Z1519,Z1519⟩,⟨(R u112 Z2285 112),(R Z6915 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3412,Z7712,Z3412,Z3412⟩⟩,⟨⟨(R u13 Z621 13),Z4371,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1753,Z5603,Z1753,Z1753⟩,⟨(R u112 Z2480 112),(R Z7104 u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3644⟩,⟨⟨(R Z1041 u82 82),Z4538,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1924,(R (R Z6351 u82 82) u83 83),Z1924,Z1924⟩,⟨(R (R (R Z2888 u118 118) u119 119) u128 128),(R Z7254 u74 74),(R (R (R Z2888 u118 118) u119 119) u128 128),(R (R (R Z2888 u118 118) u119 119) u128 128)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4091,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1362,Z4929,Z1362,Z1362⟩,⟨(R Z2188 u74 74),(R Z6795 u82 82),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3181,(R (R Z7534 u82 82) u118 118),Z3181,Z3181⟩⟩,⟨⟨Z398,Z4246,Z398,Z398⟩,⟨(R u96 Z1557 96),Z5211,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2344 u77 77),Z6992,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3454,Z7740,Z3454,Z3454⟩⟩,⟨⟨(R u13 Z736 13),Z4403,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨Z1797,Z5955,Z1797,Z1797⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7143,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3706⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4594,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z2007 101),Z6506,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2962,(R (R Z7307 u82 82) u83 83),Z2962,Z2962⟩,Z3879⟩⟩,⟨⟨⟨Z261,Z4138,Z261,Z261⟩,⟨(R u32 Z1418 32),Z5059,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2227,Z6830,Z2227,Z2227⟩,⟨(R (R u127 (R Z3262 u119 119) 127) u128 128),(R Z7588 u83 83),(R (R u127 (R Z3262 u119 119) 127) u128 128),(R (R u127 (R Z3262 u119 119) 127) u128 128)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4290,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u127 (R u96 Z1602 96) 127),Z5293,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u112 Z2387 112),(R Z7030 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3505,(R Z7782 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4446,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1843,Z6062,Z1843,Z1843⟩,⟨Z2664,(R (R Z7183 u74 74) u118 118),Z2664,Z2664⟩,Z3760⟩,⟨⟨Z1201,Z4650,Z1201,Z1201⟩,⟨(R u48 Z2048 48),Z6575,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2999,Z7344,Z2999,Z2999⟩,Z3982⟩⟩,⟨⟨⟨Z297,Z4174,Z297,Z297⟩,⟨(R u96 Z1457 96),Z5091,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),Z6866,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3335,(R Z7617 u83 83),Z3335,Z3335⟩⟩,⟨⟨(R Z563 u67 67),Z4334,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1653 96),Z5432,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),Z7066,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3564⟩,⟨⟨Z989,Z4499,Z989,Z989⟩,⟨Z1866,(R Z6193 u74 74),Z1866,Z1866⟩,⟨Z2750,(R (R Z7221 u74 74) u83 83),Z2750,Z2750⟩,Z3816⟩,⟨⟨(R u96 Z1241 96),Z4734,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6725,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3075,Z7368,Z3075,Z3075⟩,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1316,Z4817,Z1316,Z1316⟩,⟨Z2164,(R Z6762 u74 74),Z2164,Z2164⟩,⟨(R u127 Z3133 127),(R Z7516 u82 82),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨Z360,Z4219,Z360,Z360⟩,⟨(R u32 Z1523 32),Z5158,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R Z6948 u82 82),Z2295,Z2295⟩,⟨Z3424,(R Z7718 u118 118),Z3424,Z3424⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4379,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R Z1759 u97 97),Z5658,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R u112 Z2487 112) u128 128),Z7122,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3654⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4547,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u101 Z1951 101),(R Z6374 u82 82),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u113 Z2924 113),(R Z7259 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3863⟩⟩,⟨⟨⟨Z185,Z4106,Z185,Z185⟩,⟨Z1375,Z4939,Z1375,Z1375⟩,⟨Z2203,(R Z6800 u82 82),Z2203,Z2203⟩,⟨Z3191,(R (R Z7547 u82 82) u118 118),Z3191,Z3191⟩⟩,⟨⟨Z404,Z4258,Z404,Z404⟩,⟨(R u96 Z1561 96),Z5242,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),Z7000,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3465,Z7752,Z3465,Z3465⟩⟩,⟨⟨(R u13 Z740 13),Z4411,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5966,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R Z2574 u82 82) u118 118),Z7155,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3715⟩,⟨⟨(R u21 Z1159 21),Z4607,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u101 Z2018 101),Z6534,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2978,(R Z7313 u82 82),Z2978,Z2978⟩,Z3915⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4146,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1426 32),Z5065,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,Z6837,Z2231,Z2231⟩,⟨Z3317,(R Z7594 u83 83),Z3317,Z3317⟩⟩,⟨⟨Z522,Z4302,Z522,Z522⟩,⟨(R u96 Z1606 96),Z5305,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2399,(R Z7043 u74 74),Z2399,Z2399⟩,⟨Z3517,(R Z7790 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4458,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1848,(R Z6102 u74 74),Z1848,Z1848⟩,⟨Z2672,(R (R Z7204 u74 74) u82 82),Z2672,Z2672⟩,Z3764⟩,⟨⟨(R u32 Z1210 32),Z4674,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z6598,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),Z7350,(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,Z3990⟩⟩,⟨⟨⟨Z308,Z4182,Z308,Z308⟩,⟨(R u21 Z1477 21),Z5104,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2254 48),Z6871,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3359,(R (R Z7624 u83 83) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z573,Z4342,Z573,Z573⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5441,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2436 112),(R Z7086 u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3614⟩,⟨⟨Z993,Z4514,Z993,Z993⟩,⟨Z1870,(R Z6206 u74 74),Z1870,Z1870⟩,⟨(R u55 Z2797 55),(R Z7238 u74 74),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3824⟩,⟨⟨(R u96 Z1247 96),Z4754,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2115,(R Z6734 u82 82),Z2115,Z2115⟩,⟨Z3081,Z7381,Z3081,Z3081⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1333,Z4868,Z1333,Z1333⟩,⟨Z2170,Z6769,Z2170,Z2170⟩,⟨(R u127 Z3147 127),(R Z7522 u82 82),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z379,Z4230,Z379,Z379⟩,⟨(R u32 Z1533 32),Z5176,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2316 u37 37),(R Z6953 u82 82),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3434,(R Z7726 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u13 Z678 13),Z4387,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R Z1763 u97 97),Z5733,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2508 113),Z7128,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3680⟩,⟨⟨(R u21 Z1101 21),Z4566,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1959 101),(R Z6406 u83 83),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u113 Z2933 113),(R Z7272 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3869⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4114,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1396,Z4959,Z1396,Z1396⟩,⟨Z2211,(R Z6808 u83 83),Z2211,Z2211⟩,⟨(R (R Z3208 u118 118) u128 128),(R Z7555 u82 82),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4267,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1574 32),Z5263,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),Z7006,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3491,(R Z7761 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R Z771 u77 77),Z4426,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1818,Z6002,Z1818,Z1818⟩,⟨Z2628,(R Z7164 u118 118),Z2628,Z2628⟩,Z3721⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z4622,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u48 Z2032 48),Z6543,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2988,(R Z7321 u83 83),Z2988,Z2988⟩,Z3931⟩⟩,⟨⟨⟨Z287,Z4154,Z287,Z287⟩,⟨(R u96 Z1440 96),Z5069,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,(R Z6843 u118 118),Z2236,Z2236⟩,⟨Z3321,(R Z7599 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z544,Z4315,Z544,Z544⟩,⟨(R u96 Z1643 96),Z5343,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),(R (R Z7048 u74 74) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3524,Z7822,Z3524,Z3524⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4470,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1853,Z6130,Z1853,Z1853⟩,⟨Z2676,(R (R Z7209 u74 74) u82 82),Z2676,Z2676⟩,Z3771⟩,⟨⟨(R u32 Z1218 32),Z4687,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z6646,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u127 Z3037 127),Z7356,(R u127 Z3037 127),(R u127 Z3037 127)⟩,Z3998⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4194,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u13 Z1485 13),Z5117,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u48 Z2261 48),Z6894,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3385,(R Z7692 u118 118),Z3385,Z3385⟩⟩,⟨⟨Z591,Z4351,Z591,Z591⟩,⟨(R Z1734 u2 2),Z5491,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2460 48),(R Z7092 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3618⟩,⟨⟨Z1010,Z4522,Z1010,Z1010⟩,⟨(R u101 Z1906 101),(R Z6227 u74 74),(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u63 63),(R (R Z7243 u74 74) u118 118),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u63 63),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u63 63)⟩,Z3847⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z4763,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2130 u97 97),Z6742,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3088,(R Z7389 u118 118),Z3088,Z3088⟩,Z4031⟩⟩⟩,⟨⟨⟨⟨Z160,Z4079,Z160,Z160⟩,⟨(R (R Z1357 u74 74) u82 82),Z4910,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R Z2184 u74 74),(R Z6774 u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3166,(R Z7528 u82 82),Z3166,Z3166⟩⟩,⟨⟨Z385,Z4238,Z385,Z385⟩,⟨(R u96 Z1547 96),Z5194,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u101 Z2332 101),(R Z6965 u83 83),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3445,Z7735,Z3445,Z3445⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4395,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5757,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2514 113),Z7136,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3697⟩,⟨⟨Z1114,Z4578,Z1114,Z1114⟩,⟨Z1977,(R Z6425 u83 83),Z1977,Z1977⟩,⟨(R u113 Z2939 113),(R Z7280 u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4130,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1410 u83 83),Z4979,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨Z2219,(R (R Z6813 u83 83) u118 118),Z2219,Z2219⟩,⟨(R u127 Z3253 127),(R Z7578 u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z475,Z4275,Z475,Z475⟩,⟨(R u32 Z1580 32),Z5272,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),Z7021,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3498,(R Z7777 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z775,Z4435,Z775,Z775⟩,⟨Z1834,(R Z6035 u74 74),Z1834,Z1834⟩,⟨Z2648,(R Z7178 u74 74),Z2648,Z2648⟩,Z3737⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4635,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2041 48),Z6562,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2993,(R Z7326 u83 83),Z2993,Z2993⟩,Z3974⟩⟩,⟨⟨⟨Z292,Z4163,Z292,Z292⟩,⟨(R u96 Z1450 96),Z5075,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2240,(R Z6851 u118 118),Z2240,Z2240⟩,⟨Z3326,(R Z7612 u83 83),Z3326,Z3326⟩⟩,⟨⟨Z557,Z4326,Z557,Z557⟩,⟨(R u96 Z1648 96),Z5368,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),Z7057,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3557,Z7830,Z3557,Z3557⟩⟩,⟨⟨Z941,Z4486,Z941,Z941⟩,⟨Z1859,(R (R Z6178 u74 74) u82 82),Z1859,Z1859⟩,⟨Z2680,(R (R Z7216 u74 74) u83 83),Z2680,Z2680⟩,Z3799⟩,⟨⟨(R u96 Z1232 96),Z4714,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),(R Z6714 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u127 Z3044 127),Z7361,(R u127 Z3044 127),(R u127 Z3044 127)⟩,Z4007⟩⟩,⟨⟨⟨Z336,Z4202,Z336,Z336⟩,⟨(R Z1515 u77 77),Z5133,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2275 112),(R Z6906 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3394,Z7699,Z3394,Z3394⟩⟩,⟨⟨(R Z613 u74 74),Z4359,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1749,Z5537,Z1749,Z1749⟩,⟨(R u112 Z2474 112),(R Z7098 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3635⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4530,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z6270,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2852,(R Z7248 u74 74),Z2852,Z2852⟩,Z3853⟩,⟨⟨Z1281,Z4775,Z1281,Z1281⟩,⟨(R Z2135 u97 97),(R (R Z6750 u74 74) u82 82),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3098,(R (R Z7492 u82 82) u83 83),Z3098,Z3098⟩,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4054,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1307,Z4805,Z1307,Z1307⟩,⟨Z2156,(R Z6758 u74 74),Z2156,Z2156⟩,⟨Z3105,(R Z7512 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R Z352 u67 67),Z4214,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1520 32),Z5145,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z6922,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3417,(R Z7713 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u13 Z622 13),Z4374,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨Z1755,Z5610,Z1755,Z1755⟩,⟨(R u112 Z2481 112),Z7118,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3649⟩,⟨⟨(R u21 Z1044 21),Z4539,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1943,(R Z6358 u82 82),Z1943,Z1943⟩,⟨(R (R (R Z2890 u118 118) u119 119) u128 128),(R Z7255 u74 74),(R (R (R Z2890 u118 118) u119 119) u128 128),(R (R (R Z2890 u118 118) u119 119) u128 128)⟩,Z3860⟩⟩,⟨⟨⟨Z179,Z4094,Z179,Z179⟩,⟨Z1369,Z4932,Z1369,Z1369⟩,⟨Z2189,(R Z6796 u82 82),Z2189,Z2189⟩,⟨Z3182,(R Z7536 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z400,Z4247,Z400,Z400⟩,⟨(R u96 Z1558 96),Z5213,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,Z6994,Z2348,Z2348⟩,⟨Z3456,Z7748,Z3456,Z3456⟩⟩,⟨⟨(R u13 Z737 13),Z4406,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1799,Z5958,Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z7144,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3708⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4598,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2010,(R Z6514 u118 118),Z2010,Z2010⟩,⟨Z2965,(R Z7309 u82 82),Z2965,Z2965⟩,Z3881⟩⟩,⟨⟨⟨Z262,Z4139,Z262,Z262⟩,⟨(R u32 Z1419 32),Z5060,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,Z6832,Z2228,Z2228⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7590 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z512,Z4294,Z512,Z512⟩,⟨(R u96 Z1603 96),Z5298,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),(R (R Z7039 u74 74) u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3506,Z7784,Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4450,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1845,Z6066,Z1845,Z1845⟩,⟨Z2668,(R Z7185 u74 74),Z2668,Z2668⟩,Z3761⟩,⟨⟨(R u32 Z1203 32),Z4658,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2050 48),Z6578,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3009,Z7346,Z3009,Z3009⟩,Z3983⟩⟩,⟨⟨⟨Z298,Z4175,Z298,Z298⟩,⟨(R u96 Z1458 96),Z5095,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),Z6867,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3337,(R (R Z7618 u83 83) u118 118),Z3337,Z3337⟩⟩,⟨⟨(R Z564 u67 67),Z4335,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1655 96),Z5436,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R Z7082 u82 82) u83 83),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3566⟩,⟨⟨Z990,Z4502,Z990,Z990⟩,⟨Z1867,(R Z6194 u74 74),Z1867,Z1867⟩,⟨Z2754,(R (R (R Z7222 u74 74) u83 83) u118 118),Z2754,Z2754⟩,Z3820⟩,⟨⟨(R u96 Z1242 96),Z4737,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6726 u118 118),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3077,Z7377,Z3077,Z3077⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z4063,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z1317,Z4818,Z1317,Z1317⟩,⟨Z2165,(R Z6765 u82 82),Z2165,Z2165⟩,⟨(R u127 Z3134 127),(R (R Z7517 u82 82) u118 118),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨Z366,Z4222,Z366,Z366⟩,⟨(R u32 Z1530 32),Z5160,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u13 Z2305 13),(R Z6949 u82 82),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3427,Z7720,Z3427,Z3427⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4382,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R Z1760 u97 97),Z5666,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z7123 u118 118),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3656⟩,⟨⟨Z1095,Z4558,Z1095,Z1095⟩,⟨(R u101 Z1954 101),(R Z6378 u82 82),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u113 Z2927 113),(R (R Z7260 u74 74) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3864⟩⟩,⟨⟨⟨Z186,Z4107,Z186,Z186⟩,⟨Z1376,Z4945,Z1376,Z1376⟩,⟨Z2204,(R Z6803 u82 82),Z2204,Z2204⟩,⟨(R (R Z3205 u118 118) u128 128),(R Z7549 u82 82),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨Z405,Z4259,Z405,Z405⟩,⟨Z1570,Z5248,Z1570,Z1570⟩,⟨(R u48 Z2360 48),Z7002,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3467,Z7753,Z3467,Z3467⟩⟩,⟨⟨Z749,Z4414,Z749,Z749⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z5977 u83 83),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2603 113),(R Z7158 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3716⟩,⟨⟨(R u21 Z1160 21),Z4610,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2021,Z6535,Z2021,Z2021⟩,⟨Z2983,(R Z7314 u82 82),Z2983,Z2983⟩,Z3919⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4147,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1430 32),Z5066,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2232,Z6839,Z2232,Z2232⟩,⟨Z3318,(R Z7595 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z531,Z4303,Z531,Z531⟩,⟨(R u127 (R u96 Z1607 96) 127),Z5330,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨Z2401,(R Z7044 u74 74),Z2401,Z2401⟩,⟨Z3519,(R Z7818 u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4459,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1850,Z6106,Z1850,Z1850⟩,⟨Z2673,(R (R Z7205 u74 74) u82 82),Z2673,Z2673⟩,Z3765⟩,⟨⟨(R u32 Z1212 32),Z4678,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),Z6630,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u127 Z3031 127),Z7351,(R u127 Z3031 127),(R u127 Z3031 127)⟩,Z3991⟩⟩,⟨⟨⟨Z309,Z4183,Z309,Z309⟩,⟨(R u21 (R u13 Z1480 13) 21),Z5106,(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,⟨(R u48 Z2255 48),Z6872,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3375,Z7688,Z3375,Z3375⟩⟩,⟨⟨Z574,Z4343,Z574,Z574⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5450,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z7088 u82 82),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3615⟩,⟨⟨Z999,Z4515,Z999,Z999⟩,⟨(R u101 Z1899 101),(R Z6210 u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u63 63),(R Z7239 u74 74),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u63 63),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u63 63)⟩,Z3825⟩,⟨⟨Z1250,Z4755,Z1250,Z1250⟩,⟨Z2116,(R Z6735 u83 83),Z2116,Z2116⟩,⟨Z3082,(R Z7383 u118 118),Z3082,Z3082⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨Z141,Z4071,Z141,Z141⟩,⟨(R (R Z1354 u74 74) u82 82),Z4904,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2176,Z6770,Z2176,Z2176⟩,⟨Z3156,(R Z7524 u82 82),Z3156,Z3156⟩⟩,⟨⟨Z380,Z4231,Z380,Z380⟩,⟨(R u32 Z1534 32),Z5183,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2326 101),(R (R Z6954 u82 82) u118 118),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3436,Z7730,Z3436,Z3436⟩⟩,⟨⟨(R u13 Z680 13),Z4390,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨Z1765,Z5743,Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z7130,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3683⟩,⟨⟨(R u21 Z1102 21),Z4570,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1963,(R Z6410 u83 83),Z1963,Z1963⟩,⟨(R u113 Z2934 113),(R (R Z7273 u74 74) u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3870⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4122,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1402,Z4962,Z1402,Z1402⟩,⟨Z2214,(R Z6809 u83 83),Z2214,Z2214⟩,⟨(R (R Z3210 u118 118) u128 128),(R (R Z7558 u82 82) u118 118),(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4270,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u32 Z1575 32),Z5265,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),Z7008,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3493,(R Z7762 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R Z772 u77 77),Z4427,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1821,Z6005,Z1821,Z1821⟩,⟨Z2645,(R (R Z7174 u74 74) u82 82),Z2645,Z2645⟩,Z3724⟩,⟨⟨(R u55 Z1167 55),Z4626,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2035 48),Z6546,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2989,(R Z7322 u83 83),Z2989,Z2989⟩,Z3943⟩⟩,⟨⟨⟨Z288,Z4155,Z288,Z288⟩,⟨(R u96 Z1444 96),Z5070,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2237,Z6845,Z2237,Z2237⟩,⟨Z3322,(R (R Z7600 u83 83) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z545,Z4318,Z545,Z545⟩,⟨(R u96 Z1644 96),Z5345,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),(R Z7050 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3525,(R Z7824 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4474,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1854,Z6134,Z1854,Z1854⟩,⟨Z2677,(R (R (R Z7210 u74 74) u82 82) u118 118),Z2677,Z2677⟩,Z3773⟩,⟨⟨(R u32 Z1219 32),Z4698,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),Z6670,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u127 Z3038 127),(R Z7357 u118 118),(R u127 Z3038 127),(R u127 Z3038 127)⟩,Z3999⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4195,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u21 (R u13 Z1486 13) 21),Z5120,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨(R u112 Z2269 112),(R Z6896 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3388,Z7694,Z3388,Z3388⟩⟩,⟨⟨Z600,Z4354,Z600,Z600⟩,⟨(R (R Z1735 u2 2) u50 50),Z5492,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2471 48),(R Z7093 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3619⟩,⟨⟨Z1014,Z4523,Z1014,Z1014⟩,⟨(R u101 Z1911 101),(R Z6230 u74 74),(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2840,(R Z7245 u74 74),Z2840,Z2840⟩,Z3849⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4768,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2131 u97 97),(R Z6743 u118 118),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3092,Z7395,Z3092,Z3092⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨Z161,Z4082,Z161,Z161⟩,⟨(R (R Z1358 u74 74) u82 82),Z4916,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R Z2185 u74 74),Z6776,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3175,(R Z7529 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z386,Z4239,Z386,Z386⟩,⟨(R u96 Z1548 96),Z5200,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,(R (R Z6966 u83 83) u118 118),Z2333,Z2333⟩,⟨Z3446,(R Z7736 u118 118),Z3446,Z3446⟩⟩,⟨⟨(R Z723 u74 74),Z4398,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5759,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2515 113),Z7138,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3699⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4579,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u55 Z1996 55),(R Z6446 u83 83),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2946,(R (R Z7284 u74 74) u118 118),Z2946,Z2946⟩,Z3875⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4131,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1412 u83 83),Z4992,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2223,(R Z6815 u83 83),Z2223,Z2223⟩,⟨(R (R u127 (R Z3258 u119 119) 127) u128 128),(R Z7582 u83 83),(R (R u127 (R Z3258 u119 119) 127) u128 128),(R (R u127 (R Z3258 u119 119) 127) u128 128)⟩⟩,⟨⟨Z478,Z4278,Z478,Z478⟩,⟨(R u96 Z1599 96),Z5277,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),(R Z7022 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3500,Z7779,Z3500,Z3500⟩⟩,⟨⟨Z777,Z4438,Z777,Z777⟩,⟨Z1839,Z6038,Z1839,Z1839⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7179 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3756⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4638,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2044 48),Z6566,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2994,(R (R Z7327 u83 83) u118 118),Z2994,Z2994⟩,Z3975⟩⟩,⟨⟨⟨Z294,Z4166,Z294,Z294⟩,⟨(R u96 Z1451 96),Z5083,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2241,Z6853,Z2241,Z2241⟩,⟨Z3327,(R (R Z7613 u83 83) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R Z559 u67 67),Z4327,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1649 96),Z5421,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),Z7058,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3559,Z7831,Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4490,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1860,(R (R Z6182 u74 74) u83 83),Z1860,Z1860⟩,⟨(R u113 (R u101 Z2724 101) 113),(R (R Z7217 u74 74) u83 83),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3800⟩,⟨⟨(R u96 Z1235 96),Z4715,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,(R Z6717 u82 82),Z2083,Z2083⟩,⟨Z3049,Z7363,Z3049,Z3049⟩,Z4010⟩⟩,⟨⟨⟨Z346,Z4203,Z346,Z346⟩,⟨(R (R Z1516 u77 77) u85 85),Z5141,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2279 112),(R Z6907 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3395,(R Z7700 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R Z614 u74 74),Z4362,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1750,Z5588,Z1750,Z1750⟩,⟨(R u112 Z2476 112),(R Z7100 u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3639⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4531,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u101 (R Z1920 u97 97) 101),(R Z6274 u118 118),(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨Z2866,(R Z7250 u74 74),Z2866,Z2866⟩,Z3854⟩,⟨⟨Z1302,Z4779,Z1302,Z1302⟩,⟨Z2136,(R (R Z6751 u74 74) u83 83),Z2136,Z2136⟩,⟨(R Z3099 u128 128),(R (R Z7494 u82 82) u83 83),(R Z3099 u128 128),(R Z3099 u128 128)⟩,Z4042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27918 ok27918)
