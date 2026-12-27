import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s33927 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 7600815246673852039192) (lf 1138823) (lf 1138823)) (node (lf 385063) (lf 7896026217641687826484) (lf 385063) (lf 385063)) (node (lf 122609439694991) (lf 1157554857747251238) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846315731) (lf 1125977980355641358) (lf 16846315731) (lf 16846315731))) (node (node (lf 42884040736783) (lf 8855364980474223640600) (lf 42884040736783) (lf 42884040736783)) (node (lf 855785096552431766) (lf 918844283468480584) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426780905495) (lf 1157552661676752978) (lf 65426780905495) (lf 65426780905495)) (node (lf 138005018534075) (lf 111055640870932) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 13745439023113) (lf 918821193858514974) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325087) (lf 136347898577016) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 1107967979624251400) (lf 6241869901) (lf 6241869901)) (node (lf 3506477) (lf 9224254824853300346902) (lf 3506477) (lf 3506477))) (node (node (lf 1319071) (lf 918828890439909420) (lf 1319071) (lf 1319071)) (node (lf 57729259970569) (lf 141296774037518) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 675616911396077580) (lf 66527500509225) (lf 66527500509225)) (node (lf 131954482593904) (lf 8560199085085080240196) (lf 131954482593904) (lf 131954482593904)))) (node (node (node (lf 13355835527) (lf 7379481339386699038744) (lf 13355835527) (lf 13355835527)) (node (lf 3288702993) (lf 837769594705231926) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 115457378631730) (lf 1728595) (lf 1728595)) (node (lf 1117027414004367540) (lf 1044913185855258638) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7600842271574581174410) (lf 6715326497336932417564) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639145) (lf 1117002667207360584) (lf 12416639145) (lf 12416639145)) (node (lf 9076770979996205891734) (lf 1157562559697469558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523833463) (lf 945864778902454292) (lf 8523833463) (lf 8523833463))) (node (node (lf 12550643859) (lf 7379508369780556333096) (lf 12550643859) (lf 12550643859)) (node (lf 1515697) (lf 141298384551944) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 127550328553480) (lf 6376087639) (lf 6376087639)) (node (lf 3539273) (lf 9076743922658138800150) (lf 3539273) (lf 3539273))) (node (node (lf 3624255527) (lf 7600878309163263246382) (lf 3624255527) (lf 3624255527)) (node (lf 5235114059) (lf 1157562552718147598) (lf 5235114059) (lf 5235114059)) (node (lf 15906726091) (lf 7748308127873434304524) (lf 15906726091) (lf 15906726091)) (node (lf 7600878292670588829712) (lf 8707773038774536716358) (lf 7600878292670588829712) (lf 7600878292670588829712)))) (node (node (node (lf 1155211) (lf 9150395792063801491480) (lf 1155211) (lf 1155211)) (node (lf 3624304691) (lf 963870384271835190) (lf 3624304691) (lf 3624304691)) (node (lf 8929206032956583854226) (lf 945863682545041476) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1117028513516011702) (lf 9076707889463073259534) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 96767761850508) (lf 918820094212669468) (lf 96767761850508) (lf 96767761850508)) (node (lf 16845873339) (lf 8855401038958056620110) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 747675606019325960) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 1099005860212703252) (lf 3416479) (lf 3416479))) (node (node (lf 981886983818330250) (lf 900812292907139112) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 954875284611965122) (lf 141303619682312) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 761945) (lf 1062958370958917640) (lf 761945) (lf 761945)) (node (lf 3408241) (lf 9076707902657212792870) (lf 3408241) (lf 3408241))) (node (node (lf 57727112241161) (lf 7600959373956556062766) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 135250735710228) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957302051020) (lf 1062926485121548300) (lf 131957302051020) (lf 131957302051020)) (node (lf 79173293932560) (lf 9003056058540317540434) (lf 79173293932560) (lf 79173293932560)))) (node (node (node (lf 112711552835723) (lf 837753101896597528) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772796951) (lf 927843786276061242) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771141) (lf 1098987171535028294) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554777) (lf 1062931982679457812) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 387339256781275159) (lf 7600842271570151194654) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 12685058221) (lf 8855419057754612645974) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 111055640625160) (lf 138003542139091) (lf 138003542139091)) (node (lf 3375389) (lf 9224119716864478986262) (lf 3375389) (lf 3375389))) (node (node (lf 52228882882575) (lf 1116985075021316136) (lf 52228882882575) (lf 52228882882575)) (node (lf 118210990497927) (lf 1157533965281181708) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 1126027458379579400) (lf 1892547) (lf 1892547)) (node (lf 3539325) (lf 1044943972181000242) (lf 3539325) (lf 3539325))) (node (node (lf 475182) (lf 8043735274921919152174) (lf 475182) (lf 475182)) (node (lf 130306960629901) (lf 1157554856673509398) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584161873) (lf 9002920912068589207564) (lf 7584161873) (lf 7584161873)) (lf 6862900447727854010392)))) (node (node (node (node (lf 1597579) (lf 8855193843688383250456) (lf 1597579) (lf 1597579)) (node (lf 4228243471) (lf 900818889976905780) (lf 4228243471) (lf 4228243471)) (node (lf 113813011087502) (lf 1157562554328760358) (lf 113813011087502) (lf 113813011087502)) (node (lf 68727597867061) (lf 7453160223793056235534) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96217938927759) (lf 7896161310237346398232) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653869361651826838) (lf 927851482857455688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 1157562557281550418) (lf 122609976631495) (lf 122609976631495)) (node (lf 138004951417018) (lf 134148203626516) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 84628054252200188107210772) (lf 8855419026968287068190) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516145) (lf 141303082745889) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 891803990382395400) (lf 8389369941) (lf 8389369941)) (node (lf 3359031) (lf 8707754997987748134934) (lf 3359031) (lf 3359031))) (node (node (lf 12148121769) (lf 954857687458938924) (lf 12148121769) (lf 12148121769)) (node (lf 99135754527527676485861384) (lf 1157533965415399438) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 65977744687144) (lf 891789696731086860) (lf 65977744687144) (lf 65977744687144)) (node (lf 7600743184681767469072) (lf 9224281871739832057924) (lf 7600743184681767469072) (lf 7600743184681767469072)))) (node (node (node (lf 891803995751956615) (lf 7895990173451506008088) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 7583703057) (lf 900819989488533558) (lf 7583703057) (lf 7583703057)) (node (lf 6040485971) (lf 141303082745906) (lf 6040485971) (lf 6040485971)) (node (lf 69827109511255) (lf 7305793436785970806798) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9346855575561) (lf 7527046286976412385308) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622745) (lf 954875279510765644) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 747674506507681800) (lf 5973401685) (lf 5973401685)) (node (lf 8523833407) (lf 1126008766681628692) (lf 8523833407) (lf 8523833407))) (node (node (lf 14698373277) (lf 819747499614322728) (lf 14698373277) (lf 14698373277)) (node (lf 2105521) (lf 107762944606216) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 137447141163016) (lf 8523604055) (lf 8523604055)) (node (lf 3391829) (lf 891803990382493734) (lf 3391829) (lf 3391829))) (node (node (lf 100616656707719) (lf 8855256906177794457646) (lf 100616656707719) (lf 100616656707719)) (node (lf 129206509478091) (lf 10804936724) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930637) (lf 9224047653772882788364) (lf 68727060930637) (lf 68727060930637)) (node (lf 837748703984304144) (lf 9003056051943247773766) (lf 837748703984304144) (lf 837748703984304144)))) (node (node (node (lf 1663115) (lf 7600878297068635340824) (lf 1663115) (lf 1663115)) (node (lf 31339638579221) (lf 1080963974583681078) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369429) (lf 1157554859760517188) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 9076743918260092289038) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 963856090620674076) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124085) (lf 981897976786665550) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 909805195020582920) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 1108015258624950292) (lf 3547567) (lf 3547567))) (node (node (lf 10478020867438799912972) (lf 954855488435683368) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 116561924366530) (lf 639588115115261964) (lf 116561924366530) (lf 116561924366530)) (node (lf 1827037) (lf 945866977925742600) (lf 1827037) (lf 1827037)) (node (lf 3539313) (lf 8707908129171172032550) (lf 3539313) (lf 3539313))) (node (node (lf 10920940896786848227336) (lf 900815591442022446) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 59928551661581) (lf 1157516373765963798) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957301805228) (lf 7453367388276404027404) (lf 131957301805228) (lf 131957301805228)) (node (lf 6641530511643681980440) (lf 9224480037820018114642) (lf 6641530511643681980440) (lf 6641530511643681980440)))) (node (node (node (lf 112711552966797) (lf 7896107267041817853976) (lf 112711552966797) (lf 112711552966797)) (node (lf 65425170161715) (lf 9150548933142830039098) (lf 65425170161715) (lf 65425170161715)) (node (lf 1098999269854716114) (lf 1126008769299300422) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445854497302812360920) (lf 91262820859924) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 118208171548823) (lf 6863008537417445982238) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341815) (lf 1117010363654537302) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356819) (lf 134148203380744) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490077) (lf 945838390623223830) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614550765582) (lf 8855220876281263800364) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 127008023044231) (lf 1157554856002420748) (lf 127008023044231) (lf 127008023044231)) (node (lf 133056612319426) (lf 1108019656671526920) (lf 133056612319426) (lf 133056612319426)) (node (lf 3441023) (lf 1044946171204288562) (lf 3441023) (lf 3441023))) (node (node (lf 7315234829) (lf 954858786970566702) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472097415308) (lf 1157562553255018518) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 111225898279994892218925104) (lf 9076842996352382992396) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 7895918115857467949080)))) (node (node (node (node (lf 172041) (lf 6420241640352802766872) (lf 172041) (lf 172041)) (node (lf 104465417232550) (lf 963869284760207412) (lf 104465417232550) (lf 104465417232550)) (node (lf 5436465225) (lf 141300398063666) (lf 5436465225) (lf 5436465225)) (node (lf 68177774944308) (lf 9224047654872394416142) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 113810124955787) (lf 963853891463200792) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655833) (lf 963880279742267464) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 1157560359734657128) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732084845) (lf 909834881834975252) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 118757994471574) (lf 86869875327006) (lf 118757994471574) (lf 118757994471574)) (node (lf 1564857) (lf 141296639508488) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 1062940778772611080) (lf 8389369885) (lf 8389369885)) (node (lf 3408193) (lf 7748542320551616135190) (lf 3408193) (lf 3408193))) (node (node (lf 1474728) (lf 9150666019036560490540) (lf 1474728) (lf 1474728)) (node (lf 1044953874296258756) (lf 1157540562485264398) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789159081) (lf 1062926485121302540) (lf 132506789159081) (lf 132506789159081)) (node (lf 756683910691487760) (lf 8707908145663846449220) (lf 756683910691487760) (lf 756683910691487760)))) (node (node (node (lf 2751668233) (lf 783709906502271000) (lf 2751668233) (lf 2751668233)) (node (lf 16174686383) (lf 7896134305132256542774) (lf 16174686383) (lf 16174686383)) (node (lf 118211795902611) (lf 141303753916466) (lf 118211795902611) (lf 118211795902611)) (node (lf 69277286588502) (lf 8707745986390446866446) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 82208726765350394861289480) (lf 7822230220953321111580) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622809) (lf 8855419052257054507084) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 909804095508938760) (lf 8120901717) (lf 8120901717)) (node (lf 2105473) (lf 1098989367538040852) (lf 2105473) (lf 2105473))) (node (node (lf 14698143883) (lf 837761898123837480) (lf 14698143883) (lf 14698143883)) (node (lf 1630403) (lf 141300532297736) (lf 1630403) (lf 1630403)) (node (lf 14967070935) (lf 1044942872669356040) (lf 14967070935) (lf 14967070935)) (node (lf 3490139) (lf 7305793449980110340134) (lf 3490139) (lf 3490139))) (node (node (lf 127005875364007) (lf 7527109347266800336942) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 108862456250388) (lf 129207314800843) (lf 129207314800843)) (node (lf 68177238007884) (lf 7748380185467472363532) (lf 68177238007884) (lf 68177238007884)) (node (lf 7896134284241535614992) (lf 9224434995226674561094) (lf 7896134284241535614992) (lf 7896134284241535614992)))) (node (node (node (lf 24740957921293) (lf 8855256894083166552088) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363716799950966136882) (lf 8043681238323460374586) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 46734814781461) (lf 909835987185123398) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440295513) (lf 9076861011850404134926) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 46732801187861) (lf 1080949680798302236) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 1080977168723214414) (lf 4094074909) (lf 4094074909)) (node (lf 51133398278219) (lf 1098956382188716040) (lf 51133398278219) (lf 51133398278219)) (node (lf 3457297) (lf 747680004871340054) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736230924) (lf 8855419032465845207080) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47284235075655) (lf 141296639574028) (lf 47284235075655) (lf 47284235075655)) (node (lf 1810649) (lf 1107996566926999560) (lf 1810649) (lf 1810649)) (node (lf 3449251) (lf 909834881834975282) (lf 3449251) (lf 3449251))) (node (node (lf 128105521160359) (lf 918829989951537198) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871749) (lf 891801246972297238) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523472943) (lf 9076680866765797359628) (lf 8523472943) (lf 8523472943)) (lf 7600761203478323494936))) (node (node (node (lf 918828892453707914) (lf 900803496679899160) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65425170161687) (lf 981886981804605498) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426915254355) (lf 1044946175029739594) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056315) (lf 945847186716147732) (lf 2056315) (lf 2056315))) (node (node (lf 118208171532423) (lf 819742001921966110) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309039) (lf 1080983765658763354) (lf 4228309039) (lf 4228309039)) (node (lf 16846151899) (lf 82466727706632) (lf 16846151899) (lf 16846151899)) (node (lf 3408169) (lf 1125982378402398230) (lf 3408169) (lf 3408169))) (node (node (lf 14966579343) (lf 819749698637578284) (lf 14966579343) (lf 14966579343)) (node (lf 8486466154191170060422) (lf 1157562552583929868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 6124958620587021942796) (lf 16577781959) (lf 16577781959)) (node (lf 878297595049787416) (lf 1108013059601662002) (lf 878297595049787416) (lf 878297595049787416))) (node (node (lf 12684992653) (lf 981880384600621102) (lf 12684992653) (lf 12684992653)) (node (lf 5302214727) (lf 1157532867514368038) (lf 5302214727) (lf 5302214727)) (node (lf 140753663525040) (lf 882783596853755918) (lf 140753663525040) (lf 140753663525040)) (lf 711652312329994264)))) (node (node (node (node (lf 565269) (lf 774702707247513624) (lf 565269) (lf 565269)) (node (lf 104465350049934) (lf 1116991672091082804) (lf 104465350049934) (lf 104465350049934)) (node (lf 5436448785) (lf 111061479538738) (lf 5436448785) (lf 5436448785)) (node (lf 134706483601589) (lf 9002758783581515202574) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 113811198828687) (lf 1080947481909264408) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825541145) (lf 981894678385999944) (lf 3825541145) (lf 3825541145)) (node (lf 135804116066455) (lf 1157562559026380908) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732019261) (lf 1098986069003108372) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10671595667) (lf 7895990182247599030312) (lf 10671595667) (lf 10671595667)) (node (lf 1548473) (lf 17247141896) (lf 1548473) (lf 1548473)) (node (lf 14832804045) (lf 107756703334408) (lf 14832804045) (lf 14832804045)) (node (lf 3522881) (lf 9076707893861119770646) (lf 3522881) (lf 3522881))) (node (node (lf 29689901285415) (lf 94566456721452) (lf 29689901285415) (lf 29689901285415)) (node (lf 127557845983428) (lf 1157554856136638478) (lf 127557845983428) (lf 127557845983428)) (node (lf 1080992019110232232) (lf 6124994649384040972300) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 7600842263873569800208) (lf 9076861041537218084932) (lf 7600842263873569800208) (lf 7600842263873569800208)))) (node (node (node (lf 40133852274697) (lf 7600869289869380583448) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653521) (lf 8855392018564662329398) (lf 11879653521) (lf 11879653521)) (node (lf 133605092909203) (lf 891820487016497220) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775308983) (lf 8707754993589701623822) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 97316511015053) (lf 837755300919853084) (lf 97316511015053) (lf 97316511015053)) (node (lf 67624193450035) (lf 1080976069211586636) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901657) (lf 1107962482066030600) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 1062964968028782612) (lf 1056881) (lf 1056881))) (node (node (lf 837756402579685514) (lf 7896107275837910876200) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 46734412161093) (lf 127554154201096) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 1126007667169984520) (lf 14967038111) (lf 14967038111)) (node (lf 3473761) (lf 7748524314949199642662) (lf 3473761) (lf 3473761))) (node (node (lf 1035923583082487942) (lf 8855274920576303972398) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8634058123378647646346) (lf 141301337702420) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507057873101) (lf 882782497342373900) (lf 132507057873101) (lf 132507057873101)) (node (lf 9150666003643397701648) (lf 9076743951245441122378) (lf 9150666003643397701648) (lf 9150666003643397701648)))) (node (node (node (lf 95117487743115) (lf 7379535382582227583000) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443220149) (lf 918836587021303866) (lf 16443220149) (lf 16443220149)) (node (lf 102762974726248130400518164) (lf 1044943976006484038) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950812216) (lf 882787994900283412) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47830836387863) (lf 6862945487022662680606) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 1080980467258097748) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694859) (lf 91262015406088) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408153) (lf 7748380190965030502422) (lf 3408153) (lf 3408153))) (node (node (lf 121508719730829) (lf 9150666016837537234984) (lf 121508719730829) (lf 121508719730829)) (node (lf 118211393167559) (lf 141296639819788) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 1108000964973576200) (lf 1777825) (lf 1777825)) (node (lf 3391869) (lf 1098986069003108402) (lf 3391869) (lf 3391869))) (node (node (lf 3959808045) (lf 8855364992568851546158) (lf 3959808045) (lf 3959808045)) (node (lf 130305886871693) (lf 945838390623084566) (lf 130305886871693) (lf 130305886871693)) (node (lf 8456355886) (lf 8707754992490189996044) (lf 8456355886) (lf 8456355886)) (lf 6346391613663047041048))) (node (node (node (lf 43432789811215) (lf 918817895323631640) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669479) (lf 1116994970491748410) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 1157559258209747018) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243499579) (lf 1107976775717404692) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7895918115861830975622) (lf 7600959365160463040542) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341871) (lf 119855224160346) (lf 8523341871) (lf 8523341871)) (node (lf 16846119115) (lf 945838390622994440) (lf 16846119115) (lf 16846119115)) (node (lf 3375405) (lf 8560172038198548529174) (lf 3375405) (lf 3375405))) (node (node (lf 270367) (lf 900814491930394668) (lf 270367) (lf 270367)) (node (lf 40136939708425) (lf 1157507577135939598) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 7453124193896525578252) (lf 1908841) (lf 1908841)) (node (lf 927851487487967304) (lf 8707755023276515573828) (lf 927851487487967304) (lf 927851487487967304))) (node (node (lf 1433647) (lf 1080959576537169966) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 909818394999078950) (lf 6375989319) (lf 6375989319)) (node (lf 16846332147) (lf 1044913185855012878) (lf 16846332147) (lf 16846332147)) (lf 6715371531134182948888))))) (node (node (node (node (node (lf 1204359) (lf 7822176175558769311768) (lf 1204359) (lf 1204359)) (node (lf 516143) (lf 819754096684089396) (lf 516143) (lf 516143)) (node (lf 122609439662223) (lf 1098969576328445985) (lf 122609439662223) (lf 122609439662223)) (node (lf 1126035163149394130) (lf 675618012786769934) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 87420906365063) (lf 9150512885654113337368) (lf 87420906365063) (lf 87420906365063)) (node (lf 1107989974287311014) (lf 918844283602698312) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441748167) (lf 1157554860700041298) (lf 119311441748167) (lf 119311441748167)) (node (lf 138004481663163) (lf 115454224252948) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 31337759301653) (lf 7896134291938117009438) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292335) (lf 141300398063649) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 1125982378402168840) (lf 8389369947) (lf 8389369947)) (node (lf 3375413) (lf 7453376400973216923670) (lf 3375413) (lf 3375413))) (node (node (lf 1319069) (lf 7896134299634698403884) (lf 1319069) (lf 1319069)) (node (lf 57729796874249) (lf 882794047180668942) (lf 57729796874249) (lf 57729796874249)) (node (lf 65978214719560) (lf 747674506507747340) (lf 65978214719560) (lf 65978214719560)) (node (lf 136352529088632) (lf 8707773037675025088580) (lf 136352529088632) (lf 136352529088632)))) (node (node (node (lf 11208417415) (lf 7527055291976643887128) (lf 11208417415) (lf 11208417415)) (node (lf 7583703085) (lf 7896107283534492270646) (lf 7583703085) (lf 7583703085)) (node (lf 50033618231379) (lf 141301337702450) (lf 50033618231379) (lf 50033618231379)) (node (lf 134706416484532) (lf 1062927584633176078) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 7600842271574581174406) (lf 7895918118056491204636) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639129) (lf 109959619510344) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061472918) (lf 639588113840177160) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243728991) (lf 1044943972181000212) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 14698127507) (lf 7379517376979811090472) (lf 14698127507) (lf 14698127507)) (node (lf 1515681) (lf 10804936712) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 129749620244488) (lf 6376087631) (lf 6376087631)) (node (lf 3391821) (lf 9224317875248083648534) (lf 3391821) (lf 3391821))) (node (node (lf 100617059377319) (lf 7822239238048180518958) (lf 100617059377319) (lf 100617059377319)) (node (lf 6040420427) (lf 141297310679060) (lf 6040420427) (lf 6040420427)) (node (lf 16846250187) (lf 8559964867118130970636) (lf 16846250187) (lf 16846250187)) (node (lf 7896026197850478526480) (lf 9002920943954426413126) (lf 7896026197850478526480) (lf 7896026197850478526480)))) (node (node (node (lf 13624254603) (lf 6863008534118911098904) (lf 13624254603) (lf 13624254603)) (node (lf 3892740147) (lf 8855419040162426601526) (lf 3892740147) (lf 3892740147)) (node (lf 8929206034056095482002) (lf 1157540566109143108) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 9224281842053018107918) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237139) (lf 918820094346887196) (lf 1237139) (lf 1237139)) (node (lf 16845889723) (lf 9150548944137946316878) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 78068681129992) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 1108013059601661972) (lf 3449251) (lf 3449251))) (node (node (lf 981886983952547978) (lf 918826691416653864) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 954875284611965122) (lf 135250735710216) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 761937) (lf 1098987168514752520) (lf 761937) (lf 761937)) (node (lf 3441009) (lf 8560235097389424853030) (lf 3441009) (lf 3441009))) (node (node (lf 57728185999369) (lf 7822320302841473335342) (lf 57728185999369) (lf 57728185999369)) (node (lf 42336231399437) (lf 141303753916436) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957302050988) (lf 1098955282677383180) (lf 131957302050988) (lf 131957302050988)) (node (lf 5829873772398985314328) (lf 9076843034835289964626) (lf 5829873772398985314328) (lf 5829873772398985314328)))) (node (node (node (lf 95118293082253) (lf 837753102030815256) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424767508503) (lf 8855392020763685584954) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206597) (lf 1157559257941311558) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554745) (lf 1098960780235292692) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 47282624069655) (lf 8855220868584682405918) (lf 47282624069655) (lf 47282624069655)) (node (lf 12685058205) (lf 9150666042126304673878) (lf 12685058205) (lf 12685058205)) (node (lf 14832853203) (lf 115454224007176) (lf 14832853203) (lf 14832853203)) (node (lf 3391773) (lf 882787994900512790) (lf 3391773) (lf 3391773))) (node (node (lf 10551960966121102950414) (lf 92367433465896) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 127007083520135) (lf 1157536164304470028) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990891) (lf 1099008059235991560) (lf 1990891) (lf 1990891)) (node (lf 3359103) (lf 1062958370958917682) (lf 3359103) (lf 3359103))) (node (node (lf 1417261) (lf 8855392014166615818286) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 1157559254720086038) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584161841) (lf 9076707888363561631756) (lf 7584161841) (lf 7584161841)) (lf 7379409281792660979736)))) (node (node (node (node (lf 1597587) (lf 9150341748868272947224) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 918833288486420532) (lf 97318524477583) (lf 97318524477583)) (node (lf 122059683872910) (lf 107756703334433) (lf 122059683872910) (lf 122059683872910)) (node (lf 66528305913909) (lf 7748308128972945932302) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113810124972175) (lf 954846692342661144) (lf 113810124972175) (lf 113810124972175)) (node (lf 1107989974220062870) (lf 8043744296414825070664) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804653068499) (lf 1157554862176436328) (lf 135804653068499) (lf 135804653068499)) (node (lf 138004414546106) (lf 135247849472020) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 84628054252200188107210760) (lf 9150666011339979096094) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499761) (lf 141303753916449) (lf 499761) (lf 499761)) (node (lf 6241820701) (lf 909818389160312840) (lf 6241820701) (lf 6241820701)) (node (lf 3506487) (lf 9002902903167637831702) (lf 3506487) (lf 3506487))) (node (node (lf 12081004712) (lf 963864886713696300) (lf 12081004712) (lf 12081004712)) (node (lf 119310502125765) (lf 909815644944941070) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789404873) (lf 909804095509004300) (lf 132506789404873) (lf 132506789404873)) (node (lf 684626316653428752) (lf 8560235113882099269700) (lf 684626316653428752) (lf 684626316653428752)))) (node (node (node (lf 1677860873) (lf 8043564126041450856472) (lf 1677860873) (lf 1677860873)) (node (lf 11879702701) (lf 8855355989767643299894) (lf 11879702701) (lf 11879702701)) (node (lf 6040502355) (lf 134151224066098) (lf 6040502355) (lf 6040502355)) (node (lf 69827109511223) (lf 7453367389375915655182) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 26939175854089) (lf 774704906270769180) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622837) (lf 954875279644983372) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 76969169485832) (lf 8120901719) (lf 8120901719)) (node (lf 8523800671) (lf 945866977925742612) (lf 8523800671) (lf 8523800671))) (node (node (lf 12550660243) (lf 7896044225443127574568) (lf 12550660243) (lf 12550660243)) (node (lf 2105505) (lf 107760797122568) (lf 2105505) (lf 2105505)) (node (lf 8523604047) (lf 891820483057057800) (lf 8523604047) (lf 8523604047)) (node (lf 3424597) (lf 909818389160411174) (lf 3424597) (lf 3424597))) (node (node (lf 127005875314855) (lf 9150404811357684154414) (lf 127005875314855) (lf 127005875314855)) (node (lf 113813212455051) (lf 17247387668) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930605) (lf 747674507313201164) (lf 68727060930605) (lf 68727060930605)) (node (lf 7600959357463881646096) (lf 9076843028238220197958) (lf 7600959357463881646096) (lf 7600959357463881646096)))) (node (node (node (lf 1155085) (lf 7822239225953552613400) (lf 1155085) (lf 1155085)) (node (lf 33538661834773) (lf 1116992771468492854) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995625029) (lf 1157559257807093828) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 9224317870850037137422) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190542357) (lf 8855419025868775440412) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124077) (lf 981897976920883278) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 945833992576417800) (lf 14564270233) (lf 14564270233)) (node (lf 3383707) (lf 1126029657402867732) (lf 3383707) (lf 3383707))) (node (node (lf 10478164982626875768844) (lf 8855401018067335692328) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1630279) (lf 1157503178955145228) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 1044946171204288520) (lf 1827033) (lf 1827033)) (node (lf 3375481) (lf 9003056034351061729318) (lf 3375481) (lf 3375481))) (node (node (lf 11879653543) (lf 7896125293534955274286) (lf 11879653543) (lf 11879653543)) (node (lf 100344237589254090412032012) (lf 88520752775190) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523751503) (lf 7748515293456293724172) (lf 8523751503) (lf 8523751503)) (lf 6715317487938654404632))) (node (node (node (lf 774704907479523466) (lf 8043681219631762702360) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 30239992635415) (lf 963872583160873018) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269854716100) (lf 1157562556476244038) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445854497302812229816) (lf 882796790993436692) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100615985488019) (lf 7600878300367170224158) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341807) (lf 1117010363788755030) (lf 4228341807) (lf 4228341807)) (node (lf 14967070931) (lf 135247849226248) (lf 14967070931) (lf 14967070931)) (node (lf 3359007) (lf 1044917583901769750) (lf 3359007) (lf 3359007))) (node (node (lf 10671546511) (lf 783720901484331052) (lf 10671546511) (lf 10671546511)) (node (lf 8486466157489772093634) (lf 1157559254048997388) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577798375) (lf 1126034055449444360) (lf 16577798375) (lf 16577798375)) (node (lf 3506559) (lf 1098989367538040882) (lf 3506559) (lf 3506559))) (node (node (lf 11068532865974057410572) (lf 8855401021365870575662) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1695823) (lf 141298384650278) (lf 1695823) (lf 1695823)) (node (lf 132507057856689) (lf 675618010907705358) (lf 132507057856689) (lf 132507057856689)) (lf 8043492068447412797464)))) (node (node (node (node (lf 565257) (lf 7379472332187444281368) (lf 565257) (lf 565257)) (node (lf 96768768655502) (lf 8855419039062914973748) (lf 96768768655502) (lf 96768768655502)) (node (lf 5436465169) (lf 108856349179937) (lf 5436465169) (lf 5436465169)) (node (lf 65978550091828) (lf 7231871352502177021966) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 96217938911367) (lf 963853891597418520) (lf 96217938911367) (lf 96217938911367)) (node (lf 8120639543) (lf 963880279876485192) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164759) (lf 1157562558757945448) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084829) (lf 945863679390810132) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 972878685320454294) (lf 6862972514117985091624) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564849) (lf 88520215609352) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 1098969576328445960) (lf 14832853205) (lf 14832853205)) (node (lf 3440961) (lf 8560199059796312801302) (lf 3440961) (lf 3440961))) (node (node (lf 1474732) (lf 1080958477025542188) (lf 1474732) (lf 1474732)) (node (lf 118760746303684) (lf 1044923633766301710) (lf 118760746303684) (lf 118760746303684)) (node (lf 136904835670185) (lf 1098955282677137420) (lf 136904835670185) (lf 136904835670185)) (node (lf 7527046280379342618640) (lf 9003056050843736145988) (lf 7527046280379342618640) (lf 7527046280379342618640)))) (node (node (node (lf 4899151881) (lf 6715425574329711493144) (lf 4899151881) (lf 4899151881)) (node (lf 11879686313) (lf 8855364996966898057270) (lf 11879686313) (lf 11879686313)) (node (lf 133605361361107) (lf 141304022384690) (lf 133605361361107) (lf 133605361361107)) (node (lf 69277286588470) (lf 9076680867865308987406) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 82209907429036952849072140) (lf 810733703155580956) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 981896877409255500) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 945832893064773640) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 1107996566926999572) (lf 1056895) (lf 1056895))) (node (node (lf 14698373279) (lf 7527172394363048755240) (lf 14698373279) (lf 14698373279)) (node (lf 1663171) (lf 111061479538696) (lf 1663171) (lf 1663171)) (node (lf 14967070927) (lf 1062957271447273480) (lf 14967070927) (lf 14967070927)) (node (lf 3375457) (lf 7748515307749944885286) (lf 3375457) (lf 3375457))) (node (node (lf 127005338427527) (lf 7600896323561772761134) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058124478226456770) (lf 141300532297748) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68177238007852) (lf 8560036924712169029644) (lf 68177238007852) (lf 68177238007852)) (node (lf 9150512881256066826256) (lf 9224471024023693590598) (lf 9150512881256066826256) (lf 9150512881256066826256)))) (node (node (node (lf 42333143965709) (lf 9150404799263056248856) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363716799950764785684) (lf 900822188511789114) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 64327135158293) (lf 1157536168196784198) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440295481) (lf 9224480000436622770190) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5704687637) (lf 1080949680932519964) (lf 5704687637) (lf 5704687637)) (node (lf 8389107765) (lf 1117005965742243918) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978123) (lf 1107963581577674760) (lf 67626206978123) (lf 67626206978123)) (node (lf 3490065) (lf 7231871356900223533078) (lf 3490065) (lf 3490065))) (node (node (lf 12684861581) (lf 9150566937645734903848) (lf 12684861581) (lf 12684861581)) (node (lf 5235081287) (lf 1157507577001721868) (lf 5235081287) (lf 5235081287)) (node (lf 2105565) (lf 1044950569250865160) (lf 2105565) (lf 2105565)) (node (lf 3473785) (lf 945863679390810162) (lf 3473785) (lf 3473785))) (node (node (lf 15637815465) (lf 7822347324439237607470) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 1157533965952270358) (lf 112713566560397) (lf 112713566560397)) (node (lf 8456634446) (lf 9224254819355742208012) (lf 8456634446) (lf 8456634446)) (lf 7895909108658213191704))) (node (node (node (lf 918828892453732493) (lf 900803496814116888) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65424633159703) (lf 9150666026733141884986) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587159) (lf 1157552661139882058) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827377979483) (lf 1044926379994693652) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118209782210711) (lf 819742002056183838) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 1080983765792981082) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855819) (lf 882787994900283400) (lf 138003407855819) (lf 138003407855819)) (node (lf 3424553) (lf 7305793441184017317910) (lf 3424553) (lf 3424553))) (node (node (lf 14966841503) (lf 8043618180232095678508) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489704943750) (lf 88520215658510) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 639588116256112652) (lf 16577781927) (lf 16577781927)) (node (lf 900827138058944536) (lf 7453376426261984362564) (lf 900827138058944536) (lf 900827138058944536))) (node (node (lf 15906349229) (lf 981880384734838830) (lf 15906349229) (lf 15906349229)) (node (lf 43435743043599) (lf 891803990382395425) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663492272) (lf 891790796242714638) (lf 140753663492272) (lf 140753663492272)) (lf 711652312464211992)))) (node (node (node (node (lf 1170973287853948936) (lf 6641611576436974796824) (lf 1170973287853948936) (lf 1170973287853948936)) (node (lf 3288719405) (lf 98964503232564) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 141300800766002) (lf 7583965257) (lf 7583965257)) (node (lf 136905641074869) (lf 882783596854001678) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6420178585566483398790) (lf 1116976278794076184) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639529) (lf 1080973870054113352) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 1157560360539963508) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 1107993268392067092) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10671595659) (lf 8855220874082240544808) (lf 10671595659) (lf 10671595659)) (node (lf 1548465) (lf 88520752545800) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 108856349179912) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 9224281846451064619030) (lf 3547567) (lf 3547567))) (node (node (lf 29689901285415) (lf 8855247898978539700270) (lf 29689901285415) (lf 29689901285415)) (node (lf 1663051) (lf 1157559254183215118) (lf 1663051) (lf 1663051)) (node (lf 1117020816129196200) (lf 675616913275142156) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 7822203192758487072784) (lf 9224434994127162933316) (lf 7822203192758487072784) (lf 7822203192758487072784)))) (node (node (node (lf 40134926016521) (lf 7822230218754297856024) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686377) (lf 954863185017077814) (lf 16174686377) (lf 16174686377)) (node (lf 8929206034056162730178) (lf 1157533969039278148) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 135805995245751) (lf 9224263827654508593166) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 87970662170764) (lf 837755301054070812) (lf 87970662170764) (lf 87970662170764)) (node (lf 8254906427) (lf 1117004866096398412) (lf 8254906427) (lf 8254906427)) (node (lf 14564384981) (lf 1125976880843948040) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 1098993765584617492) (lf 2105593) (lf 2105593))) (node (node (lf 981871590655541386) (lf 8043681228427855724584) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 5704851525) (lf 141302814277640) (lf 5704851525) (lf 5704851525)) (node (lf 14966972575) (lf 909835981346619400) (lf 14966972575) (lf 14966972575)) (node (lf 3490145) (lf 8560181054193896308774) (lf 3490145) (lf 3490145))) (node (node (lf 1035927981128999046) (lf 9150422825756193669166) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8634058124478159274122) (lf 141302814277652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057873069) (lf 891789696731332620) (lf 132507057873069) (lf 132507057873069)) (node (lf 1080943083862753296) (lf 9076843030437243453514) (lf 1080943083862753296) (lf 1080943083862753296)))) (node (node (node (lf 112709673787531) (lf 7600896311467144855576) (lf 112709673787531) (lf 112709673787531)) (node (lf 134153036562613) (lf 8043708259921224646714) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311307530437) (lf 1157552660871446598) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445145505848) (lf 891795194289242132) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47832447000599) (lf 7379454321087469649950) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 1117009264142909524) (lf 12685107381) (lf 12685107381)) (node (lf 12765696389844770185298) (lf 3355607048) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3424537) (lf 8560036930209727168534) (lf 3424537) (lf 3424537))) (node (node (lf 990895282853224588) (lf 1080956277868068904) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 127007486189767) (lf 882794047046451212) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153043565163249824) (lf 1126015363751493640) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3416479) (lf 1107993268392067122) (lf 3416479) (lf 3416479))) (node (node (lf 3892690988) (lf 9150512897748741242926) (lf 3892690988) (lf 3892690988)) (node (lf 130306960629957) (lf 1157540563022135318) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194665) (lf 9076689873965052117004) (lf 7584194665) (lf 7584194665)) (lf 6420178589958019465240))) (node (node (node (lf 43433863553039) (lf 7822347312344609701912) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015642742935) (lf 1116994970625966138) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 1107996569813041226) (lf 47834326425623) (lf 47834326425623)) (node (lf 69277555056698) (lf 1125991174495322132) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 7896026202252887867526) (lf 8855337962174994251806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341855) (lf 1117024657305698416) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675210) (lf 1044917583901540360) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391789) (lf 8707745990788493377558) (lf 3391789) (lf 3391789))) (node (node (lf 270365) (lf 7600977387255553949740) (lf 270365) (lf 270365)) (node (lf 57729796874311) (lf 747686058359308302) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 7748272099076415275020) (lf 66528037642313) (lf 66528037642313)) (node (lf 1080973874818842696) (lf 9076689904751377694788) (lf 1080973874818842696) (lf 1080973874818842696))) (node (node (lf 401455) (lf 1116988373421981742) (lf 401455) (lf 401455)) (node (lf 5302181903) (lf 1157536166049300518) (lf 5302181903) (lf 5302181903)) (node (lf 16443662547) (lf 1062927584632930318) (lf 16443662547) (lf 16443662547)) (lf 6862945483724127797272))))) (node (node (node (node (node (lf 1597575) (lf 7895963151853741735960) (lf 1597575) (lf 1597575)) (node (lf 385039) (lf 9150422829054728552500) (lf 385039) (lf 385039)) (node (lf 122059683872966) (lf 1157559255793827878) (lf 122059683872966) (lf 122059683872966)) (node (lf 2007157) (lf 7231799294908138962958) (lf 2007157) (lf 2007157))) (node (node (lf 96216999387271) (lf 927825094444171288) (lf 96216999387271) (lf 96216999387271)) (node (lf 1107989974287310998) (lf 8855365006862502707272) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441748119) (lf 1157559258746617938) (lf 119311441748119) (lf 119311441748119)) (node (lf 138004951548122) (lf 127550328553492) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 48929945346069) (lf 8855401012569777553438) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819292319) (lf 141300800765985) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 91262820859912) (lf 6241869853) (lf 6241869853)) (node (lf 3391797) (lf 7748524306153106620438) (lf 3391797) (lf 3391797))) (node (node (lf 1319065) (lf 8855364991469339918380) (lf 1319065) (lf 1319065)) (node (lf 57730333745161) (lf 1157532865903755278) (lf 57730333745161) (lf 57730333745161)) (node (lf 65978214719528) (lf 76969169551372) (lf 65978214719528) (lf 65978214719528)) (node (lf 13087260796) (lf 9002920942854914785348) (lf 13087260796) (lf 13087260796)))) (node (node (node (lf 13355901063) (lf 7600842268271616311320) (lf 13355901063) (lf 13355901063)) (node (lf 3288670225) (lf 8855337975369133785142) (lf 3288670225) (lf 3288670225)) (node (lf 49483795300435) (lf 127554154201138) (lf 49483795300435) (lf 49483795300435)) (node (lf 136355885252788) (lf 1107963581577969678) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 7600842271574514024582) (lf 7379454319987958022172) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16711622839) (lf 8855365009061525962828) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 76967156219912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827243728959) (lf 1062958370958917652) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 12550643851) (lf 8855256902879259574312) (lf 12550643851) (lf 12550643851)) (node (lf 2105529) (lf 17247387656) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 134148203626504) (lf 8523604059) (lf 8523604059)) (node (lf 3457357) (lf 9076843001849941131286) (lf 3457357) (lf 3457357))) (node (node (lf 96218610196615) (lf 7896026214343152943150) (lf 96218610196615) (lf 96218610196615)) (node (lf 6040436811) (lf 91270269943828) (lf 6040436811) (lf 6040436811)) (node (lf 137454793089226) (lf 8707538819708075819020) (lf 137454793089226) (lf 137454793089226)) (node (lf 819734305474789392) (lf 9076707920249398837318) (lf 819734305474789392) (lf 819734305474789392)))) (node (node (node (lf 1171595) (lf 7379517368183718068248) (lf 1171595) (lf 1171595)) (node (lf 3892756531) (lf 981884782647132214) (lf 3892756531) (lf 3892756531)) (node (lf 1744981) (lf 1044942876494856260) (lf 1744981) (lf 1744981)) (node (lf 1117028512710705334) (lf 8560235084195285319694) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161207443) (lf 927827293601644572) (lf 14161207443) (lf 14161207443)) (node (lf 137451705696443) (lf 963883578277150798) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885013) (lf 882783596853706760) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 1126027458379579412) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 8855364989270316662824) (lf 1286173) (lf 1286173)) (node (lf 112163609419970) (lf 141303753916424) (lf 112163609419970) (lf 112163609419970)) (node (lf 1056861) (lf 1107994367903711240) (lf 1056861) (lf 1056861)) (node (lf 3482023) (lf 9076743931454231822374) (lf 3482023) (lf 3482023))) (node (node (lf 10920724719606218145800) (lf 8855337970971087274030) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 59929625469003) (lf 141304022384660) (lf 59929625469003) (lf 59929625469003)) (node (lf 1080994218401956012) (lf 1107962482066341900) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 6198808653873847435288) (lf 9224416987425234813010) (lf 6198808653873847435288) (lf 6198808653873847435288)))) (node (node (node (lf 112710479126669) (lf 7600959361861928157208) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307680295) (lf 954865384040333370) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406084) (lf 1107994370789785670) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775456473) (lf 1107967979624251412) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 47282624118807) (lf 6715425577628246376478) (lf 47282624118807) (lf 47282624118807)) (node (lf 12684992669) (lf 1080981566635507798) (lf 12684992669) (lf 12684992669)) (node (lf 14832853195) (lf 127550328307720) (lf 14832853195) (lf 14832853195)) (node (lf 3440925) (lf 891795194289471510) (lf 3440925) (lf 3440925))) (node (node (lf 10551960982613844549654) (lf 7527055302971760164908) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 127008023109831) (lf 1157540562351046668) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925315) (lf 1108015258624950280) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 1098987168514752562) (lf 3383707) (lf 3383707))) (node (node (lf 7315267629) (lf 9150539919346505515054) (lf 7315267629) (lf 7315267629)) (node (lf 990904631520952460) (lf 1107974029086474262) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722695761) (lf 9002956940865608237068) (lf 62129722695761) (lf 62129722695761)) (lf 7600770210677578252312)))) (node (node (node (node (lf 106662426919046) (lf 756688308603781144) (lf 106662426919046) (lf 106662426919046)) (node (lf 105015105872015) (lf 8855364995867386429492) (lf 105015105872015) (lf 105015105872015)) (node (lf 122059683840142) (lf 107762944606258) (lf 122059683840142) (lf 122059683840142)) (node (lf 68727329169461) (lf 8707538820807587446798) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198713999) (lf 8043744270026546003992) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515577) (lf 8855401035659521736776) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 1157559260223012968) (lf 122609976631447) (lf 122609976631447)) (node (lf 1130536563082215610) (lf 137447141163028) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 84628054252200188107194376) (lf 1080950780444147742) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 96718788214909369626001440) (lf 141304022384673) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 945847186716147720) (lf 8389369933) (lf 8389369933)) (node (lf 3359035) (lf 9076689879462610255894) (lf 3359035) (lf 3359035))) (node (node (lf 12081004712) (lf 8855419034664868462636) (lf 12081004712) (lf 12081004712)) (node (lf 128106595147973) (lf 1157536164438687758) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 945832893064839180) (lf 128108608430249) (lf 128108608430249)) (node (lf 702640715162943504) (lf 9002956971651933814852) (lf 702640715162943504) (lf 702640715162943504)))) (node (node (node (lf 2751602697) (lf 9150368770466037219352) (lf 2751602697) (lf 2751602697)) (node (lf 11879702697) (lf 918834387863830582) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 141303619682354) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 7748515294555805351950) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 44531361898505) (lf 7822203199355556839452) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416524441) (lf 8855401037858544992332) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 882782497342062600) (lf 5973401625) (lf 5973401625)) (node (lf 8523800639) (lf 1044946171204288532) (lf 8523800639) (lf 8523800639))) (node (node (lf 14698143891) (lf 8043618178033072422952) (lf 14698143891) (lf 14698143891)) (node (lf 9445588753034933305504) (lf 141300398063624) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 909834881834975240) (lf 6375989279) (lf 6375989279)) (node (lf 3359067) (lf 1062940778772709414) (lf 3359067) (lf 3359067))) (node (node (lf 127004935774343) (lf 819750798014988334) (lf 127004935774343) (lf 127004935774343)) (node (lf 129207314784459) (lf 107762944606228) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722466349) (lf 7231871351402665394188) (lf 62129722466349) (lf 62129722466349)) (node (lf 900799098767605776) (lf 9224416980828165046342) (lf 900799098767605776) (lf 900799098767605776)))) (node (node (node (lf 1946296333) (lf 7896026202248525037592) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412501) (lf 1116992771602710582) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995624981) (lf 1157560357318737988) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440393817) (lf 9076842997451894620174) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3556974613) (lf 981870488995971100) (lf 3556974613) (lf 3556974613)) (node (lf 4094124061) (lf 9150666037728258162766) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 1044913185854963720) (lf 16711884953) (lf 16711884953)) (node (lf 3408145) (lf 1126034055449444372) (lf 3408145) (lf 3408145))) (node (node (lf 10478164998020239958036) (lf 9150548923247225389096) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 47834058006599) (lf 88520081440780) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105567) (lf 1062960569982205960) (lf 2105567) (lf 2105567)) (node (lf 3408249) (lf 9076861025044543668262) (lf 3408249) (lf 3408249))) (node (node (lf 12416524455) (lf 8043699246124900122670) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114897932) (lf 141297310908438) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523751471) (lf 8560172032700990390284) (lf 8523751471) (lf 8523751471)) (lf 6862891440528599253016))) (node (node (node (lf 918820095555379338) (lf 8855337958876459368472) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65424633258023) (lf 8855419042361449857082) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 945866983227408458) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 891803990382395412) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 118208171532435) (lf 7896026205547059920926) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228341791) (lf 117656200904790) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356811) (lf 137447140917256) (lf 138003676356811) (lf 138003676356811)) (node (lf 3490079) (lf 1062931982679687190) (lf 3490079) (lf 3490079))) (node (node (lf 12819095703) (lf 783720901618548780) (lf 12819095703) (lf 12819095703)) (node (lf 7896134315035445444742) (lf 1107974028415385612) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257863) (lf 1126035154961088520) (lf 15638257863) (lf 15638257863)) (node (lf 878288798956634136) (lf 1107996566926999602) (lf 878288798956634136) (lf 878288798956634136))) (node (node (lf 11879686285) (lf 9150548926545760272430) (lf 11879686285) (lf 11879686285)) (node (lf 5436465227) (lf 882796790993436705) (lf 5436465227) (lf 5436465227)) (node (lf 140753663525096) (lf 747675606019375118) (lf 140753663525096) (lf 140753663525096)) (lf 8855148807692109463576)))) (node (node (node (node (lf 172045) (lf 7527046284777389129752) (lf 172045) (lf 172045)) (node (lf 104465417232526) (lf 981883683135504436) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436448841) (lf 108862456250418) (lf 5436448841) (lf 5436448841)) (node (lf 68177573347380) (lf 7305658328797149446158) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 113810124955783) (lf 9150666008041444212760) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825639449) (lf 8855419050058031251528) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 1157559260491448428) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732084797) (lf 1044942872669356052) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 972878685320454294) (lf 7379481348182792060968) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564833) (lf 141296773742600) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 1107976775717404680) (lf 14832853197) (lf 14832853197)) (node (lf 3473729) (lf 8707773012386257649686) (lf 3473729) (lf 3473729))) (node (node (lf 1368103) (lf 1116987273910353964) (lf 1368103) (lf 1368103)) (node (lf 127556839325892) (lf 1157552657113350158) (lf 127556839325892) (lf 127556839325892)) (node (lf 1117024664621465800) (lf 1107962482066096140) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 774698309201002512) (lf 9076843027138708570180) (lf 774698309201002512) (lf 774698309201002512)))) (node (node (node (lf 4899282953) (lf 7379508360984463310872) (lf 4899282953) (lf 4899282953)) (node (lf 11879686289) (lf 9150512902146787754038) (lf 11879686289) (lf 11879686289)) (node (lf 133604958691475) (lf 891820483057057825) (lf 133604958691475) (lf 133604958691475)) (node (lf 65978684325942) (lf 9224254820455253835790) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 82209907429036952849072136) (lf 7896026204447548293148) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124083) (lf 9150666036628746534988) (lf 4094124083) (lf 4094124083)) (node (lf 8120901705) (lf 1044912086343319560) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 1126010965704917012) (lf 1056893) (lf 1056893))) (node (node (lf 14698373267) (lf 7600959370658021179432) (lf 14698373267) (lf 14698373267)) (node (lf 1728707) (lf 141300800765960) (lf 1728707) (lf 1728707)) (node (lf 14967070879) (lf 1098986069003108360) (lf 14967070879) (lf 14967070879)) (node (lf 3408225) (lf 8560172046994641551398) (lf 3408225) (lf 3408225))) (node (node (lf 819750800968704134) (lf 7896044228741662457902) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8043708269824413548682) (lf 111061479538708) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61579966644268) (lf 9076545758776975998988) (lf 61579966644268) (lf 61579966644268)) (node (lf 9150539902853831098384) (lf 9224480031222948347974) (lf 9150539902853831098384) (lf 9150539902853831098384)))) (node (node (node (lf 42334217707533) (lf 819738703387082776) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716799950966136852) (lf 8043699252721969889338) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135043605) (lf 945864784204152902) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077785) (lf 747680004065902612) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237015) (lf 1116978477951549468) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 113258154393678) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 1125977980355592200) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522833) (lf 7305658333195195957270) (lf 3522833) (lf 3522833))) (node (node (lf 14832345229) (lf 981877086065737768) (lf 14832345229) (lf 14832345229)) (node (lf 5771952199) (lf 1157516373094875148) (lf 5771952199) (lf 5771952199)) (node (lf 1810593) (lf 1062964968028782600) (lf 1810593) (lf 1810593)) (node (lf 3506553) (lf 1044942872669356082) (lf 3506553) (lf 3506553))) (node (node (lf 15637881001) (lf 7896134300734210031662) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629963) (lf 909815645481811990) (lf 130306960629963) (lf 130306960629963)) (node (lf 8456634414) (lf 7453376395475658784780) (lf 8456634414) (lf 8456634414)) (lf 702645113209454616))) (node (node (node (lf 1171471) (lf 8855355973274968883224) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 1080966173472718906) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232641470535) (lf 1157554860163170378) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827377979451) (lf 1062940778772611092) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782145159) (lf 7896044219945569435678) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341879) (lf 1117012562677792858) (lf 8523341879) (lf 8523341879)) (node (lf 14698569931) (lf 891795194289242120) (lf 14698569931) (lf 14698569931)) (node (lf 3457321) (lf 7453367393773962166294) (lf 3457321) (lf 3457321))) (node (node (lf 122608365592727) (lf 837764097147093036) (lf 122608365592727) (lf 122608365592727)) (node (lf 1646665) (lf 141296773791758) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 7231763265011608305676) (lf 15503777959) (lf 15503777959)) (node (lf 900827139535339566) (lf 7748524331441874059332) (lf 900827139535339566) (lf 900827139535339566))) (node (node (lf 15906218125) (lf 9150666020136072118318) (lf 15906218125) (lf 15906218125)) (node (lf 6375989323) (lf 891803994342080550) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011597586608) (lf 909805195020632078) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 6420223625954293252120)))) (node (node (node (node (lf 10134610055) (lf 6715398552731947221016) (lf 10134610055) (lf 10134610055)) (node (lf 3288719377) (lf 8043618185729653817398) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 115454224252961) (lf 5436416017) (lf 5436416017)) (node (lf 136355885498580) (lf 909805195020877838) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 7600770206283894702214) (lf 1116976278928293912) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120639513) (lf 1080973870188331080) (lf 8120639513) (lf 8120639513)) (node (lf 8191327264458147414166) (lf 1157562559563251828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 1126007667169984532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550660253) (lf 9150368779262130241576) (lf 12550660253) (lf 12550660253)) (node (lf 1548449) (lf 141297310679048) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 111055640870920) (lf 14832738461) (lf 14832738461)) (node (lf 3424585) (lf 8560235088593331830806) (lf 3424585) (lf 3424585))) (node (node (lf 3087335463) (lf 810743598894448686) (lf 3087335463) (lf 3087335463)) (node (lf 50033081294923) (lf 1107974028549603342) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621220008) (lf 7305586270103599759372) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 8855220860888101011472) (lf 9224480030123436720196) (lf 8855220860888101011472) (lf 8855220860888101011472)))) (node (node (node (lf 40134926082057) (lf 7896017195049270280216) (lf 40134926082057) (lf 40134926082057)) (node (lf 32439284441139) (lf 8855401025763917086774) (lf 32439284441139) (lf 32439284441139)) (node (lf 8043744303020015894674) (lf 1157536168062566468) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117028513516142806) (lf 7748542316153569624078) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 792721505079378060) (lf 8855337961075482624028) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8254873651) (lf 1117004866230616140) (lf 8254873651) (lf 8254873651)) (node (lf 14564384969) (lf 78066667864072) (lf 14564384969) (lf 14564384969)) (node (lf 2105585) (lf 1108000964973576212) (lf 2105585) (lf 2105585))) (node (node (lf 981886983952629906) (lf 9150485872852442087464) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 46184589230149) (lf 129753177489416) (lf 46184589230149) (lf 46184589230149)) (node (lf 778333) (lf 945864778902454280) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 8707755006783841157158) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531652230) (lf 837765196524503086) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 141303082745876) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 909804095509250060) (lf 130307900154029) (lf 130307900154029)) (node (lf 1116971880747565072) (lf 9076861044835752968266) (lf 1116971880747565072) (lf 1116971880747565072)))) (node (node (node (lf 95118293049483) (lf 7896044216647034552344) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 8855364999165921312826) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 1062958374515998790) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955257345633878072) (lf 909809593067159572) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47832447049751) (lf 7527046288075924013086) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 1117009264277127252) (lf 12685107373) (lf 12685107373)) (node (lf 12765696389844770185290) (lf 107756703088648) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3473689) (lf 8707610882799672016918) (lf 3473689) (lf 3473689))) (node (node (lf 1302559) (lf 1080956278002286632) (lf 1302559) (lf 1302559)) (node (lf 113812943986823) (lf 1157532865769537548) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 1062977062656868360) (lf 1925351) (lf 1925351)) (node (lf 3473789) (lf 1126007667169984562) (lf 3473789) (lf 3473789))) (node (node (lf 376876) (lf 927837189072076846) (lf 376876) (lf 376876)) (node (lf 121509793800333) (lf 1044923634303172630) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194641) (lf 7748542315054057996300) (lf 7584194641) (lf 7584194641)) (lf 6641539518842936737816))) (node (node (node (lf 43433863667727) (lf 7896134288639582126104) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802505322663) (lf 8855355999663247949896) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003799) (lf 1157560357721391178) (lf 65426781003799) (lf 65426781003799)) (node (lf 68177976049722) (lf 107756703334420) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 7896026205551489900678) (lf 8855355976573503766558) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819325111) (lf 1117024657439916144) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 1062931982679457800) (lf 1810525) (lf 1810525)) (node (lf 3440941) (lf 9002893895968383074326) (lf 3440941) (lf 3440941))) (node (node (lf 270361) (lf 7896125292435443646508) (lf 270361) (lf 270361)) (node (lf 57729259986953) (lf 1157516373229092878) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 8559928838321111941132) (lf 66528037642281) (lf 66528037642281)) (node (lf 112163273293900) (lf 9224263857341322543172) (lf 112163273293900) (lf 112163273293900))) (node (node (lf 3288719399) (lf 1116988373556199470) (lf 3288719399) (lf 3288719399)) (node (lf 122609439695047) (lf 1157540564095877158) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846348531) (lf 1098956382188765198) (lf 16846348531) (lf 16846348531)) (lf 7379454317788934766616))))) (node (node (node (node (node (lf 1204363) (lf 8043537104443686584344) (lf 1204363) (lf 1204363)) (node (lf 3154436111) (lf 7527172400960118521908) (lf 3154436111) (lf 3154436111)) (node (lf 999912930287337614) (lf 1157560355305472038) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867093) (lf 7305586271203111387150) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113809185431687) (lf 927825094578389016) (lf 113809185431687) (lf 113809185431687)) (node (lf 1107986675685179542) (lf 9150512912042392404040) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804250415303) (lf 1157560358258262098) (lf 135804250415303) (lf 135804250415303)) (node (lf 138004951548090) (lf 129749620244500) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 48929945346057) (lf 963857189998084126) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819226783) (lf 141302814277665) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 882796790993436680) (lf 6241820749) (lf 6241820749)) (node (lf 3424565) (lf 8560181045397803286550) (lf 3424565) (lf 3424565))) (node (node (lf 1319057) (lf 927836089694666796) (lf 1319057) (lf 1319057)) (node (lf 99135164195684672269221896) (lf 891801246435426318) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 61579698176040) (lf 882782497342128140) (lf 61579698176040) (lf 61579698176040)) (node (lf 6198790635077291409424) (lf 9076707919149887209540) (lf 6198790635077291409424) (lf 6198790635077291409424)))) (node (node (node (lf 13356032135) (lf 7822203197156533583896) (lf 13356032135) (lf 13356032135)) (node (lf 7583703081) (lf 9150485880549023481910) (lf 7583703081) (lf 7583703081)) (node (lf 5772050515) (lf 141302814277682) (lf 5772050515) (lf 5772050515)) (node (lf 2023543) (lf 1125977980355887118) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 756690507761254428) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 927853681746493516) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 675616911396012040) (lf 1777753) (lf 1777753)) (node (lf 8523833439) (lf 1107994367903711252) (lf 8523833439) (lf 8523833439))) (node (node (lf 14698127499) (lf 9150404808059149271080) (lf 14698127499) (lf 14698127499)) (node (lf 1450145) (lf 107756703195144) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 135247849472008) (lf 6376087583) (lf 6376087583)) (node (lf 3490125) (lf 882796790993535014) (lf 3490125) (lf 3490125))) (node (node (lf 127005338443943) (lf 8043600166933097791534) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416455883) (lf 141298384551956) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 9076473701182937939980) (lf 1941613) (lf 1941613)) (node (lf 837748703850086416) (lf 8560235114981610897478) (lf 837748703850086416) (lf 837748703850086416)))) (node (node (node (lf 13624270987) (lf 7527091320773662916632) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 9150666024534118629430) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 1157552660737228868) (lf 48933972369477) (lf 48933972369477)) (node (lf 1112522164304265398) (lf 8707809036785230168078) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1728659) (lf 8855401011470265925660) (lf 1728659) (lf 1728659)) (node (lf 1548349) (lf 963883578411368526) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 891790796242665480) (lf 14564368537) (lf 14564368537)) (node (lf 3514795) (lf 1099008059235991572) (lf 3514795) (lf 3514795))) (node (node (lf 51129237020685) (lf 9150512894450206359592) (lf 51129237020685) (lf 51129237020685)) (node (lf 116561655931074) (lf 141304022384648) (lf 116561655931074) (lf 116561655931074)) (node (lf 106390194915959185433296928) (lf 1126008766681628680) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506545) (lf 9224317884044176670758) (lf 3506545) (lf 3506545))) (node (node (lf 89464347826477860678582280) (lf 9150485876150976970798) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551710733) (lf 747686058896179222) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307833036972) (lf 7305793435686459179020) (lf 130307833036972) (lf 130307833036972)) (node (lf 6420169582758764707864) (lf 9076861049233799479378) (lf 6420169582758764707864) (lf 6420169582758764707864)))) (node (node (node (lf 112711552868493) (lf 7822320290746845429784) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307680279) (lf 8855401027962940342330) (lf 34638307680279) (lf 34638307680279)) (node (lf 990910679573217476) (lf 1157560357452955718) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775456441) (lf 1125982378402168852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 87421443301511) (lf 7896017198347805163550) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564735) (lf 1080981566769725526) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 129749619998728) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473693) (lf 909809593067388950) (lf 3473693) (lf 3473693))) (node (node (lf 10551960982613844549646) (lf 7600842279266732589100) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 118211393151111) (lf 1157552656979132428) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990851) (lf 1126029657402867720) (lf 1990851) (lf 1990851)) (node (lf 3408255) (lf 1126008766681628722) (lf 3408255) (lf 3408255))) (node (node (lf 7315365933) (lf 954858786836348974) (lf 7315365933) (lf 7315365933)) (node (lf 1062970472097464460) (lf 1157560354231730198) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722695729) (lf 9076743917160580661260) (lf 62129722695729) (lf 62129722695729)) (lf 7822131139562495524888)))) (node (node (node (node (lf 106505) (lf 756688308737998872) (lf 106505) (lf 106505)) (node (lf 855780697969049742) (lf 927840487741177908) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465229) (lf 107760797122610) (lf 5436465229) (lf 5436465229)) (node (lf 68177774944340) (lf 9076473702282449567758) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 96217938911371) (lf 9150548914451132366872) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825655861) (lf 9150548940839411433544) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 1108013062487457896) (lf 135804116164807) (lf 135804116164807)) (node (lf 1130536563082215610) (lf 891820483057057812) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 101165808427158) (lf 1116979577328959518) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564861) (lf 88520081375240) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1044926379994693640) (lf 6241755165) (lf 6241755165)) (node (lf 3375425) (lf 9224263832052555104278) (lf 3375425) (lf 3375425))) (node (node (lf 1409192) (lf 981879285088993324) (lf 1409192) (lf 1409192)) (node (lf 128107668906181) (lf 945844441963970574) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 1044912086343385100) (lf 136905372803273) (lf 136905372803273)) (node (lf 7379409277394614468624) (lf 9076743947946906239044) (lf 7379409277394614468624) (lf 7379409277394614468624)))) (node (node (node (lf 4899086345) (lf 783709906368053272) (lf 4899086345) (lf 4899086345)) (node (lf 11879702673) (lf 918834387998048310) (lf 11879702673) (lf 11879702673)) (node (lf 133605092925651) (lf 135250735710258) (lf 133605092925651) (lf 133605092925651)) (node (lf 69826975031351) (lf 8560172033800502018062) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 44531361882121) (lf 783712105525526556) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622825) (lf 963882478765523020) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 891789696731021320) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634616894) (lf 1062960569982205972) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12550660235) (lf 837761897989619752) (lf 12550660235) (lf 12550660235)) (node (lf 1614019) (lf 108862456250376) (lf 1614019) (lf 1614019)) (node (lf 8523603999) (lf 945863679390810120) (lf 8523603999) (lf 8523603999)) (node (lf 3391835) (lf 1107976775717503014) (lf 3391835) (lf 3391835))) (node (node (lf 100617059360903) (lf 819750798149206062) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410282221707) (lf 141300398063636) (lf 120410282221707) (lf 120410282221707)) (node (lf 68726792233005) (lf 7305658327697637818380) (lf 68726792233005) (lf 68726792233005)) (node (lf 918813497277120528) (lf 9003074066341757288518) (lf 918813497277120528) (lf 918813497277120528)))) (node (node (node (lf 5167521805) (lf 8043600154838469885976) (lf 5167521805) (lf 5167521805)) (node (lf 11363464596172608782356) (lf 100064014860342) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 64327135158341) (lf 1157562556342026308) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393785) (lf 9224416950041839468558) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46732801155093) (lf 9150666010240467468316) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107771) (lf 1080977168588996686) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 1062927584632881160) (lf 1794139) (lf 1794139)) (node (lf 3440913) (lf 1126035154961088532) (lf 3440913) (lf 3440913))) (node (node (lf 10478164998020239958028) (lf 963862687690440744) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 47284235075655) (lf 76974471151628) (lf 47284235075655) (lf 47284235075655)) (node (lf 1826977) (lf 1098989367538040840) (lf 1826977) (lf 1826977)) (node (lf 3424633) (lf 891820483057057842) (lf 3424633) (lf 3424633))) (node (node (lf 15637749927) (lf 918829989817319470) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849541) (lf 1157532866440626198) (lf 121509793849541) (lf 121509793849541)) (node (lf 7583948847) (lf 8707745985290935238668) (lf 7583948847) (lf 7583948847)) (lf 7379400274593406222360))) (node (node (node (lf 918828891648401546) (lf 9150485864056349065240) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424633258007) (lf 9150566947541339553850) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587207) (lf 1157540566511796298) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854496202495295672) (lf 909818389160312852) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 118209782145171) (lf 8855256897381701435422) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341883) (lf 9150666044325327929434) (lf 8523341883) (lf 8523341883)) (node (lf 14967070923) (lf 747680004065902600) (lf 14967070923) (lf 14967070923)) (node (lf 3522847) (lf 1107967979624480790) (lf 3522847) (lf 3522847))) (node (node (lf 12819095695) (lf 7822230229749414133804) (lf 12819095695) (lf 12819095695)) (node (lf 8486430125394151096454) (lf 1157560353560641548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 639588114242846732) (lf 15638257831) (lf 15638257831)) (node (lf 878294296514854936) (lf 1044950569250865202) (lf 878294296514854936) (lf 878294296514854936))) (node (node (lf 15906250925) (lf 963865986225324078) (lf 15906250925) (lf 15906250925)) (node (lf 5436465223) (lf 882796795087323174) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011597586608) (lf 78068681179150) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 9150296712871999160344)))) (node (node (node (node (lf 565261) (lf 7600833261072361553944) (lf 565261) (lf 565261)) (node (lf 855780697969049742) (lf 1080962875072053300) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965261) (lf 141300532297778) (lf 7583965261) (lf 7583965261)) (node (lf 136905641320629) (lf 8560036925811680657422) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 113811198697607) (lf 1080947481775046680) (lf 113811198697607) (lf 113811198697607)) (node (lf 8120639541) (lf 981894678251782216) (lf 8120639541) (lf 8120639541)) (node (lf 122609976533143) (lf 1157560360003092588) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727732019293) (lf 1062957271447273492) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 118759605141657) (lf 7600842277067709333544) (lf 118759605141657) (lf 118759605141657)) (node (lf 2105535) (lf 10804690952) (lf 2105535) (lf 2105535)) (node (lf 14832853149) (lf 1125991174495322120) (lf 14832853149) (lf 14832853149)) (node (lf 3506497) (lf 9002920917566147346454) (lf 3506497) (lf 3506497))) (node (node (lf 30239724216359) (lf 1116987274044571692) (lf 30239724216359) (lf 30239724216359)) (node (lf 127557845983430) (lf 1062938032275816462) (lf 127557845983430) (lf 127557845983430)) (node (lf 1117024664621465768) (lf 1125976880844013580) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 7379481334988652527632) (lf 9224416979728653418564) (lf 7379481334988652527632) (lf 7379481334988652527632)))) (node (node (node (lf 22541666230281) (lf 7527082313574408159256) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686381) (lf 927841587252805686) (lf 16174686381) (lf 16174686381)) (node (lf 133605361377491) (lf 891820489163980868) (lf 133605361377491) (lf 133605361377491)) (node (lf 69277219209270) (lf 7748524301755060109326) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 82209907429036952849055752) (lf 819740902544556060) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228341811) (lf 1080976069077368908) (lf 4228341811) (lf 4228341811)) (node (lf 5973286937) (lf 1098955282677071880) (lf 5973286937) (lf 5973286937)) (node (lf 1056889) (lf 1044950569250865172) (lf 1056889) (lf 1056889))) (node (node (lf 14698373259) (lf 7822320299542938452008) (lf 14698373259) (lf 14698373259)) (node (lf 1613893) (lf 141301337702408) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 1107993268392067080) (lf 14967038159) (lf 14967038159)) (node (lf 3440993) (lf 8707745999584586399782) (lf 3440993) (lf 3440993))) (node (node (lf 1035927981531660455) (lf 8043618181331607306286) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8634004080183119200394) (lf 141300800765972) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68177036410924) (lf 9224119711366920847372) (lf 68177036410924) (lf 68177036410924)) (node (lf 981863892060422160) (lf 9002956974950468698186) (lf 981863892060422160) (lf 981863892060422160)))) (node (node (node (lf 42334217805837) (lf 819738703521300504) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443187381) (lf 918836586887086138) (lf 16443187381) (lf 16443187381)) (node (lf 102762089264516544363790356) (lf 1157540566243360838) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306077753) (lf 82466727706644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 30238650343447) (lf 85770363699228) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 963886876946251860) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195851) (lf 82464848642056) (lf 67626341195851) (lf 67626341195851)) (node (lf 3375385) (lf 7453232285785140805654) (lf 3375385) (lf 3375385))) (node (node (lf 14832607389) (lf 981877086199955496) (lf 14832607389) (lf 14832607389)) (node (lf 5772001351) (lf 88520081686540) (lf 5772001351) (lf 5772001351)) (node (lf 2105561) (lf 1098993765584617480) (lf 2105561) (lf 2105561)) (node (lf 3375485) (lf 1062957271447273522) (lf 3375485) (lf 3375485))) (node (node (lf 1044936280432255142) (lf 8043708253324154880046) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 121509793849485) (lf 1157536164975558678) (lf 121509793849485) (lf 121509793849485)) (node (lf 7516831790) (lf 8560181039900245147660) (lf 7516831790) (lf 7516831790)) (lf 6198817661073102192664))) (node (node (node (lf 25840603766799) (lf 918817895189413912) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107859607) (lf 1080966173606936634) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641470487) (lf 1098989370558283850) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727731871803) (lf 1098969576328445972) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6715326495144419672198) (lf 837756400431480862) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228243487) (lf 1117012562812010586) (lf 4228243487) (lf 4228243487)) (node (lf 16846119123) (lf 909809593067159560) (lf 16846119123) (lf 16846119123)) (node (lf 3522857) (lf 7748515298953851863062) (lf 3522857) (lf 3522857))) (node (node (lf 8191210140627843072142) (lf 7527172396562072010796) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259987013) (lf 725162012908371982) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108013067185733798) (lf 7305550241306580729868) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 107214598553654) (lf 8560181070686570725444) (lf 107214598553654) (lf 107214598553654))) (node (node (lf 1062952877965025420) (lf 1080959576402952238) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5302214671) (lf 1157533967026012198) (lf 5302214671) (lf 5302214671)) (node (lf 16577896691) (lf 945833992576466958) (lf 16577896691) (lf 16577896691)) (lf 6641584554839210524696)))) (node (node (node (node (lf 11208351879) (lf 6862972505321892069400) (lf 11208351879) (lf 11208351879)) (node (lf 7583703087) (lf 837769594571014198) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 115459526115378) (lf 7583965201) (lf 7583965201)) (node (lf 136355885498548) (lf 945833992576712718) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 7600842263877932630150) (lf 83571340443672) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639157) (lf 1117002667073142856) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 1126035154961088545) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792886373586534460) (lf 909835981346619412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698143901) (lf 783718702595293224) (lf 14698143901) (lf 14698143901)) (node (lf 2105533) (lf 91262015512584) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 115454224252936) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 8707809041183276679190) (lf 3457353) (lf 3457353))) (node (node (lf 3624206375) (lf 6863008546213539004462) (lf 3624206375) (lf 3624206375)) (node (lf 49483258363979) (lf 1157560353694859278) (lf 49483258363979) (lf 49483258363979)) (node (lf 16846266603) (lf 7453160222693544607756) (lf 16846266603) (lf 16846266603)) (node (lf 783705508455759888) (lf 8560199086184591867974) (lf 783705508455759888) (lf 783705508455759888)))) (node (node (node (lf 9597722763) (lf 8043591147639215128600) (lf 9597722763) (lf 9597722763)) (node (lf 31889461510195) (lf 963870384137617462) (lf 31889461510195) (lf 31889461510195)) (node (lf 8929188018558074372242) (lf 945863679390810145) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1117028513516142774) (lf 8560199055398266290190) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 96767761850510) (lf 900805695837372444) (lf 96767761850510) (lf 96767761850510)) (node (lf 11585104751533025091634) (lf 112158642765900) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885015) (lf 675618010907656200) (lf 16711885015) (lf 16711885015)) (node (lf 3391749) (lf 1062977062656868372) (lf 3391749) (lf 3391749))) (node (node (lf 981886983952629898) (lf 900812292772921384) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 117111747322053) (lf 141303082745864) (lf 117111747322053) (lf 117111747322053)) (node (lf 778321) (lf 1044943972181000200) (lf 778321) (lf 778321)) (node (lf 3539297) (lf 9002902911963730853926) (lf 3539297) (lf 3539297))) (node (node (lf 1384489) (lf 837765196658720814) (lf 1384489) (lf 1384489)) (node (lf 59928820162635) (lf 141303619682324) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057627309) (lf 1044912086343630860) (lf 132507057627309) (lf 132507057627309)) (node (lf 1116971880881782800) (lf 9224471026222716846154) (lf 1116971880881782800) (lf 1116971880881782800)))) (node (node (node (lf 112710479093899) (lf 9150422813661565763608) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796967) (lf 927843786141843514) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 1157554859894734918) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554793) (lf 1044917583901540372) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29688827412503) (lf 7379481342685233922078) (lf 29688827412503) (lf 29688827412503)) (node (lf 12685107357) (lf 116556689277012) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439179) (lf 108856348934152) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490073) (lf 9076545764274534137878) (lf 3490073) (lf 3490073))) (node (node (lf 34636696838159) (lf 1116985074887098408) (lf 34636696838159) (lf 34636696838159)) (node (lf 127008023060679) (lf 891801246301208588) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 1108013059601661960) (lf 1990887) (lf 1990887)) (node (lf 3506557) (lf 909835981346619442) (lf 3506557) (lf 3506557))) (node (node (lf 475180) (lf 927837189206294574) (lf 475180) (lf 475180)) (node (lf 130305886822541) (lf 1157552657650221078) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194609) (lf 8560199054298754662412) (lf 7584194609) (lf 7584194609)) (lf 6715326495137909162008))) (node (node (node (lf 42884040622095) (lf 8043708241229526974488) (lf 42884040622095) (lf 42884040622095)) (node (lf 135801968320663) (lf 9150503904843137646664) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907479) (lf 1157562556744679498) (lf 65427317907479) (lf 65427317907479)) (node (lf 69277487677498) (lf 108856349179924) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 7896026205551422750854) (lf 918821193724297246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325103) (lf 131949852065904) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 1098960780235292680) (lf 6241869909) (lf 6241869909)) (node (lf 3457325) (lf 9076680872263355498518) (lf 3457325) (lf 3457325))) (node (node (lf 270353) (lf 918828890305691692) (lf 270353) (lf 270353)) (node (lf 57730333745221) (lf 88520215904270) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 9076437672385918910476) (lf 62129453998121) (lf 62129453998121)) (node (lf 131954482577520) (lf 7748542345840383574084) (lf 131954482577520) (lf 131954482577520))) (node (node (lf 3154436111) (lf 95665968349230) (lf 3154436111) (lf 3154436111)) (node (lf 113813078204559) (lf 1157552658723962918) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 1107963581577723918) (lf 16577880275) (lf 16577880275)) (lf 7527028270378879615000))))))
set_option maxRecDepth 524288 in
private def p33927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41a403a832d058e42d40008009215d42d616380a720d201d40a08003001642be6c290bf20b705fc8489087211e052417a826120b5411e0078011015600ac01780d5215a136c43080a700ea06040bb854d20d641a429d85390a6a152c28f802d02fe411c12e883f212a07e40d1907d8332360a834c04100d5411e431903b8b2641e41cb866d0c2e40de2b8864690c721a43e7886b10e62164422862f0a0a0bbc33c814b0d5e426c370486180ea06040bb853b0a7215342a5817f05b60cb4119822d212a4244843883f10220b540a486e30d821c4440b908f050a0a04162857310bf17f431e481785ea0c34102829310592046408807b102d20fe2c99079072e19b430b87c9866215c481d8647004e0a0226dc0d500ea06040bb85390a6a147c856802f005600b405580ad02fe0044009800f09b621043e487f70f8a202c403880505a242ba3e4c02b215a035403a818102ee003c0098011015a02ac016802f09b6210429c85350a9a147c0bf90b5208e000c005883f0f91210635986b7113920fe06a8075030205dc29d85390a9642b4017802b21720a1414090950ae60dcc0e783968f9b0af412247c9832641a416387c90f9a0ba442b88530f962154177907c8f9b1f3442f884310c6218414b82f5206d1f2641f87c9107a2104857c505029212ac85750bd8d921cfa823c00f00260044856807501aa06040bb854d216a02ac015853b0a7214d42a5854902ba05040008009008201240c98d87169e362c119832d058e07cc1f38345208e42fc85e90c184ba037a85fc20f039e069c1b98396a17b05fc8479091210e0a3c17482f5206e2182823c83f10720e7441b44db81aa01d40c081770a7214d428f817f208e1fdc3e2880f100e201416881490d66141423bc6e10dc61b2c360872d0e6a11dc26d86731019411e03a818102ee14ec29c85350a9a152c2a4817f216a411c001800b2076425443990b921771acc85b50b983460a0281dc593072e40ec33650b7908a20d41748858a08f05040008009008201240c98d8704660cb40f983e7068a164c0eb9047072d42d60c0819304660b7419650ad8302035403a90ad062205dc2a58110a1671b0c3a750b1829642be2a386e30eb61cd2856c181021d115e27f8456a157416c0a444fd89fa145c28d87eb0fce115e2908456a1070cfc03742e985d2420a854c1a5041d09c635b82550e0a1b04388874d061a09c432c44578952108c2a38457214f1cd43ad87288e771b1c39d8546a14b0bfc3f082e706061f7c3f990a38d66420a850c35d00511bf635d86bd0fe21fbc3f6850905ae181c25885ab08b207ac39587510df9427e17281928e4f129c25e84c909861fa43f787e7052e182c28490808e0314342d781eb079a1c0439e8726a13b1c3c84dc7650ec5426635886bb0fe61fc43f782f9212f0b4c14b90858c12421284ac82100f62192849c62b0c5e223a841c2c9051e08f41869083049d4246418807b110d423e40e807b10914236197800d2082422e0eb8027072d41060e7832f071a4102844c81b00f620e2843c7c700f61f42842c255061a420e382875b0e21420635b84590e521b0439a874d0a8e11fc32c507f899219b283ec297206d41ee2cf85c6821f035408750798b2619ba83bcb4d065941d606a9066a0db0b448365073830a41242ab832ca0e3054412a86e50ea21c1a837c5fd0ad141b611e82e90a8b1514127506b85c241a6119832ca0cf06140875065867e0e62831c59f0ad1207e42d807b103d418646d905f8996044246cc8d9055a1f8282ec3f306a5416e374830d0d8e1c5a82cc3bd20af0fdc1d04ba5974a2e9c196493f901a412c49f505583c6077a829c33120a3009c006504f91be412c3ed504d8aea15a2825c18509960452824c1850229411e2ba8372a08b0cbc2b450438ac215cc2b890418052003281fc00f0022361223bc47708e6151a81ec27301bd40ee2b88372a0730e741e5436b86620daa81bc6b50a220c340a88711206b1d6c37150338d6a1ae42d95031800200241b9502f83fe0772816c1ff0339151638287070d821b0c38886e5061a15140a8502b8d7a2b542e68ace92d725ac4e750298d7a27fc4fc85a913a1409e194831704214096195832900ce02f27fac5ff1fe9408e0ff81e0a0430fac1d250178d7a1aec80b501f8d7a1aec80ec59520370dd41a950198d7a1aec2bf8581148d405e2bf858115c54056062800ca02711e41ab501188d228ea807c44f08513ff635e8ffca01b0ccc1e98348a0170c9418f825a946717442e68a32a013157c35d842b085211b4222861d048a1aec12e826d0c82326a803c46d085540163048242a007183421450018d7a1aec5268a470b9628d27ffc38d0b293ff61e885c09ff7081c0d04ff984da3fa27fbc3f118cd3fd635d8325062e18f431f849305013fce7f085c09fe3033c5df4fef84d608fa7f6c6bd0d76155c2b683930b393fae12d81909fd309ac5f34fe784da09127f2c24d04853f8e01f809e9fc30ef41d14fdf8c5e27f27eec62d15a53f6e01f8fd89fab0fc41d2496b8d7a3f544b54fd9804200324acc6bd0d7625844ac85cd12393f5e35d848f0c7902462a680c5004a12441b980ff081602440064fd58d7a16b42d789f692d725ac2d489689fa700740064fd1807e00327e7c5650ac612442214fcd87e20d5a7e5c20117f9) (ReplayFast.packedGroup 6 0x20420a4c13b0272064c16e823302922d4483b414980ea08cc053806d049e0b740fa8148849f423429983a7080d052628a80d502fe01d4843908905a2052437286c30e0e093c16284f907c6424419790410d6600340eb81a920b5093e1278253052e181483e86bb099241e26edc2ff060642d247cc5730379218e3f2807710491516173817f210e42242a282d102921324371907d0d820a5c41fc7110619207e17f830320d920761f583a090230fdc2ed8880833309ac0cc480d865e410400681a503ad1f262ed85d68f8b07e40ee470f81ba21222a2c31706260b9c0bf908721120b440a486e30d821c44186828f052e423c83e85930cda09f40eb4363845a085215fd0b90ab509863ef80771039052e0a5807b00f2237a0a5c8f900ee2702097c32f068d046e06a802f005600b405580ad02fe01d40088013001e06048568261051a0c440bb851f0a6a14e429d812f023a046408d814b0ffa203c40388050ff61acc1778679057e0a9414f880b0fee18a416482cb8d5e427418642bf901e1acc4028457100619e417787f90c5e0ba435787f70ec60aac365880b0c823a6c39984ab067e151c28087fe82970c84188817f00ea0a9c15082af216a21040a583630a960cbc1988392829705fc844908f05d2207a097c0d500ea060418881770a7214d428f817f0296035403a8181062205dc29d85390a960c84146817f054e0a841578841057e0b2c3b990b5025604bc1b1d0a900190b2e19083110596000c00590be85970c8418882cb0002002485f42cb86420c44854820f03a241aa15fc17f2122421c844908f05a20bd482d854484c342b4017802b005a01d41b1830704c20afc3fe87f500f6200429d8119023640f215fc26106c60c14180831705ce42b40c0802f005602ac056817f00ea0044009800f057e14ec08c811b023e40f43b9887310b2211485a886b0d6619e429283430ab61f24437862b05261abc3b186cb0e1e0c3416587c48f93131425f886708ae21a23e2c18910250d0e28d851d02aa0d0c6c342bf86c605cc01590ad06c60c1c008817f01560c0440f8305211e424435982e9211200bc84a831304c20c5c0c0815d01aa029c009800f0232046c08f82bf097a132426190930c820b343e280691d3620441c5900d1d4e3acc0ec83f301011f1626184bd103e3744197838b031210f46ed88111bce11ec0ec8828857f01d415f470d8c82410c31f85670bfe00341b0849c859b36540c4806e857f156c0aa87c884c30d8c182830105ce42b4015802d015605fc008800f107e1f1440787fb0ff21acc16681490dc21b8c36586c10e1a1c441868261057e19d4406483f86c60c1c1828301062e0c4c18782e7215a06040ae802f005602ac0bf80750022003c431906d217614ec41f50bb860e0c1418090baa0db1f3c4398859108a1acc16681490dc21b8c36586c10e1a1c441868261057e19d4438483f907e12f4264864120da0044009800f218240f6846840c907f035405380110026003c2ad903d218620fc001886104b616342c990c58bee18fa861c00100922184203858d0b260d64322503d81aa00ac05380110026003c861883f000621840c481cf20d2360c81e8d94a18700ac009800f000201040248861080e16341c681bd1ba240f46d650bb814e424440f90870d660b3482d818920d2361283ec88300f620b2431c363060e0c141808317062642b40c080d5005e00ac055817f014e01d40088013001e136c85a853b20fa12f41ac849d0ab6031c43150b5a17621ca83ec18102ba0044009800f20fa132432090c1216a41b6001840d07160d6c0de906ca18301040248d8721730e2c20350b58986029c0088013001e0504857908d080d42be19983a700da0d246c3508d86620d74006507d81aa029c0088013001e156c431800310c216342c981bd0c8241b41c6840ca0db00ac00880131cd640f474d486190c20e5a431c83f000201040248d87080e0e34430c35b037a075a41fc1410a2a01b43e444db82fe423c40f9087211211de147906c86c742b40c080d5005e00ac01680ab00ea0044009800f02ee152c2a685390a7611dc08c811b023a136c171832d06c6203c400807b0fea08c42e5880886c70b8c19680d500ea08b484a8363107e0a1414081a910c2218a835c00d208f0cc41cb4863a08618f240bc5a50ad10d8e1169091211e40ec84983628c8319042af864486c7072c0e98397066200341b186451d1609ac73c44db82fe136c3b787f7101e20043fd800d0d6601ec17487f50ff206bc14044db902e1acc42084db10e5205e0bf8817212a42e485b481782fe01d426d8817045a422440f82e9211e0a141408573035218f4430c5670019205e19681530f9342346c344db8b2641e41cb866d0bee1f2223bc0d500ea06040bb85390a6a147c856802b005a02b40bf8011001e136c0a5c7c5101e201c40286b30a0a11dc0a544db89b6035403a818102ee14ec29c854d0a9642b4017802b102e1acc420883f10e5205e053807501aa06040bb854d09b641ac834853b0a7214d428f90ad005e00ac01680ab02fe00440078861102e425443181f90346097483e4817a08e003c00880ab005600bc06a90ad09b6218403a818102ee153429d85390a6a152c0ae90c120d605fc857822d2122421c408908f05aa052437186c10e22205a857c0a720d6)) (q (ReplayFast.packedGroup 6 0xbfc42b88430c520b2c42789378a2e2d7246dc2970d6e0b1c18688550e221824360870504a9208e2c9904710451c9e116883110920a3c49b872711061adc46d8884926f0bfc44390a310b520e641c8861124320f406e883310630c0c4904823845a1aec2c990790e4e1f3c33683970bee0c0c81b481b80ee060c06a817f00ea136c40d8831094e152c2a88557097a13242618829105a209c35b82970c16115c840882b0a0e208c1d382bf07ca01a40c9483180ee057c0bf8831105a1adc14b882f11b70b4c84242cb852e1adc16548618a6e0d64206483180ee05840af818300ea1aec2c990790cda0e643028627102220ac41886b311b620ba27ec013002202b4055802b005e046c09f810f02fe01d43ee84fd03f208b485289210fbe218439387ee90c304fc08d802b015605fc00888610101248611681a3042d218635b818305d21f8416f832d0fdb1af43f985cb0fd91c9e0c186bb213e0cb227ec7dd01aa05fc03a84db209e13f439387f089fb1f7484c876d03061f3c3f4886112421fbc35b84fc9243164c83c83990cda181431388110fe61fac359852505f21fc446dc2d30a0619cc3b1c6af0d361d8c3b2875690c31f743ef88610fde1adc17487e1114b0484092908d072e41041c948618b260e5c1ae88610466064a27ec8a509fa156a452c2970d6e147c29987eb0fe618a417c88a511b61f84165c2c90cf20b2a46dc18305be0bf419648a5847617343f647cf830614dc1ac855b0726146c3e3c51d0691043e0c1810e827f046c017802b005a02ac0bf8011001e04fc14687c70f9e1ff446d88a505520ac40af8921126e24f23e7c28d054e0ab415788350fc61f3c6f3886e8f8f04fc1908311023600ac01680750f8e412c3eb8077042a1fd282dc32506421adc35c880b1012163e2c785f2a0970c8c3edc0d520bd1f1e09f832106220a3408d802b015601d4008800f054e0a8415682af0f8e073410747c782fe09843e3807705e21f0c3ee89370fdd1f1e3ed87c7103620b46f3c15f126f0b4435b90aa8a1701ec03c87da827f046c06a802f005600b4056817f0022003c09f8de70ffa236c452904902c2129c26384cd126e24f428586b72161379e09f811b01aa00ac01680a700ea0044009800f20961f5c03b80790fea20046f38b511b0e2d340c8818f10220b84115813d20870bfc1964de781aa412c3eb8801008201b46f38315062e0bfc181813d0ff214cc28a80dd0ab612f44024de7a0d208ac10a481f8bf215a21b1c22b03ed066619f8392827f046c017802b015605fc03a8011001e41d409f87e300ee057c410881f06c5052610781a3216d04fe83a811b0056029c03a80110026003c0a4813f062a0c5c6f38d870332204409e82ff20860004001813a833305240078011014e046c09f8de720ea0354017802b09b60bfc09e8199027201246c584cf16b70fdc1d241998022004c0078d87065e094c015802f01aa046c26d81f9062e0c540168003018e36146c681991b06073c0d38b5b097a0e2c6c4847b07f621f27f7c4cf088a10a26f3c18920d12d76299855a827f052483a811b01aa00bc01580a70022003c09f818920d22d445a684db16ba08b41964b5d805600bc06a811b20ea04fc26d81f90292003c00880a7031241a40098d87005a0b6c09e8d850332360c0d281a7039e2d7427b8d97057a1f8403c885a96bb0cbc1298b4d16a236345ad84bd0716362423d87e900f221f25adc55b072e14c41b948f9898611a226dc4db10c504fe0a482470236029c03a80110026003c09f8327065208cc8348d87039620446c1813d05663fbc6c2413f831241a45a88d87169a0cb416d8811027b04fc003813c90230cbc2998253057e156c1d384c306912036298855a8fa308b4406454596b62d741964477867e14641f24149a0ea046c01580ab02fe029c03a80110026003c0a48007001615143e88315062e0bfc181813f1bce01e423b8533169e01b46c3834904a620423e8c545032601d447c44778fa220e442d84771091379e3e187df0fc211dc3ee48f9846608522fac6bd0be9151600780130022029c83a81490326002c003800302360354017802b00ea136c4318545062a0c5c47c8d872086379a47cc075014e035408d90750292001c015802f09b6218c036905b014e0524003806d00ea035408d90750006002c0098011032600ac01784db10c6151411982fd04c241ac1e98e7d04d609bc73588f91d3541ae03683bd0022004c835840d06b606f40eb838d07423a42835c0110a9614dc43085930c820e84759826f1d01151611980110026003c2a28b511b0e2d3419682dd1bcf04fc29982531bce0afa2a2c23300da151482dc13f169f14cc383c3a7081515161de801100260b741d08545065a2edc1e98bae8a8b2eb41e98bb489b701ec03c904e829341d408d802b01560044009800f029217bc18b831500ea1c1c0008009008201245a78d870a8a410c26d813ca0870bf46c2826104d609bc6c188f91b291c1e18b8315014e01d409d8707211a14cc20384e51bcf42bc408c4c30ab51c1e2a286b32121052683a811b005602ac0088013001e05242f7c1f90326093e0f181dc8293035403a8149001201040248b511b0e064c5a68d8b04660cb40f982dd027a093c26dc533057e094e28985150691093e6c88b5109b60a040e78d8f0bde) (ReplayFast.packedGroup 6 0x804600437387e231aa1a1c04502850b7e31f8c96858f13dc342428d86520c5c0138021041d098613581a083170ca418b8023003a083a0a4c491015904fe01280ac8237031c087c045001902b6198837281571534206402d805e00ac01680ab015a05fc03a80110026046c09f8183021e0a34192814904c21f5c3fe807702be058403c87f51002416c163880305be129c2a58551097a1324402880b01ba115c3fc8807053e1fdc30590810a0e1ffc1d382bf07ca01a40c542c78ede0c940c180d50a36130c2ad84fd0a6e201c407880501ba1fe4152829f10161fdc31482cb0ff612a4166426180ea0b1c13042cd824a0486090800c858f0c84188821484c30a840a480750a16098443182c700ee0374410886110510b1e0a4850b10c60a8413082af054e0c9406a817f0fc61f743f786b705d2236416387e7059a12f43f4845702521faa166c76d0f9e13f43f484570fd50b1e285886300ea130c45241498306035415682a3058e052449180dd1272130408842c7855a060c06a90608293060c3ed410f827e046c06a802f005600b405580ad02fe01d40088013001e052408787d70ffa01dc0af816100f21fd440082c7059a1ac435d893f10160d0c3ef880286871af44048b51175e0cfc0c787ff03ea16a45de42cd8ede0354166834310060b7c25e880501ba115c3fc88070246049c00684a9835e42821a1c2e30306146c261855b0a6e201406e87f906060cb4115818e858f03543fb82c70d621aec49f909710150b1e3fb87fd059a0b1c40182df094e152c25e84c9100a202c22b82970c16201c84085070e0e1ffa16fc8030ede13f416f880708ae2012163c7fd09860b1a166c6b7059a202a16fc1830a6e0d642ad87c707250b3635c88090462163a163c1830a36156c29b880501ba1fe4181909f065a08ac0c54271808201ba0a4c13f0306046c06a802f005602ac056817f014e01d40088013001e043c13887730fc601dc0af816100f22084432822d02920b8c166832d058e0bfc18184a710e6216442280dd10d212ec25f886710de18ac49b886b0246049c0068367034a00a2166c6bd10da21c45a88baf03120104409806f0b560f7c5de42c785c608b40c1832d0606211406e88690a6e060c3b983430ab505261168183106a376c0a4832d0d621aec438909710dd05266ed822d05be21c435a814884e3003c0098011015a02ac015802f023604fc087818301aa05fc053807504e20b8c163815f02c201e425484a70aae12f426484c309b608b4387832d05fe0c0c32087270a2e2134449885d212624dc4468b4f0599145e1818641108203743b1885710a62d3c31482cd824e0b3226dc07701aa05fc03a84db0ee220a4416882701ba1adc13084571056048c3ec44a980f205840af817f014e01d425485170d621aec37e87ed10c2220c442887b0fbf12c43ef47ed90621aec32087ed109a224c8498bc28fdb1aec06e8857127a214a393c84b01ba222237ecb51175e062402090828a2f08b4171818301aa0cb417f83030dfa1c9c430888710b62124441862b107221ec25889370a2e21fa393c2e3030608b419682ff06061bf4420870f09fa1c9c3b1884d111e224c42e8889111a12c484989368ec703744258457109d1c9e17181830a36056c020884302851bf62c990790c361c9c336860510c2189c442888710b621ec35a87628953058403b80d502fe029c03a84db0ee2218441480dd04c2211c41384a90dfa1ac435d882f105a1f7e30385090fa3151c85384588dfb13f441584570d6a20ba163c17f014e01d437e88310fbe0b1c25e84c909861fa43f787e70d6e18b422b86410fa10b1e41887df0fda1f9443087e9058e1fbc316881b0fbe1fa43f7862d0d6e13f43f5864108ae208c3f347ed8fda20c43ef822d05c6060c19682e705fe1fcc3f0852b11b624843f7862b10721f9c25889370fd6145e28b880c926f1acc27f867910fb151c43e86ae90730b8c0c1851b1046056c02088390e1a14c40a14839808210c441c49218d66164c83c861b0cda18143f386270fe21d8e16786750a121d8a46dc7f30d6620c43ef87e90c5e1c9c32088230fce115c3e8c7eb0246049c3e88e9a90fb426c399482385c6060c28d815b1d36010419f82cc8e4f08b42c990790c2e19b40eb81a70c8d1bf60bf80a700ea136c37e854b097a132426187e90fde1f9c35b84570e4e1faa3ecc12710f91c9e091812720791bf63b688610fd21c9c41187ef0d6e211c3f384570fd613f437e81890fb1211e17181830a36056c020884710fb423400681a90051211e0208843818e20e623381892105208e35d90790c3613f43f387eb0fe21ad422b472790c21fa43ef82c70fde18b4393881b8c822f0a393c7df10c21fa416387ef0c5a1adc171818309fa1fac22b87e70a36056c0c4804100de190419f8e9a89fb060c49b42c78d7640ea138c013002202b4055802b005e046c09f810f02fe01d427e815f02c201e440d8727094e155c25e84c9098624843878831045a060c411884d111e222414786b70c160ba4138885d058e410a411c0dd10a6212c35b82970c16115c840884f0a0e2d3c423470f90fa20c43874727845a20e4393882310c220c40c18843109a223c35b82e910ba0b7c17f832d0c82224c3158bc29087037442988db1086215c320893d8c522f0a421c183065a))) (q (q (ReplayFast.packedGroup 6 0x163c49445438d7a1aec30e855f0b2914262d4833918910c2e0fe86bb149a1af45248a4f0eee142451785a9061628ec3038c950692312430e85fb190611445de430b8aae1c1c1cb85790a860cdc35e8a490a1228bc20b8a4f0b52143435d8a4d0d621fd402583cd0e461c9436086c50e821d742f4830b0446089c34f8971125218242c747078a860cdc0fe86bd1492293c2848a2f0b522c2420b850d0d7629343588329064a0c5c1c68773191615f449481d70aea06f43fa804b079a1c3c39186c10d9a1cd42a387070f4a08a43e380b28e0f0cac19480bf011a022438347f58a1228bc195832901821fe43d245438a86155c1c987730d7a29245278509145e16a40fe855306560c945de811708ce215c0808be1018a124407d47738d7a29245278509145e16a40fe854d06560ca4192831f062e0084012836102ee41cc5f08a4111e6036442b45098d7a1aec2ab85090ee60cfc1cc8fed0b2d1dce35e8a490a1224a42a18a4f0aae0cac19287f50b561dcc4b847f5949e1aec5268a3b0c0e1af45248509125215f40fe8c8b0ffa3252284c54303fa1ddc2ab855306560ca4192831f0a121fd42bc8399072e075c19f802714762ef408b88570196040445b8be11003056c02f87fb818600323fac50903fa1fd464a8c8b0ff61ff62a181fd0d76155c2a6861d0bee17ec64b8c83002631241c68c5f093611e452047fb83fa14242a1833f002631223fac6bb149a293c2ab85530c0a181c51d87eb867e11aa284c1fd0d7a292452785570aa616ac3fa89710a161e9428483e90732012c0348579116e1fdc51d870f0fd61f9e52782d90a2205fc35d8a4d0d621f9a3fbca4f05b214440bf86bb149a1ac430384b10fcf19743fb874c8a131af45248a4f0b5625c43fa86bb149a1ac42ab855306560c9418f8337067e28ec30384b10a121fec2bc865d0e9a1b043948459022e215c06587e68ff7293c19f8a3b0d76293430386bd149216ac4b881890c4a176c646454383fa1aec52686bd1492293c2ab85430af215f44948b3f073216ac2d48971145e062419f8a030c4a18245a047f98d7a292452785a903fa2da402984fd116d1fbe024800c8fdb293c28882d9029d150e0fe86bd1492293c2a987ed0b5616a44b88a2f0fde150c1f4804b00ce01a43d288b702fe08a428882d909521b343fbc6c10dc6053a3fac6bb149a155c19583250ee11fce030800c8fdf1aec5268a3b149e181c35e8a490fda16ac4b88b3b1682189430e855f0312165a254c04b00ce1e940bf84a88fdb07f459f47eb8c0a11aa2a1c1fd0d7a2924527833f145e16a459f44a9883e02da0fec5430d76293435e85570aa617040fe84a9096212d451d8a29067e119a3f4c229083e17a23f1c2d30d3d12a60fe86bd0a8617042e1855306560c7c3f184a90fcf22dc034815a895312a42d386bb149a293c358855706560c943ef8771853a1dc23f1c6bb149a293c2ab85530c0a181c80847df85b2144432e869f0fb71d343ecc75b0eb11c3e35d8a4d0972141c42b41fd8fb207f449486bb149a0a6c25486b10aae0cac192870f0cba12e43b847d98d7629345278325063e1814304825b14051dce28587a5006e1dc608b88568a170cac194850a8e1f1af452482270a8617042e184a90b4e1ac419583290e9e1b0c3a185e9083e1e94285c067018107f635e85430b861aec0fe85fb0ee107f628586bd0a86170c0fe858f8312280a0fec6bb149a28a425a86bd1492106c25485a7149e1ac419483170c120a5c646865d0b2a15bc3a78c050d861d0c2f481fd042226ba285c6bd0a86170c35d8a4d149e1ddc18f83170a16163c2c685690c02062450186090dfa1c3a2c7c5430d7a170c28584a90d7629345278c8d0c12163c501450b8bf61dca254c5430d76293435e8a490afa24a428584a90bf61f5e3b985c28f9f0cfc1c844a98a161af452486bb149a15ec514857d125215e42a18a4f0eee155c19483250b860624501860903ae0e5c2ba85690952180437e8a208f8f01d410a458f8d7a06242e1450b8d7a292435d8a4d0af628a42a1858f0b8617043e383df067e293c35d8a4d1476181c28547c78d7a292435d8a4d0afa24a40c486bb149a293c5018609190a155c2a98465189628ec3b6c451177d163e35e85430b861db42c747738d761dc60c4861e8b1f155c2a984670d76293435e8a490afa163c494476d8d7a150c2e085c314921aec526857b145215f4494833f0b1f06243124543864a0c7c2c785430c0a096a3b1cbc30c962eea2a1c76d0b3e15742d386bd1492293c3588557009607d44b885c90ec6088c16b81eb07be1bec37f86c10d8a1d043ae869f0a8617a43b7c57907311db62c7859f0b42158c2ae85a70d76293435e8a49149e1ac42a9832b063e056c45b851105b21a7c3ac86c10e82142c30e876308ee17245178189082e24a4113857d0bd1163e2b186bb149a293c501861f0c12163c2854763862e0c7c1628a210d76293435e8a49145216542bd8727984e0af4649470f858a2882383ca370a5a23ca37ecc9d057a30b22c7c04b0b4e1aec52686bd1492293c35885570aa607d44b885c904460b5c0f583df0dfe11ac3628a3b0eba181c284869e8a2f40d43a6450b977e00545b545078aae0cac192811689fb154c195831f02b5136e063800c89530c7c18b86010589129e30082c688af) (ReplayFast.packedGroup 6 0x7f40cb8c0717ee173c316834e828b05140e482470d762af435e8ab900c6250c2be8abf0fce309c30e8445047a058c2ae86850fda13dc640423d984e0c7c18b8c93058a0af452c41638d762af435e8ab900c6250c2be824f03f2058a0e4d00b0289058e1028201172a2ffc00f81b8828b0644031c14500961df435d8abd157e1af455c86b100c62a0c25a841b0af6058c4c0818914160d1430482d3052e19743a686c10e0a09440c58c8d0ffa16520c5c6bb0aae154c30f86250bf6119a0b1c2230b5612a2031c6bb157a2afc192831f00c61814304825b1415047e00e80be814f0cac194807300e200fc05f4063828a012c35d8abd157e155c1958329064a029c3d780bf007e018c46180710a220b640c48a0b052e047c0648772823f05ec838406386520cac05f8075028a012c3b88abf0d7a2ae43588557064a018c4c082230b560b5c5848b3f03d61be437f86cb0d8a1bac3ae8117177a1a7c43c81010a7a2f840b1816b1201029e0a280a7023e0624138411f8aae0cac1928a0b0ee61aec55e8297157e0b4c35e8ab9045205fc0a2877d0d620c9418b84b90392032446180410d9a1b04382875904a2047c18687130d861d3c32e86590af2189c11382cd001a2964061823d050a07f208fcabf0d62062c480811d023e296455982b90a061a6a0c5c77d064a0c5c17682f705e629644e881fd059a06940c582808d9b1aec55e8297157e0b4c35e8ab9045205fc3be86b10e221d34186865d0af2089c166800d14b20464176890083931aec55e84b9052e2afc16986bd1572107c114817f028a012c358854d06560c5c12a87050d821b3436c871101660424186807501aa057c0bb8900828b1dc435d8abd0d7a2ae42ab855306560c9418f81450afa250c0e481891416056c461811710f203242ed8bbc844f155c19483252115082601381d683931af455c88030f5e1dc455f855306560c7c4c085ab16d2014410441458aa60cac18f81c9028a08260ad88c2839308243fa87710d762af455f86bd0aae154c1958329064a250c2cb855d0392181c55584690182045c3d78879006e2cfc2538691168d07263fa86bb157a250c14d8805039108263fa88050d762af42a9832b063e18140ad88c3028a250c14d81c9957e0c7c2a9832b02b6230c16c851102f6155c19288030f5e1f1c35e8ab9083e089c55f86b106520c5c0e486f10de61b0436187590d9e1c4c34f80b5061a01d410482172051200e1958329018105164018a0b0ee22afc35e8ab906560ca40c48981018205143d748058d7a1aec2b781cf0b2d200e3fa87710d762af455f86bd064a0c5c12386091006325430f8c290abe17dc2cb8c97039e1fe63fc8c0090072afc3b886bd15720ca418f85ab03ee26023fec325062e15bc2b58c0519361fe614187f784da07f23facb67002a2eea3f6c24308520acc33b868719251f9e2fd8c810efa2eec30c83491556114462347718d762af435e8ab9063e0c5c2e487710b8215742cf81890b2e250c162857d0e4e29623e3c0370ee51dc63b886bd0efa1aec55e8abf1572155c2a9832b0652282c3d2860916d606443e381cf01822d0464687af0af602a45418b9b0732011400f8349001a031c23447c786520c5c1088c05040227423d2c6bd0d76187c2b185c08eef1b8c3ad86d88ee7045c43c47718d7a1d4e0fa85c88e3f12e43ef4145828a078c2d5805100e62da238ecb31165a0ddc59d470f8cba0e243a986f78e8a1c7a2c7c1f50b85022604489fe8a87007c006450986520c2e19281d683fb1af435d86b10aae154c5278a49149a0c2c514841b096a15ec284854303fa25c411185ab0bd21d0c361871d0b1e1bdc1c4458f8b1e012c2838857061628a41958329007203043d2458f8d7a29241858a2908361aec526857b149e07f44b885ab0d62088c254c5e90e821b0437d82d703d507f635e8a490d7629341858a290af607f4527858f0c12280c2548a2f0b52322c383c6bd0d761c1a37bc33708d512a6283885702fa1af4524870f0dee012c0348067116e1e9411484a90d9a1b0437187ec8def1c3c35d8a4d149e163c3048a030a0e215c14e86bd14920c2c514857b096a106c0fe855307d20cdc0c4838912521c8411381c90d921bda2c7c6bb149a141c42b829d0a861af4524830b145215ec25a841b03fa293c3588553192a19742d48753145e1b1438f870f0712163c19b83e88e1f141c42b830b145200e428587a48a871af452486bb149a0c2c514857b096a106c52786b10aae0cac19286050a8625c411185ab0bd21d0c361874f0ee219722a1c5430d761af418585950abe187c383c1890b39163e02586bd14921aec526830b145215ec25a841b0d620a7432e874f0d86163c0be86cf116e018c3d28229016d163e02586bd14921aec526830b145215ec25a8a4f0d621f7c3f385a90f4a019c51745438d7a292452781fd0d7629341858a290af6322c2d48a2f0b5625c430284b50aae0cac19285430096019c03487a5116e1dc43f345438d7a292435d8a4d061628a42bd8a4f03fa322c2d5897106520c7c0fb450986161ddc1a38a4f0d76293451d86070d7a29241858a290af607f42a98509145e0fa402587070a86163c64a47078aa607f452786bd14920c2c5148509145e0fa402586bb149a15ec645858f8b5625c403380690f4a22dc3fb829b052e)) (q (ReplayFast.packedGroup 6 0x15d41b78371047a068c4fc82f704360c3438887130d821b0c37d874f03d6196415c862700c60a1442280ef001908f635e8aff05ae02c4486809700f61aec57e850711320a7425c817d0d6207f40de80d705e608743dd822100720c3408587130ea21b6a10ec32b0652023405f40b1808201ec35e8781064a0c5c058821d050a03ac006421d808201ec35e8781001a1af431386bb15fa141c44c829d097205f40258aff0d62046406388d30156144416c8605029e145c32c40b1812e1af428388990d7602c42b9863f0bee17fc055c6bd15fe1aec57e85570aa60c9418f825b08d202aa058c1fd008201ec35e8781016200320e3c8d30a2203240a88777021103b65a08101177d02c635d86bd15fa155c2a680b10c5a2b9c07680c7093d02c635e85071132155c2a680c3018e2f9c24f80b0812f01ec35e8781012e057e02087fa812f01ec35e850711321e04192831f012e010400681c704b61af435d85570a9a0c9418b815f050218740fe80db15ce10c424e8807093d071e35e86bb142e071c35e8aff0d762bf4304882a838f187c0afc6bd0aae153419283170bee17ec144849f109d02c606d8ae681572b6411e8a16812f409c5e486bd040227e203dc6bd00f6024c00e801f010a27e404b82011791025e35e807b0a0e22640498083121a007c00e8325062e035c14081fc81270cac19480be80f7071c35e87bb0a0e226420e807b153a00e40498b1516621af42a6840d07f62b42049c6bd0d76007400f8509163a214c2b5859480f7071c35e87bb0d762bf42838899053a12e40be8aff0d62089c2bc807b00ea007400f809715a2104c0af89f90126243429680ab061208844c98189142e182432e874b0d96208a055c6bb0d7a2bf42838899053a12e40be804b0d620c9418b80b30d9e02ac36182f30161057e35d86bd15fa141c44c829d097205f402586b1064a0c5c10e80b30d9e02ac36182f101631d3c0fe865b0c4e0a2204bc07b00ea071c11385790d7a141c44c87bb083a057c35d8afd053a12e40be804b15fe1ac42ab8095012e24344fc82f7043a02ac05980b10a7e1064080806302d206643758ad90d96181c3a5865c81571aec35e8afd053a12e40be8aff0d621b3c36886c30d8a1d3c38a865d061a182416b8a170312264a03dc6bd0a0e22643dd81c7083a155c1c988490156071c35e87bb0d762bf42838899097205f40258aff0d622b4437989f900f608745c480b307f20fc43688b8d0d8a0f4c39c8063109714342a346f386520c5c854441d8006000435e86bb0a9a0cac1948325062e0094010802702ee075c486856d10961654573908d01b22b4403c8b78838f1af43dd80030002141c44c817d0096257401b82250952071c36186cf016e02c4209807515a2423442441c7844a00dc35d86bd15fa0a7425c817d0d62155c36d86f30e9e042c06a81c9072e15e40e3865b032a189c42941c98006000435e854d06560c5c846802115a22c540bb80791219057e35e87bb0392057c20c8413083a018c5688a9d0002000c84685570a9a0e4c1e9840483931af428388990442264c0e48b1882bf1af43dd80010d762bf42838899053a12e40258aff0aae154c42b8039006e2a744ae82270af207244c9806f00d6057c30286070fd62b620afc6bd15fe0b5c35d8afd0a0e226414e84b902fa012c358865d0e9e057c5d586c3121a1c4c08e830d056e29da0e4c6bd006e257401c8a9d044e15e435d8afd053a12e457f86b110b2062450b86090392095242cc6bd15fe0b4c0c48a1690af05f408680b70db61d44367415f82fa1d3c3aa86c30d8e1b3c38986df01660c340af810890a71af42ab854d064a0c5c2518289109f2b9c06d81fc90971af4195832906ce0d8456880bf153a1eec01c80791629212635e8329065602fc3dd85570a9a104c20e841915a22a74031840707a60e4a384c7650e1121160208844908f167c2e148458aa601241f2484388f62b9a420c7550e7a1b7a10fc21f0bd120e6417883106ee20d61008bfe906308045fb482f84022fc2416c0470a8500ee2bf803a8fc7316c1f88c728a83182414b871d0a8219720a8c2d902a11c7630487e28d9b1b3438e8c3b06fa311a415cc2d180a0c9418b8be30502058a3f6c6bd0d7618742b185c28f8f1af43e3857b0fd91f1e35e87c7153905162be814490531af435d85950aba170a413c6c50da1039e2ab832501ce4122411c6eb02cd206e3b286ea90271aec2fb863d101b11b421347f98d761fe2405cbe118520c9418b8285192e202613781fc900f1aec2b8863e8ffb1aec192831705020a0c2fb85710ff3126431e46cd8e3a0e0436646ff98be320c23c8c9685731af415c86ff15fd1fd66148c97064a0c5c3fc47ed8b0225723f3cc4d078231f23e3c57d128100ee01d8b3a8efb227431688928ee71aec58086bd15fe155c1cc8aa30ee315ec01c8b3a8ebb18b457347058d762c043168aec8dff16b44cc46f993fe173c56a42b98d7a0ae2378c329064a0c7c18b802320e51b361bc8c5a8a7b0a743ef44a98d7a1aec2ce8afd1132257454e8581007a2cea1a7cc311fd2301a15cc5a90b5e264a128c62d17cd08f63048ff083931974382875b0e99058e13581fc828b00dc59d406380c6063c03189430d762af435e8ab906520c9418b8145100a16742cb83750ada15ac108828313a2) (q (ReplayFast.packedGroup 6 0xa7425c832b01821eec57f82d90a2205ec35885570a9a181417b869f0eb21b0439a874d0cb2189c24f8ae708fa11fc5b28b37015e151a0e4c17b021a071e3bb814c809b1af410d8af3009202ac06a807b0f020cac1948325063e0c5c06090730f7622640268003025a243406b80d903fa2b9c14282250c7615a42d083b1075a07dc568809d00c60ae4073c0791731013635e80ab04362bcc27a80490f020134178800c809b1af4194832b00f603043dd80e7009a2c42073c6bd038e2b6407386bb15fa0ca418b831f064a02ac06a907311320a7425c832b00f603043dd821b15e613d427c804915fe0b64288817b0f021ac40808037029a257437186c10e9a07242bc865d0cb6181431386028393089c00641c78d761af457e8329062e0c7c19280ab01aa41cc44c829d09720cac03d80c10f762bfc16c851102f61ac42ab86070196071c0a686c10dca1b643a686c3021a197439580390af2116454e83370731039e35e8329062e0c7c19280ab01aa41cc44c832b00f603043dd821b15e613d402487810aae153400682f1039200dc4ae8227083a163424e80e715ce036448641c98d7a0ca4195807b01821eec05580d50aae2c440e480530332018a178c6bd06520c5c18f832501aa41cc44c832b00f603043dd85570a9a2a742548039083a2cdc24e8843166108762ab854d093e12742b8836e8437012405580d50d7a1e042ab854d06560c5c10d85230a4e1484568890d15ce05dc04a83ff09b6127210dc6bd15fe086c53b86770439086e10d82ec81cf153406a8317065605dc35e86bb0aae039c010801f1132127431e885285db0c7c18b82c485a70a4c178830c844b0c9418b82810ae60a1210ec39b0d7a2bfc16c85110d762bf43588325063e137439686cb0eae1a6c302860904b6285a10dc4cf0156035435e85570a9a0cac19283170b461a142fe8601050a127c0fe8ae701b6044c44c41eb85b2144434d81518fb61962058c5a70aa60ca418f804903ee0f9c15c8062815702ac36086bd15fe1aec57e821d0c0a182450b81eb043601ec35e8329065603043dd8aff0a2205ec05586c10dc6087430286bb15fa182450b81eb02a2014c03181c715b2155c058906483d71af40e38ad906520cac03d80c10f761c8c57f85110aae154c19281eb022e11ac44c8337067e018c0298419044a0f3210ec6bd01561b040e38ad906520cac03d80c10f761d643718aff05b214443588557064a1a7c2d3821d022e22640648a1703d602c41cc833f00c6014c112c2b91622062401b895c83d71af419583250aae045c44c80c9142e0ca403d80c10f762a7425481eb044306240288992843b1af4194832b00f603043dd8aff0a2205ec2a9815100a6018c1f4833f04372a7435e8329065601ec06087bb0aae0c9408b8b19007222620e3c6bd06520cac03d80c10f761d6439486e315fe0b64288817b0d762bf435885530c0e12c434f85a7038e054422c8053066e0fa403141c78d7a155c19583250196071a0f5c6bd06520cac03d80c10f76155c1928b110072071e08b889881631af4194832b00f603043dd80ab0d821b8c57f82d90a2205ec058833f00c6014c0a740b1900a1af4194832b00f603043dd80ab0d821d6457f85110d762bf435885570aa60e4c2b6859701620144029899300c606241f48a170b4e1c72058c5570aa60cac1928b53004a045c233846b018a12443fe80fa81571af457f82d902f601ec35d8afd0d62155c2a9832b06521b643a680ab142e141c44c84b9053a042c08480cb01822b643dd80370072257454e8189132601440e38399016211aa0e3c221066e0cfc03184190e0102c630285790cb902ae35d86bd15fa1b6404b85071131025e14b817b09720324084407b8d7a2bfc35d8afd0096141c44c817d09720a7404b8a170156071c05586bd0162243403d8507113205f43c08041059a07ac0068a770eae048c17686cb15e61bac293816483d71af457f86bb15fa025c50b860905a601ec3c086b100820b340068a7702462bcc28186770d3502ae35e86bb012e02c4486807b0a0e22643c08325062e035406c80d715ce07f4142863b00820034063861f015507163b18bbe812f025c35e86bb03d607142b78596838b0c9418f825b00f6025c35e81eb0436155c1cb8575037206ec209895d0162243435d8afd0a0e226414e84b902fa2bfc3588325062e18140e282850c4e17dc31e86590c3a0d643a7833f15a21b0c031852d081e1cdc42541c5812e15d40ca807b0d761af457e850711320a7425c817d0f02035410e87bb006e089408581c50dba1d1437a421d86560ca405f821d1fa203bc056441383d6086c128c5570731086e28384a883d71af4058890d012e01ec2838899064a0c7c12d8805031218144c981eb043607f406b825105ee145c20980c301ed145e35d90c488271aec35e8afd0aae15345f3849f0eb90bde35d845f05e717ec30e42518d7a02c44868507113207f406b809700f61aec57e85570a9a157c2ba85730c3a117c24d8ae701fa094210dc6bd15fe0b5c058890d012e01ec35d8afd0a0e226414e84b902fa1e043588325062e068c4fc82f704360c3438986c30e9e1964313815f050908f6020800c83d71af457f899305ae02c4486809700f61aec57e850711320a7425c817d00961e043588557064a0c5c1cc8a9d0d9a) (ReplayFast.packedGroup 6 0xcac2ab83250316045c44f41c7883615ec25a870e83171aec123861f0bee062c17b862505a22c0414b817b009a12e40648bbb0af62a8c19f8abf0f4a143c20c80d5038e04220b1c28502c50a3e5dd8c4708a2320210ec6bb0aae153424e8225149e190422c416388b2293a0a8c54d081500ee01d8aa280f71aec58085570a9a0c9418b849f050a2bb40fe862d01ba2f9a02bc07b06621fec02b40e9892203e2057c6bd015e018a02bc31f0aa60cac0ad86bb064a0c5c02b81fd02a20a1411285f70c3a1114074881316c903a62a9841d063e0cac0ad815101d20cc402b81fd064a0c5c20982850bee08942b486bb0c7a187419f821d07520f9c2d3832901821af42ca81630aae044c302828f05e212a4028840f007225e2254c04d0d7623543b888be85e31e54178878c881f107418f85530656056c074841300ae07f402686bb132e22ac0658989067e25e42bd8b3b100a1ff2147c8190faa01443c540e986560c942ab8113063e154c0ad86bd0652018c2e482b9177a2f845b480e901822cfc080878a82a3107403d86bd0a9a0cac18b80c705ee104c03185c905722da462483c318ea13d409d840f02ed015e20e825d051e015c17b841300c60ae40a884138aa60f941f485a105d1054635e85c91015015e12e828f06560c942ab8113063e154c0ad841d0c0a013435d854d093e054422c84a90b56015c46a8413119112a635d89971316104e316841280af097414785570a9a127c302841d063e154c195815b064a044c0a8845902fa0cc435e86bb0d62015c28b8aeb0196036c56e8be108ce1724174833f0aba0dc222cc70508262bb202bc4b9052205f402686b10aae154c28b851105b212a4065869f0af61d643af86c10d8e1d343748659029e18b44c58ad71526014402b846710060cfc3d74151809a1aec35888190faa227444f889308b20b5c28882930b5612ac0a8869e883b01ec30283310d761ac42ab85530a9a0cac1948325063e07dc2d3815b001a030c063841d0226149c3ea889d113e144416c869f0eb21b043a6853d03fa0a3c149849f1126116425586588a7b0cac192833100f60c7c1948557001a030c089855302b6107429387d502f6227c28882d903ee169c30286b10d3e1d7c36386e9029e0c5c14282250bee15a406085bd0f16014c031441d80f60cc400680c701861aec192831717b610740fe8285044a14b220ec31f06522f340fb85570a9a0974147849f1ff22f242ba81bb03121e9420e818a8a4f0c7c194833100f6003406180c702c6154c195815b03ee169c302804d0d761ac42ab854d0202149c0fe828f01b6127c5768aeb119212a4064857d142206244a745278d760c9418b8285044a17dc30e844510262cda0b1c6bb064a0c5c5d58ba31772058c2ba852703fa0a14296c5f71026111430e452784ba09bc1478bc282c72eac3fe8163174d14860be829d09720424420865c8a2f144416c869f029a1d7c258c73d0dd112a614e871e88ff17dc2b444778d7a1aec2b6859688b31aec3be441d86621aec312861f067e157c1b84419809a155c2a6832b064a0c5c24f880b02260a142d481fd0e0a2bb444f841381b62f9a207c3310d76154c1ff83b5077615742b185a106de187419f83e8879b1b2437742f1809a1aec358855706560c9408b80510f7e1f043d6878b0af612d429e42e98d7a170a076c6bd00c6172415c80ec8533013435d8a7b0afa24c2147c5f7100d08860c4818a839320142ba839906dd02c62ba81b880f71af435d85530a9a0cac194831f062e02c40248045017a056c03d806301da1e942e481890b8215742b1840b042a165c0dc87fd03fa18fc0e4822100a62d545ac826d16dd088602688c50b9e22ba0e4c04d0d761efc3c8879f0afa065c5ff40ed86520c7c5b481f701d21e3402b879481d3014c02a88aa80f70c7c2a9832b0092056c1948045017a02c4198804d0d7a1aec2ab854d062e0f9c1f282f700f611dc11085c301da187c2af85f90bee16541b884fb058a127c09e80e901e607f414c829b0af62c0450c87bf11aa227428882d901920a3c25b803903910a6e02686b10f5a22fc4398a53141205fc11480c905d10a662a6855309f60ca419580bd16ce31cc59d8b951902324c05484d90f6d0886198854d0aba102c1b740ed8c320cc42de81890ad21c1c2b885750ffa07f407687c704372ffc648826d184d03b602686bb15421efc01d896080f7154c1f383e505ee0c7c195815b0c0a0cc435d85570a9a0c9418b86250fda0d1c30e8189071a17e408b84fb058a01ec0768b0115ba1efc4b0889d0a220b6425980cb006e0a640e440ed86560c942ab8117009a1ac411084b9053a03b43e0821b0f21088602686b11116203c44f84b10536086e2be87de81db01340a289571292258c498867701962f1203dc04d0d762354453878d028a1f52026c6bd0aa60cac18f807b009a056c46940ab8b3e1a2a026c07b0d7a0cac1948325063e0c5c05580d5018241cc3dd8899009a018c0298b1102022d42057c5c905722da2026c6bb0d7a2bf41948317063e0c9405580d520e62264195807b01821eec0268aff015e181c3048ad9142e11dc54e84a90072088458840af815e1af41948317063e0c9405580d520e603b444c40af80f601342a983e507ce169c35d86bd15fa0ca418b831f064a02ac06a90731132))))) (q (q (q (ReplayFast.packedGroup 6 0x2a8c02d81c680730cac1928557022e227c02c86bb1602013401c80b71682021458c403786560c942ab8117113e017402c804d0aa60c7c0ad807311ae032c0648adf143611ac01b805100a6266455f8189067e258c23b803a806f0cdc35d8b01009a2c4405b80371546258c19f821c80bb155c02e8065072d017602e8329065602fc3e086bb16020134551857b00ca2e5459d80a916cd0196402806480e72d4458c80a916e9017e1e9804300d9017602e88d700960ca419580bf0f821aec580804d0aae0c9408b889f00be0cdc05b8aa3012e00dc4b180730445025e58a8097166102de25c841f045205fc2bd8039016e0e2436a871b0e41017e19583250aae045c44f80590aa60e4c2358aa315be00e40658b1880bb016c3c2805f01ce244402e800c81cf016c3c2832b0a9a0c5c0af817680bf089c5518329065602fc3e0805b00b21e1419585570aa615341928117113e057c0638123007211a424e8af9166e2b7c2118aec80bb0ca419580bf0f82013435e854d0086017402f84071332172455f8ad50b5a039a113c05b038e088e5ba80971765071e02c87850656155c2a98325063e045c44f8041001a031c47c825b02c32b7c0678a1a828f031c11e407391ae032c0648adf14360cfc0c48072812f15341fd8096810b01642ab8553066e115404240658a9a0ca418b8064823f13d424d4097881a2b52042c46b15bd019620682170109016e02d8aa30656155c2a68329064a0c5c05f87c100ca009c012811502ee227c4888039162a01dc10b89fe80cb013435d8b0100b62a8c2bd854d012e2e5462d806518e6101c1f98ad4812f0ca402d86bd0d76153418b859d081a42a4042cad5023e0132032c329065602fc3e0804d0d762c0402d8aa30af61e145ca8b3b0d9a02a41a283d316cd016e0a38ad50006000402686bb0aae153419483170b9e27fc10b86f1035e008c013889f149e1c3403240598d762c0402686b10c0a01642bc805b0a0e227c0be829d097219743a787510d9e025c025808501261f04114841f016e00e401b8aa312c6051c56a86f3023d051e2a6835d0819021604b804b0d762c04302805b0a0e227c14e80590af21ac425c865d0e9e1d44367817d009a01d407e87c1010a021c37c40fd8452107c05940978d762c04302805b0a0e227c14e80590af21ac425c865d0e9e1d44367817d009a0cac2ab8553063e056c46b88030f8208a420f809700ea008405980b500a2014c01c803713322afc5518963031206643124097809a016c40187c10a0e227c2a68329062e025c07e80250046103410b86f8823f173c4ff40fd81fa02a45ba810116f103f65a8810116a5025e40187c1009a107c18f85530656056c46b86bb16021814283889f053a01642bc86b1097219743aa873d0dbe1d3c3a8873702fa153418b8b1516222c64085814701aa151c0bb81611221016e2ab805b01fa025c1c981c700ad025e35d8b0106560c942ab8117113e12e414e860500b215e4358865d0eaa1cf436f817d01fa0354085805b0aa60ca418f811f067e2afc0e3815b0182235c3e08097006e014c50d8963043b062405741c78f0a057a08fc7850d62181402c857906560c942ab8117113e1aec58080fd01aa14842a9831f15be0d24065880111ad03f602d8059023e11dc07e835915aa013402c81cf0b9e409c4ff40fd80b2047c2b6832b064a155c08b889f0d7603f208fc05b06560c942ab8117113e0e4c17b811e82c71aec2b5863c823f155c2a6849d0d76087407ec07b011317dc31e407b864a0c5c0b1405b8d762c04302832b064a155c08b889f053a01642bc86b1097219743aa873d0dbe1d3c3a887130d7a153418b8aa30b3a16542af856b0ada15bc30f8189133220a414187f5149e0ae455f805b00cb128c22c405b949e013411186bb1602227c25c829d02fa1e14358832b0aae153419480d5021600e43e080c1017e016c032800d11ae031416a849b05a6022407e40598d762c043c2804d0656155c2a98325063e01640ad8041023e045c44f807b154615ec5dd8b3b02020bc203dc6bb16020cac1928557022e227c25c829d023e0c7c2a9805902b6012c02086050f0a01343588399072e0cdc17b800d0232048c061891115f201ec31385f70ae2196430e863d0e9a0cfc1ac875b157e2b5439184170a0240e20a2cc5b17be11ec640411f8a0e227c35d8b01009a0cac2ab8329023e2a8c113839712c600840a2818b817e1f0202cc6bb16020134195832900b2141c44f811f03162a8c06082270f8205144b1418b80b2141c44f800111ae0cac2ab83290316047c551839705a2008405f806c823f141c44f818b066e1aec580829d0c0a0134358832b065215ec0e38bbb007204043e0811f17bd062e195855706520e643b98aa30f821b3401080be80b31aec5808785009a0cac2ab8329064a016408b8399113e2a8c3b9857b0d9a1f045dd818b1676015c05f8101007e40545ef418b8aae154c233828f15bd016602c8aa3009a1aec580857b17761e14195855706520c9408b8b3b113e00e408087c117be030405f80c31fa101660c58a1b11ae1aec5808785009a0cac2ab8325022e0e5c44f805705a2029c0c489630afa05145dd8b3b0f82040402c82f18ff62f7a168c2f70d76154c2a6833f07a62b7c30e80cb0bf22ee45e28bb709f6136457c418b91ae) (ReplayFast.packedGroup 6 0x31ac2ab854d09462fa433cc48104de28c233bc18b0aea01742ab854d064a0c5c28084a3050a02ba32ecc9306e614fa057c6bb015d0bc62ba82f1194114fe35e86bb13b627642bd89c08a1f15d402e85570a9a07e428084a30a1e14fc35d822502b61a840fe8ad30c5a2b1a2c6cbdf184e1a84404453f8aea01740fc85010a1e0bc67fb82f08a7b1aec3e38ad285e30c7c18b82c518620af40b082f1192d143e2a6855709461af46508c6b06e62fa424084a9958e173456040858072017435d85570a9a0ca4192831704220214254856d080a140425182890a1e14f4057c0af0a7e18ac31489a48a7f1aec05781fd0c5a27ba29ec325062e017428082891fee0d3c4d0450f8a1e11da293c481158d143e18f8317058a08040ad86a117d60af45304501803a05ac05244a9810a12a4280850f06520c5c10886bb0d42148602689fd0a2f15f4284891e8a1f0ca418b8211010a12a428086bd064a0c7c18b82c5050630c415e89bf1372267c2e585db02c20b52280cc910d420c9418b8283043607f2254c477106a0c5c042831f058a14241008beb0d420af414c44778402301a042cc09040232846048085186500e62af855d0d7a1aec2ab8329062e2e840a88b9f042a1a8402684590402056c5be8ad30ade15d45ca80390bb615ec30e8b9915121f3c2e04459809a157c2ae86bd0d7627f44ef83f1171215b45ca80390bb615f45cc87d7123d10d62bd894c88472ff41368c22883b01742b0855f0aae15340638443028605ac25144199936321c17b8c4c882731cc0e08b34881f2bec4ad858115350e262ab839682c3157435e816085e31af41d081df0b5e16b453a42d59802325c1368c2885a707f450e8673143d0b4623c8c22857319e433b8036851f072456586751591089e1f88c5e8447093c2e1421d8ac20d120e4ca5b14c219cc52f40c980c6295c3398a5480bb0ca40648075062e085402e855d0d7a154c020804916c6054410281c90b860f9c63a902903d204220e4c0c9038f08141274163806e27cc33b89be826f172c3ce807911c504264b485cb12cd039e5aa81e918010176064807506520c5c1cd8163042a0104073805d026e0724102810913be277433989d6838b08744c341378082157435e8329063e07dc2e083bd03920e8202ec0c900ea0ca41958041017a039c18b839b042a058c2ae86bd024e04dc0e385c300ba072410e8109038a076433a89dc843b1af44c285cd12cd07261fb80c8838f133c020855d0d7a0ca418f8ff303ed071610289b2831715342ba840482c70e6c022815082c317041de83a08193011406480491719032602280c8822b25cc33a898e819304541948317042a01042ae86bd0b862e641cd855301920f9c5a5820103d20f1c4b2411580820e6c2ae86bd0aa60ca418f81f70b820ef41f280450229056e2e885cf0099045635d8329062e08540738ba107460e8426c83f117222e2417b856d0aea15c45be8b9f0072080435089fc8193154c2ae86bd0b860f9c2a68b4b171a2df45cc8575078e102c5c483f1019104265b8855d0d7a154c2e183e719320f1c06440e78abe157434381370d09032603186bd154a172c4bd85ab154d02de4e08a890b9a2a1205ac14b0f5502be4d58fdf13d9025e2ea857d0c65021613681a080f714542ad40658306056a02dc54907cd016625e85370ab5014e02183b4806f019402c8325063e155c029855308d62b7c35d8b0100b60cac1928557022e227c02c80370f0a2d045df810117c600740af406580a61aec580804d0d7a0cac2ab8329063e03043e08065157e02140fb807b0732170455185a10af631cc62383c316cd021655f899900aa02ba03dc57900ca2afc194832b01821f040bf8053006e01d402686bd0d620c5c2d387e90b821d1c40285a10e7a084436989ff01fa20bc1e1820117f50196194832b0182014c01b87850aae154c18b83e507d2011c032802107fe027c0e4821080e720141cc40658b4e0134194832b01821f0420f822902fe014c01b80750d762c043588557062e0e4c551857b0d9a1fa4402874704221cf44ff86d3105e20c41bc80b480a700dc022805280bb154c194831f03ee0f9c0764053806e01643c2832b0aae0c9418f805d001a007c00e8115113e096c4158053143609345e681011649014e1958325006e00742ab8115113e007c02980510af21aec580854d062e0a04527806501b62bb424e84a30ad63fd2032c4b9053a05f43588109179a2f2436f826d0e7a1d5432d405d80ba014c02c86bb16020cac2ab8325063e2efc08b889f00e6019202ec00300a60cac2ab8553064a0c7c02e8117113e01cc56f80cb11ae071c0ad407380b2155c2a98469086a10c4062816300f5017602980590f0a1af435d832b0aae154c19283470b2a11a42b58431018a01ec089889e80a7017402986bb160201342ab857b072e2a8a029c03700421e1408780590656155c2a98325063e030c063811300a6096c2348161113d017602c8c8d064a0c7c5dd825b184e093450d40518d7a1aec2b68ffe807715c4028403997362e543258b9e806f0cac194818b00ba016435d8b010aae154c192831f006e012c01c8aa300762efc029838d08d6019656f805b8c16096c50d405380b22efc35d8b010aae154c192831f038a15c412d8a1b0c162b7c23480518bfe3f5a01dc04b0072)) (q (ReplayFast.packedGroup 6 0x24e2209c571062e0c94141856d06be12441a7850f08261632372c6bb009a2bdc2be89568dc7154c2a686df818e13ea169c2d3057207f4169867514891b7635e804d15e219d453646d5899e10aa368c6910cf919fe35e80b68cbb2a4c54586731521150e350867e8a2f1af435d8a9515de16044a841138d7a1aec089450f9812324c20984a9986609ac5f44459803a1b7a112c46d0da619020c5cad313b6173456641358d7a12a44ea408583162e8201cc329062e04d42b982110ae215ac2af855d00721a1402e86bb0aae153427c84f7080a02142808225093a1902042c54d080a1af45be8b95171202145c6441d946218ac56143658d7a1aec571862b14790bc635e82f082c3119c30e415183f2078209ac1510aea157c2ae80390d0a133c343805d0ac204d427b8543173e2e2428b8b9082a3157c2ae80390d0a1a1c0a88161004215b4194831704220174192828302660294284835b06ca1b7c1a78413106a02bc64841618aba157c342805d06520c5c10886bd0a9a0c9414184f9080a14041a781fd146605844d08ff718f90d3e2878bc9069e09bc5f541518abe157401c8685099e0ca41928317041e2df45cf84a709f22e445c6815105062e04136842b040211643149000881f1af435d840e85e3252c80b8a8c85ab1af435d86e285a315f42bf89c685370d5c62d411f964200445d2411393ea246c2c089c4807300e402e85610aba0ca41928317022615d42b882110506047c36a818b862e0c941418b7d173e2e0435087f6823f15c42ba805d0ac215742ab854d17420bc465083ff015e0eec28084f5093d044e18f8317058a00e419282d50ae6197408981b1050a062c5cf8b810dca1a8415e89be822700e418f8317058a0b5432e85730ade155c2a68113023e007c20e849b0dbe163414d81a70dba1a8414c86d1057a0b4460b46dd8aae153424d86bd0d76319c6188c8717ce0af423d8a69125615f4533429b8aae153424d80af0dba319c6438be708f626d208fc329062e085408f8b9e822700e418f8317058a0b5432e85730ade1af42ab854d03f21b9400f841d036a126c36f858d02261a842e68c671862321c5f382bd08f6299a089c5730ade157435e832b0aae154c1948325063e01340fe85db101617042e183d107b20e440c4811300ca0304366829a8b1b163464846e58a9a10345c082bd0db519762b98325062e2e84619865d03160a1232ec573083a155c2a6849b003e15bc64986df0dca197236fc0c302d603fa368c6bb009a2bac2be894e8cbb328463586bd0aae15342518be9090209bc51e42d5863e0c5c16280390d7a153419482110dd60b54112818b16fa10345c08201057a197216ac039063e0c5c162832904221bac16a856b0d9e1af435d86d10dba26ec4dc857d0a12244a36ec55d0d7a0ae415e86dd0cea27dc4f885cb0bb6277461483a70b811b762ae86bd0d76155c02689fd0bb615ec36e8c288da31aec16a864100720c7c18b82c506520844375856b0d9e1af42ab854d04022df45f582bd0dbe173453a867314da13d40c5849c8d9f1aec6138bff106a0af44df89bd137619cc4db84f51902401480442d580720c7c18b82c506520844375832505061b3c08f8c31057a0b54361411f8aae153435080af023e058a367c317064a0a0c1948211063e0b1401c805d08ee08043508b7d17d61b440fe82bd04de1b3c5e483a7018605ac0a146eb80ba15845d08c0905e230cc37786eb0ad6324c35e86e5135209ac0c58be88dcb157435e86e48dbb1b744e446ef8aae1534192831705063284057849b083b13d420e46eb844a1ba60618fd28dcb176c64c85c107a20f64627801716e11b8e4f689190afa27aa36ec6dd0b811b7e2bc86bb0aae013453d86d10bb615ec22b8a530dbb0f441c846db82b61af452e85cd14c11b561ff802107760294096800c8da7097412246d1809a00dc2ae86bd0b82018c2d4845685ab0c5c19282830aba1af44df89bd1372267c33989b7074e17044d885a905a91b3e36184770d42056c53046c38d7a19764d98527937e172c4dc451788f210aa209c6bd0d76104c80c8a250afa289a287c34f04da09cc5e644138d7a1aec49289270af6248a0c5c01d0d8500e602e855d0d7a00e45c68c7f082615bc2ba8573031631cc63e86a1009a176c63a85c303c6143c0ed82bd1835143e63e8c530aae15340fc815b0a022f5c251852688271af435d8329062e08445fd82010a1e15ac2b88c730a120e242098915123615ec48e450f97f608041948317042231fc02e86bb18fa1a8402689fd02c215b428b8c7282c3155c2a68325062e101428084a3051202ba01cc54d007215ac2b98571080a0584287865c8d9726e433a89f68d93277c4ee86c78ce60e9232ec05d06520c5c2b982110a9a15c420285010ad60c7c16283890cba1b0429f83f117ee2f4c1308c168d83153420287e30cef309c15e89b28a7b25144a3857b1269143e2b982f10ad620d418b85710d7a0c7c1628509071208040ad8beb0a7a0af42e68a5c85e30804604416186520c5c10886bd172a2df45c4808584020fc44ec85db02c22e6201cc039010a15bc2ba818b003e143c17886770362069c36046c58d421762360c5570a9a0c7c18b82c50d86128c360858d0d420a6415e8c17179a0fc429346c186e61b0461946c3818601742b0800c8d83) (ReplayFast.packedGroup 6 0xe84399c3750e630ef41a240d381a6090238cc3310e311cbe26790208e3300940af46b987e60d5a359c4cf0d1d024619a809085df0bbc49b42cb85de0b2a09bc5d1026d07ae35a81ea8a831adc2a0432b8e320caa23ac04908e90d961b2804c843f1ae410f46af8d7641e20a7c17b029d05360bd814c8cb31acc357417f8d6e1962059c17f016517a635c85e8821b05f4086410b82fa042a34dc6b50d351a7e35a869e8d3b1ad434e472d8e7a1cc2376c73d0dd91c963a2872480371d6c00d472b8eb61cba394c7650e59151e39f85468e471ce42a347178e6a151a35fc7330a8d0c3638b830c80371afc00d4721865e3f420b2c17902c9059e0bc816682d305e40b444138b46104a38fc6bb20fd014e199805281fb05fc07e4149804a052238ec0390ff1094e19782528333130c0cc471b82b640aa060c187018102ee0c380ba817f061c05f4345865e0d1205ec18701791c6601c8ff4876f0ccc1db4177830205da2f9c6bd0be517c635e85f08bdb1af42f64349865e0d2221fc335087d10f619a843c88770cd421d4341865e0d021b8c33106e10db6198836c86df0cc41b74441866a1102221c33508850ece19983b287770ccc1dd4117830a045a088c18502210ed619983b487730ccc1dc47158b423ff2337c6bb0cdd19b635d866c8cd71aec33546698d7619a2389c0c51f9d1c461868547217a1c62387c30d0e361c620b5c16b01391c3601080ac8de7030c0b583428a03011428042199e76176c79e421384260c4c10c429b8536056c05746c398fa11e463746c188f60d5a33bc3fb20250a6e1af86bb0535191635d804d15a615ec54445778dde0fc45c6428f804603fa0e4c1c905720a3a26dc04d0d7a136a29ec6911919136e52e8675159d12a66338c5b18d61b3c253c6a100991076598800f16c1104e27c85fd0d090cae01c86bb0aae153419283170502127432242c786ee0cf20d6c60d15d104d601c901e80bb12041ab403986520c9401c805d0ada15d40eb405d807204d402e8561058e06b426d430b8db61b0a163c2c7065615e418543899366277c4ee89a10cea12a4604436991da01e43d1430b86520c2c01c435f8d76097c7ee81fc84bf18a43178a34807300e403a854d06520c7c18b825f0ade15d42068215058e0b141af86c10226107433b8c9286bf081401c425f826a00e403a8329064a0c5c107835f058e0cac2b685710826081412f42c7826a157c2ae82c6865700e4102854d00ea10341948317041e04d402e85610aba0c9418f82c508ea1bbc4ef89dd136614f433a856b19420a0c195435f86520c5c01c8075041e04d42ae831f06be0814089838906b615c461884a7058a0da4650438986520c5c01c8075041e0814089857907110d7e1948317007201d410783250c4e0a0c2bb820502260d7c05745778c4e15e42bb46cf8bb6317a360c5750ade0e2232dc64b0c69099635e82650cb616042be8a848cb71af435d8acd0afe2a1a29ec0390dde04d42ae84a719261b1c639447589ea0eea195c9a10d76277c31589da85ab13cc342413585aa04d42ba856d0a110b5601c81350aea081403a83170652085c2b8856d00ba15842ae832b05aa324432d83f718fa0eec27c8ca10e1a30c41b4c2bd0d850b5609a856d0aea15c401c8075062e0ca410b82d5040a0cac29e86bb17fe301c32d847506d1196e35e86bb122e276c2be89d88a7b00e409a8575040a0b542368075062e0ca410b80af04ba3fea23ac6bd0d7618a42e589f486d301344fe857d123d0cae01c81350aea081416a846d00ea0c5c19482170ae215b41ad811317fe324429e80ae85ab04d42ba83290ada0c940eb82d485e30cac2a68317018605da16ac039026a08142b8805d0ac2155c2a682d506d21fec24f42d5807201d42ba83170652085c2b8856d064a0b5412fcc91050602ba09ac03900ea155c2a68329062e097c2b785730936085409a86fb040a0bc41fd8c67015e06ac1c4811285e300e412f8573026a08142b786fb06520c5c03a82150a9a10342ab83970a7d04d6194825f062e00e403a82150aae15342b9849b081a04d417881ab02b60fec0578c6685e3153401c807504be10342ab857309360ca418b8215026a15bc20e839705e110761fd8c5a85371074563425f807201d42af855d0d761534194831704be15ac2068217040a11d4343870d0dde0e24284829b0a7e11b45ff86410a7b09740d044758072097c1028075062e0ca410b856b063e0b141c485090226324c36786c082271aec08942658d7a1aec29e425f807201d435d86b10aae15341948325062e126c1418577081a085c2bc8205015e319c6038c31190e0fec4ea89a113be276c237847504be0994379865b0ce21d3c35787510ed11c362af855d063e0c5c162870789f21a12382c1bf033910d663584351941143e2878c068e031af45608ac50b56260a37dcc5b192211e464045178d76145a37cc3fb17ed0a6e01c820500ea0c5c19482170a9a103435e86bb13b2276c48b857d05351bd62be8c928de700e40ff89dd13be328433a90228227044c168891d0af6245228bc51712a615ec49d46f18d7a27642d589dc8a1f2fdc23c8bfc85e31aec178850e8ddf0fdc1fd8c528dd72fdc1398bd280ef1e8c03b88ec886b11e464442f18d760bc480b84348b1b1af403185cd14f9143e1788a8f0afa))) (q (q (ReplayFast.packedGroup 6 0x6440f1824703ba09043ef83c1115e030c486483f839e23140dd8191053e0c0c142480997be2f74196480182de083405242cf8982045a15bc2b7059e20040f1818f039e064c12381e9065e030c40488db048209b413788d69013078c0c781cf037e064c1238809107e183c794888588f23f3241fc929048609040ec826f114e0fc476a480183ba07e410087df118a0ef41a48345088a0e344428801084d0b3e15b832f059e00322e9c20112450b3e4b08041008a0b3c0f181e9031e06fc0e7860f1ae10b3e0ee81f904021f7c46283c71ae10ade15b85d3059d183e100819c8ba7078c0c781bf03ce07942e98c211ede30742ed87950b0a0e1c2d883a10746194c328850307ea0fb438845d383c6063c0df81e703ca0cbc26a82eb0bb6210c3ca8585070e16c41ba83a107461adc32986510a060d1c1f883ed088a1c4445f8c1285d73a140088d20859f0bac15b867103be077410181fb0fbe0ef41a28375069211141e290330186174c7b78c1d0bb6183c2c185b30ca60b3c41f45d3884e10a423e839d0ba63baa175c2b712c20cbc00682eb03d21d8602080451ae50bae19782eb00190ade46482b703c6258c0c98247048209bc197800d0186259215bc32f1192003433881df03ba0ad415b81fb0fbe030c3b0483f8d361f6441f496788fa109a3b0c3bd068a0dd41a48445078a40cc4b389690bb6210c30785830b6606fc329869b03221d84123870f048209bc5ec49699d6e00446a94967884e10a423e839d12ca174e2ed85830c52174a4b2ce5f002233ea464c8c905d7077410082ea919301044b081e912c601146be42eb808207743ef83c72066258419b8045119235ec6be8d7116920d2c2ba82ea91930f1c02288c91af5258e0f187950326208c12381d904850bae26a82eb08e2215a4b0c3f712bb08144adc8a703b9255e0ff892092a707a40ef4951866a1a2c37b838d0a6e0d1c1a2843108ba0f9c390840a929f1b4c0de494d83c6064c12383bd0b5e252e1a484450c292526300833508be0d1c38f861c928f13dc06382768f3f078c3cf4943866a3c9c6d68e13007e003412280c5121925060c6893f86360c8412d493d8236051c6b8493b846607da0a3c335028d046e19a811a81733f8c05c81d692730b84115832c926f06841368f52926b34340088e709263192c2c4468d8bf21a32495cd0500263c9a494c26d0481249e73f80191e9d248e136819a92431c1448fc24f031d24762aa8183030e0f8c0364919846e17c248bc247032124561368913833e06fc488476388f21d8a488c85b032123162b788c4921b3c9c1378ed29203396c0088cf491e71f1c69788ed86fa0d4a471c0131a19236e68f80111d052366281871091af36c40af8ed891ab38a400c8df291a711e41aa48c9877a0d24222832f084e11e423e8d7702be381a404c56d101123160e781b891870a9c0eb48bf8742109c1f588b788da0db2457c3c7078222ae6d68fd11c25229e1d085ad0bad22961e0834b0bb6210c2c28375096a0dbc28683eb0d56174a44fc3eb0ba202b4236863691330dd4421488f998e00446f9488d8042222e66080111bd922261f8805c910b3ce41f8805d01863b62441c601088210fc24184e090ff0a94335487b9a7e0044751487987e61cd2145c25d0c650a1e1458311050d1cd639a835290e709bc122487188da0d52437c45f025d21ae0e0819e90d311741a4486788ba1dca432c2af0cd5218e1de834889d30dd41a244e189c213a42ad4861871a0d1242ec45f069109de300844284c70dd41b741038ade074413b81ba81c30efc1e2885703ca079c2d684d5070e109c2158449073a1afc38885d71036098c081820502ce038242dc247048121661f883a090af07740ef81f9056606f412e86370ba221141d24853848e1892427c1bf1085212e1d1881903bd212636a8688908b133c34448438bb6161a420c13b030605542ad482b86ea0cf2414c5b50b62079c34d48238746078440cc4cf101f0acc344468b8ada0e341b746898d16158c34445018a021bcc278840490130e341b783eb0e620e823c2c20503b9135626a83f507491bde2b687848a1b176c175838703ca079c0e1c3c503850e1e10186ad0ba90bae2ed81df03ba16cc2da82eb03f6143416781c3877e1c4439186530dee160c2c281c3070d20060ee847908fa081470a8ed50ff30cbc37447f786ea0d423f4c3f106a11f7e1d085cf0b691f6e0ff87d784e606823eac6ed06191cbe7148ef30de61cbc2804785871a0dc23b1c7630f0a04ba3e7c39d08551f1e1e083a08f8304bc1a284bb0a32156a3dfc3750f77111409747b786fa0d523d7c3a308521eb61de87ab888a0d223d2c3bd0f0a0d223cac1e30f2a1e7e0df818e8f3b09740df81ba8f2b0ef42d6834506ea161a307c3bd06920d1422283750c1d1e4632586128f1b0fcc1d0478b8ec60d123c2c445084d1df6150828485830b043be425784ae07340c84781849a09023bec2c306591dde0e581b88ee70f741a44771860a05da3b4ccb50ecb00446c7476386ea0d523aec2470c411d6e12e81bc8eb30e9423683eb01591d5e22984268ea30dd41f5836e8e9f1ba477c474d80820cbc006474b865e207a3a2c2dd03ed1cfe2f381e50b691cf612181df048e078c0c947399cda1cde0088d088c1f192c30785a90b051ba602286e88e6b) (ReplayFast.packedGroup 6 0x101410f85408bd308040ee454198a631cc2ab8b35072e0df42f4453f877a172204fc803013d087e04a854d080a155c10f841b872e17a210fc0950a9a10141ba882107e2087c29f86c90fbe324a10fc82107e219fc2a68095080a00e438d8839106a08145ca801f0372087c026874b1051087e0fd8203160e1c6c2d386bb0d62155c192841b0b9a087c56987490e821d0c3ec90b30a82283c0c48117130e221c16b829d0e1d20a6649831f062e20a241cc54d012a101438d882107e20dd433f811306fa19142e6874b0d8e2d1a3a5c6bb0d7a2b3419780390aae15342cf85c30e9615a430085fd0312126c5068ac10c1218a464d482186ea19fc197854d012a101401c86bd0d76316c410853f0c8a173456688390b3e1d2c2b48c630bfa192c6334839863e0c5c6358829858a136a410c6bd02b61f3c2bd804d13ee1f7c635880f8cea07823efc6bd0b3e088a3e7c15b0d7a1aec4fa85cb13f91d862cf881e8e8f31cc6298377187919fe2ab83910a9a0254202867e8e2b154c1f285c084cb31ac627837719250426132810912d909960ad86bd130a17344c340eb8b42010c1ec83b6812b03ac04a85570e2a0e4433f41138226056c132467f8d9a17a635e867f02b627142e589c881d71c5401c86bd0d76155c1c98594812b0ccc35e85a10b8617042a6840d008e1c5404a858d001a00e42b481e307d60c9418b85e9037a0974366850b013603ac14285fd06a6305c3e68c6a8bd317a434fc83103b917a61a9883903b9163600f8508812b168434f80950b1a17a4623469f8d7a17022f4c3d9002e2d9a2c6c55707221a7204ac039012a06e42ab83910bd22fc45ff8bf702260ddc2c683d9002e2d5204ac5570722153420683eb003e025400e86cd0d3e0d4c5fb469f8aae0c948248329063e0c5c34e8809106a237c0d080d710411a7610081128bd3168435e83bd0b81107e2d083b6845308a420f82d90a2205ec3af87470d3a1a7c2f486570d520c323adc2a50cd91cbe023800c8d6b0b940fb46ab804e06f2109c213042a009c11681ba8a1b0ab408b44d5871604ba1c2c5db0b690ade5c18b850ab502e605c80e112c20adc0ee81e912420cd406388aa856f258410082b70fbe07a40ec8942856f0cd406388ae8173038405c895b07ee07740f489211279079e30084f7018e110205cc0b9040a080407081e707e2046c70a41e781c202e410083a50742133c1de885d03ce253440781de83cf1cd479f40b98736169c0708951040a08040fc86710c4e079c1d087df07460fac1fa83ed0b9e078c0f485b1031e064c28181bf054e0adc4a48385088e02e46d944478c9616121c2c5b10d6a3d2c4148c03108616143af84b50e750ade3138e17129216143258e1883cf0f1c49e40e181c2079c131c1cf118a07e448f4219814a027411780c083cf079c10c838711c508660f382b71e66080449b41e784320f041d184cf03ce203c0f041e784320f041d184d10f8e0fc400c84d501c2080410181fb0fbe173c0f385b10d6a39b42e883ed07d615b444f80ad08da109c3188013088e0a4c58f871084330adc10c81dd114e0fc413189211e61098e10c81dd114e0fac070856d015a11b40ee88a703c20acc1c24219856e08040f2cd07002239aa070c0e10432098c1e088230f8e0fc400981e51a79098e10c82b701c23e2c6208c3f0bb61aac2eb882307d60fc41fa850d1eea19442ba82630b051aae61f8c4104d23dd41f888f284d307e42ba81bd037209740df889f114a0e8210cc2b701c208641e08269104508667c58c41187e3ccc2ed82010baa175c41186ab07e21434328821884d3080447142198b0a070469741e58aea227c0e1c1f90eb5038610c82b704d2038439781c3114e0fc441183c11e9d070e070872f03ce07940fc820303860e841f889268a03006473f41c38782070c1f88f4e83870f040f184d5074a133c0e1855d0abe00e40c9818f0d1e0a9c0e58c0d0581070e0dc81bf110a070a070c5750a0203840f088a705660fac056846d070b1f3c42283a281c314040f48575066225842d3862703f207640dc81bd039a072c3b085f5001a030c14282c301c20e842e885cf14ed03861e08ee31816303c73e847d01c109a610c84d5056e22fc39781e303ca079c0c78193037e091c120824304d2076445383f11046070e1e085ad18723ddc61a8d2b10860e140e1472f92c207740ef885703f21f7c159855d0abe0f0446483f1073a1cbc46bc47d0855232635983a490af25840ee81df10ae07e43ef82b308f211f41e0872e917f086415b85750a0211c445383eb015a0dbc3a7c4bd073114062ba833112c2077442b81f90fbe11b423e81b907820dc40df837510861d3c717447183f207644a7421984320adc49583878402248210cc2b7117e245426a85a70a0206fc46483f107da3cec7988bf317ea086423888430b0a0f042d8838703ca079c1bf865311b20e8a464c4d520262322280c9610736063c0c881e3048e07740ef824103f21f7c15983c11c26140448648bf856e22fc0df85d306620d2c26a8961119211c40f18193048e0904121826f03b2235c061890d0032395246bc8af104511c626a81dd20661f7c1e0839d17da3cd421584710a1923263e383a117da2fbc79a85db1086161425a850c917f22fc100892903ba091c0f1818c917f0cc44b082b7031e)) (q (ReplayFast.packedGroup 6 0x1cc04a8331007215a2169c44f084d0aee227842480ef1c74140405780ee015c0398095066200e42b4859f056f313c0098b4684430784101c15b074902ae05581dc83fb1af4365416382b6173426d40858dba173404289b68157078c29f40918042046a042c5cd010901de338831f062e0b14039809500ee0b4c6188c7d057a0adc1b340778c4e015c04a8325062e01dc1418285004e2014338831f062e0b1401c85570aa615341cc836f06e2102c07980ef092213ec1a14077812a0cc403980390ad219c418f8317058a189c35085530a9a1aac0fe834f012213ec110816280af025401c8325062e0bc4313807701560974141802703721a8410180570f9a30b202bc073012a1af435d861f00ae06241ef85c88157025401c86ab05e201dc15d8095066201cc01c85690d4202ac110c15b0402088203bc2f10c4e0aec04a833100e600e42b4859f0d7a1aec61983ab0d5601dc6048201135626a42be85d287570bc404a833100e600e42b4859f0c4e0c9418b825d05060a141d58203193a0bdc1fa420385e2189c10143f5804e31fc18f8317058a00e42a9854d09f63224379840b015a11b41ae43ab98fe0c7c18b82c50072154c2a683eb07ee05245d084fb0de50bc604a833100e600e42b4859f05e20e265a3801117890d763d283a085e302541988073007215a42cf831f062e0b141788c3118fa0af41ae825d0d56301c10083678756087a1aec2f10f9a30c2178c073012a0b4e403825d05a61f3460d42d380e6025440380390d7618f4236825d0076081c3e68c22857702541988073007215a42cf831f062e0b1402886bb18e6324c15d8c91007618f4640846d040d0aee04a8051184e324c15e8c730d4226fc15bc15b043d08862cf8c09043e2fea0c5c7cf0d7a1aec0c5420789b210aa101c095066201cc01c85690b3e0144101822118fa081c63f4221812a0cc403980390ad2167c35e82211942192c3e783a10c660ef42e481e303ba1734274858284431af41038b0b043e056c3e783f503c2195c32a82bb044219d4114c5cb13ed0886358804d006e178c2f086930d2a1c4210fc6bd07420e941de82b920aa1722103c64b0d4218ca101c0390d622c1c6398c9119261a8402680370d261a5431986370c9e1934236820307d60fdc05680211729080e1d083a50d8a105c26b820303f61c42039c6bd0ac617041de820702b601cc1e883a1013f2cd40088bb680e71af42b185c30b82154c10f80950442009c10380730d7a158c2e085570aa615341ec809f040a0ada110c20700e620bc35e85630b820f44103815b077a0884100820684430e845fd42078d7a158c11140ab80a21aec29040858cea27c203bcc09194209b461940738d7a158c2e185c1012a155c2a68325062e01cc0018021004a009c8128177209202ac300803b050a0d3c04281fd026e01dc10389a108160e9c1b3843c840f07f40128557064a4124010854d062e05dc01386bd040e28cc2e68bc906ce08a451e4077862e0c94142834f03fa180435e842f0866088403b82070b9a2f24114c85101b223ba110c1fd135a269c0578673194102ae04a8073004e008411083370d7a158c2e080390d76155c2a9854d08ca02ac114874113c627944f382d313d2102c1d3835d13c216544e186730af6324a114c22105e102ae2a983370aae0884232809500e6009419280270d7a0c5c2fe8285069e07f41788a390b9a268a039c221066e1af42b185c30b8202542d386bb0d62155c2a9831f0c1e0e6c1ec87d900e619c4300846501560e9c1ff902500ca0bc44f489e313ca279c45689e10f36141411485250e5a1372178c2f10eda3212178c44f08aa2ee2055c0730c1e158c05586810ff902ae27c80aa85a71af44f489e30b96274a039c7d90d7a158c2e0860f07b2088419b85c3012a0cc401c854d063e0c5c16288290312027c812807300760b4c17880ad0c7612643558177071220843e784cf07561bf421c80370c12267221cc6bd026e172c5c889f72006266a1d5c6bd0a4d0bc618f8317058a0e9c1d5800d09fa0bc409e42d3863e0c5c16280390a9a0dc41b78499074e05dc27e813c80e7158c19880390c0601cc1b8836f08721d2a039c55700e60c7c18b82c506620c941418475074e0eac1ac800d015e0314650834f05a520a618f8221064a3faa410c56306b21ff602483ba8fb31af42b185c10c1e0f641108337012a027c3ec80390aae1d0440286ab07320dc431d85410922180a3ecc0950c1e1af42b185c107b2027c19b83310072155c19283170bfa1d043558285100a0e641b8836f01de1d2a04fc04707fe027a3a9cc870d423222307c3370d7a158c2e085530b1e0f92110c3370d7a158c2e185c10aa6087c35e85630b820f642fb85f9066e170c0f180950442183c1a7802500ae00645e286a11785088601c8027044206e23a5c3ab001919fe64986a11921183e3fe81dd03fa1af41028a3307fe02122a0c325062e0a1210fc1f507c9025610f8805012910761f88352812b025410f85410c1e107409a40958a82183c04a841d0a9a101441887df0cfd10761f8841c8e930fdc1f88b888e8704d433f4741840a08045be467f90621b24635460f8d761af401c821f0b2a1af42ab839307be1d4a2a0c0950a82087a084c6bd0211150635d86bd0072165c0df88050c1e2fea10fc0950a9a) (q (ReplayFast.packedGroup 6 0x96c509413386ea04a61a2811d987a0e0459a407386ea015c35e86bb0aa615343388073009a088423286750ce61a5c34c8691023a04a409983e3156213ec0b083a305e631e20b0c6bd0aa6015c1f1854d156213ec02680390d7610cc145863d155a18a41d18c7c826704bc0b08133088a0cdc17b816508da10941d18c6e82cb013401c86bd0d762b843148089085210620b0c6710aa6153427d82f702670e8c63c4129809a015c35e86bb0aa62bbc5398ab5025204cc1f383e3119e242c025812f05f614bc0a7828b0dc2141c571881b112a03640b2411d88ca01cc02686750ce21af435d811d05da29ca08ec37500e60ef42328345009a04742958161009a1b1c61e4161844215e41ba8073077a11941a2804d023a1a8c3f386910d76155c2a983c10e8e31e401d85f702c104761108375077a11941a28297096a105434b86b10e2e047481a817e852f2c0c1e08b0482ff19c41ba80730442013423286730d2e1a640bf8691052e0e041e08b34852f154c2a684fb009a00e435e86bb187a312c1e385fb0c3a053c145863d118e18a43f3417f877a1af44658345029e0f241e38c3c823b08842328697096a1ac420a86bf10361cec2c085af077a1a44039804d0ce619c41ba86bd0aae154c2a6817f052e13ec36e8345023a1f9c48486a50c52059457080d5093d0a5e2328221077a01cc026867306ea1af42ab854d064a0c5c19a80c7052e049408e812912120bec0b2834501aa1f9c315862914862b84144905109450a5e1de822108ca1a44039804d0ce619d433883750d7a1aec36e83450fce18a45338437051618745318339189505fe3aa867100ae00e42a9854d0c4e05fc14b851709f60cd417445178d7a145c4c681891425119603986710d7a154c2a6831f062e119427d8af1057215fe1628a748a0b40d40a743cd879a151a232c6bb0d7a01cc57d877f06ea088401c84650a0a15a42fd85b1077a0d143f3864b18f20f0462545058ac61af4039877f007215a433880570b49119635e877f08c90886039867100ae00e435e8c7504421dfc2828af109b2320c25382e9192d141635d86bd00e6088457d804d0ce2015c2a9854d09f6141464b864b0c52325457285fb05161872282c5530a9a13ec1ba805700721aec01d85ff18be18f41bb828b025e3122110c05718ea01cc02680958ce619d4110407380e60dd42bd80950bb6141227ec37500ae0ddc27e450580ae15342828227080a1b1c32245058ce20c7c18b85270d8e0e9426782c50a0914fe3508630867b00e419e818a8a4f00e41f5833d0f9d148662f837d167d02562bd809500e513f61a28c48812b1aec3c18b0100ae176c04a846509d31a8464b44658ce2015c01c82e98bfe205a04ac67100ae1aec2a9854d190613ec26c8af480e7015c2ed8c7480af0ba404a86bd00ae31fc2cf807280af0ba404a805703f2306c21cc2bd03c10eae1c08011175d093e59d8011177502ae1ba86bb081e15fc2bd895e812b093c04a83eb0155025604a837500ae00e419ec28d06dd093e02b81f9049e10e43ef8c6a849f0fc40554095867a025459d83ab049e0f7c0078b66849f015c0fc86bd049e17221d5c0570072155c19e8465051a13a41f583aa89d3025419e82e9015631ca232c095067a0ba463980ab05d21f8a19ec8050a4d05460f181da812b054404a407380e6170a15bc6d30c7d043e00f810e82a30544174805700721aec2a9854d06520c7c18b85630b3e18fc10a821104ba007c0d182c5056e0a6408d84fa856f2444619428b8aa6153421684fa82a313a40a840ab80ae07e435e80ab0741054614581511942154c17484210a9a13ec02b81f906520c5c15b8c9d0c9608540f08589056606fc27e86f304ba2fa423e865a856f0544145846500ae0ca418b8211042a007c17485530842153427d81f900721af42ab81e103ba0acc0f185c9067a1bcc1de8c4f093e0e842c7837106e50a2e0a884e919120a2c64e82f7056d0a2e0a884e91942119402b81f90d7a192c0ee85890b06078c0df85c9077a0e8427e85cb051513a62cf809488cb0ba4290815118fe167c27484648a430ba40a88c7f0b3e1af42e083df16c6003c59a421f837e245a0a8c21f0a4214fc159815100ad14fe17485d3087231f432586a10a7d174e174805703f210e463c824f0b1f1af42e4833f0fd914fe17486bb14f60af421c8c1a8a4314fc10f42998a420a6229fc5570edd149e813805685330a6415c86e48a431af435d8521057219cc53a8a790afa24ba290c6dd0a4215f44aa86751259148635d8af50cea29ba282c6bb15ee0ae453d44fd80720ca418b82150422007c0dd44e98d7a163a232c2e90d7a1c5210fc2e909d20ba410f843918f1087e10f82f708c9087e01c821f00ae0cc414683710aae15341948317093e1ba410a44d794a22a6433a8a96843f087c26b82e909d31aec21c8c7d0c961a8455044d785d219c42ab85530a9a10e463c82f709f6126c32e86c318a5087e10f846585d2015c0fc8439187a31e4127833d8d7a17243f683bd088a0cf221cc05703f21af40ee81e103c60ae47f085c8843f0ba421c8c7d1fee087a21cc05703f21aec3258a9f101e2a8220bc0390d7611b442f86fa87eb192c31842d58c020b521d5c39906dd0d9e2158c8085e30ddc1a942e98b420256174807383c61f1402bc0570b42) (ReplayFast.packedGroup 6 0x32114c0370d7a08a44ee4339809a16a401b42f3809a00dc2ed853c85d3008c0dc42df80ae1aec35080370c6210ac21386070572111464a885304850b5e02b80390d7611b423e863d192d0b4602b80390d76097413782de859b012427a83b8852f23d447480db0fc109a6021800c838b010c1e983b6832f16b42d58a56823b015c194831f03ee0714044c2050de101de2a684050112047403b819700e615e435e8557072e0d141de817f00ae1af43678a9b150a1a440ad882306e502262bc8557072e022408e80770e622164631417f8bb60fc4542411d80ee065c04480730af2015c35e85570aa60f8c1c8811d18960f042ed8a7c823b154c02b83e30aae15e41c8811d04d205fc26781df05660ae4344816484d31af414b411d8d7a1aec53e8a8114fe09a4304857d12ee0474503419780ae022464a80731852065c5de846d00ae1aec12682410486097415982bd0c82326437f84f70d11065e02b835518bd022603b8057032e317c16682f705a20b5c02b80390d7611b404486fe85af015c17b8c830d761e2c19f842b0c3a13642fc8c9885a3065c16682f7025e111402b8c830072204c37f8426859b015c0cb8203989200645de419780e615e402b86bd0aae154c0cb820305ee0f8c1c88269052f16b42d78a9a84d31af453e85ab1501080e35d807300ee080c30e8445007209a431e846d0072204c1aa8c5684d301cc03b819704061aec134861c851b11e421342698af21af42ab854d080a09a42ed828d159e2a142d78391067e2a92146c5570aa60fc460b896308cd09a602b826907e212a2134c54d0aae126c35e831f062e0b141d085ad0b5e0e945728a75057210d2101c31f062e17dc2fc85fb058a15342bc8057080a12a42ed83f10fd2136c21a419780e6153420285790aae07740fc841a823b0624499407798a601dc63e805718ea01cc2ed804d0b0618a41aa407798a6015c63a80730aa6153418f831700ee17f42ff8c7f058a13ec427829880ef00e435d88710c7901ce0398329062e029c2a684050316084410a801f00ae01dc1ba85790d7a1aec2a9811d18ea1d1c62985db025e2b342228203069a0f9c2138ae30e4210c4637411d831607e402b86bd0d76047411385db15f6058641185af03b90476134818a80ef0584039c37500e601dc08e8c7f103a044a08ec05719320ef41a281648173009c1b840ab84b6064a03bc0ab014e0dd401c854d067a102c01085db0a4e02e43e4858503f206fc0dc8077037e07e434e407780721aec192831700ee301a05cc0390a9a176c293833d081600841b887c90b0a11b40fc81bf0c6a06e40cb8bfb0f8e02e2055c37500ae00e463a80ab004e0dbc1f5811d04d307e4132c1e110320e9211fc26f0c6904ce09481e0823b015c055802706ea00e41b8846d037a0974614811d19060914094c2b31091047619283170076124414240ab814e0dd402b85790d760ca418b821108ae02ac168850912b102ae02b86bd0d760ca418b821108ae27d2053c0a7025215ec026811d0a4a160403983750af21ac41948325047e2c3460481d7168e02ac2818132847f00e435d8325062e08fc03bc5fd00ee18fa11fc5790d7a0ca41928317050608fc1a781d7124908fe19880390a9a00941b782098dd2102a099c4b50b020e0c39d819d033e1dac17c8132814f04a41ba8039004e0dbc05381f907d615ec2eb40a782520dd401c802706de15342058129004e00e40de837506de0fac1b88331023a133c03986bb06520c9418f82090d120acc11f82650a8200ec02282cd001a04ac04d80c104d2064c053825b077a187422283a1102631ba134c1290072009c0de825d06ea142c1a2824507562c92132c3310dd108fe31d86e90a810826013833100ae00e43588c9918fe2c342d2856912b618ec1348ca0826718ac32c4129823a133c2bc80390d76155c2a6813302c217f4342863f0c7a15940948209093a0bdc366420980ae154c07a820902be0f9a104c375041104a6094823f18c60df45a0423f847e2ecc0088b30847f153408e84050b0215ec1be8b350d7a08fc132839d159e251430485af141a06244c242658d7a0fc4552423f877a21620b0c07318d60df45a341338af6013403983750af204cc1328ca1025e192c3148445193a0bdc2138c8882670474267857b009a1a2415981610bf204cc325862b044309146164161823a133c34482b30af6013435d81330c9618ac0b08c630c3e091c11f8c1682c304cc1bd857b0ca6047425a83750af20584104c3450d99080e1ba83450e8d0586026852500ae1ac41de885918ea2c142d8873f0b6a1ab428182d70e2104ce2a684050af6013408e8525096a01cc35e86b1161631f46338ff706f62b3c28185d70e760be43b58658822715e401c813306de0a34089412980ae148208ec057023a31d42c0857b06ea15e402b80390d7a04a41d283eb02660dbc010828d1732081448d412980ae317c7f084fc823b15ec1ba8579023a103c2d883bd068a04a41d283eb0d9a04ce01c8329064a0582094c375077a04a208ec37502660ef42d78345023a05fe10181dc82cb31fc1e08c4e82670e8c099416184120dba099c07318fe15ec1ba80570aa604cc1f1812f088a058463c82f7085231ba0b0c44500721aec302864b0c1231f42fe863d08da05842128c6e82c31af4192831f085a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x259c6504265801a0946096812b0d11085e28880950096053c258875f0d361814303860901aa153418b8177008a025410b822780ee0cc4044800c842f155c2a98325063e04b409580c70d12096c2348bc5107608260808b4681fb053c07e88270dcd080e08a804d0bb601dc04f855300ae045403183e300a2013401b85ab067202544258c92823f0a7425c81ea822b015c04a8c99022a320c27b80571852025464c81151906180403b8331007215a4344871305662f841688244822b015c04a8c990d76047c64a85f90c3a11142138057022a325c03b8331011200e42a6846d08fa02b41048be0823f015c08a8c97012a326403b8089013e00e408f846d08fa02b41b88be107d60dd410188051916192c13281f9037206fc2c44203811200e403b846d015a04542a68325062e0a0c22c840a823f015c3ab8bbc822b025402b8c9900ee027c01c86bb007617f4641863d08da032464a84270266113c0ad835d1891025602b8077012a0144101855300ae01dc04a805107c60ca4338809f0a9a0c5c03186a1044e04543f3803b09f6047c26c821105da021208ac2270aa6015c03b809500a20f8c03186a10ce2153410b825109f600ec08a8c4c842f089c2a9805700ee025402883e300c61aa435386bd00721aec2ca809f0d620ca418b84d30ce62adc55d85cd0bba172c4e78aa7042e02641ac807511fe2abc0bc816709560f32128c0630d7a0ca418b8ab10b9a08444e64227900a0252031c33900c5065e2ed84a681db2eec02b8c8b064a0c7c61380c9191a096c348824d1429039e073839e819300e435d852c812b093c04f809509b2133c15c80730ce202240ef80c905da0a640df884300ae0eaa064c09500ae154c1f380c90652030418f81f7032e01940764197863e015c2a983e7057219c418b8673058a015c35e87a714ea01540cb8b6881930c7c15c84cf0ce20c5c16280c8823f015c64183c11885025604f86710112154c2a6809509f6047c11381470705089e04a867100ee022401c809f023e0e941f580ad0516218a08ac0770076022400b814716dd04261d280e787d6401c0564095849e19c404a807305da094426b409580ae154c194831f023e0ef408481f70182045415980e700ca025407641158652047c1de810901820c7c02b81f70aa61b7403280ed022a0252084c11f021202240a3411f8746027a084c09f00ee022402b8039077a047c19c8c8306921114084411f877a02543d5811e812b027c02b8095041f0af46144095812a19f208fc11f01ce0af4611411f813e01dc044803902131d6421240e783be16bc33e4077823e039c0ca8077021220d208fc077041e042464980e7032a027c2a68329062e101410887e30d91042608f8108841f0cac084c0e7013e15342038227069e06541948317041e015c35e8741026a27740848c5e869f1d2404f42278a9a101c03b809f0fc6089a195c11f008a01dc044832b001a046c2b285671902105c36a86848657027c02b80771916039c0ca8089018e030c19580e11921047e073819500721af435d85570b2e16540df8393065e1ba4195834f033d039e073811e844f015c6458329062e2e5410a820508c9047e03b824e81cf201408f408981ce0224010841a8113039c19483170422039c04481e3086a027c03b822700721af435d854d080a119441a901d1061119635e810913b910d604f83f10d3d089e02b8c8b18be089c09a441b8112078c3a081dc82130e842d489d881cf015c04f8557004e007c402807718b60e5c5ca8c8b07e60e841de83c1068a311a044c0570a9a042421a80e7004e01dc203818f100a06945ca8c8b0dde0222073c0e708da10d41948317041e042400080570aa60c940c78465004a106c05f81d7051201441f1806f0e8202bc25a4465831e10d41948317041e042402b854d064a101c3a081d708ca317c5c486ef0de1119621a8329062e083c2a6840701ce11b404f80390d76119431e85fd0aee1d0a232c43506520c5c107874101ce11b404f8325050612a2073c18f037e10d41948317041e0424000809f00ae00e435e86bb0aa60c940c78465017e075c2ca805106c20f8c037838301ce08044e54465886a0ca42a68407031e1aec19281d708ca136c27e85030c8113f627e850384ba067a27ec329062e083c04f82010951136e02b8c0116fa1be438044658aae1af401c86bb031e0ca419281d70b2a0e4c21a802903261534232849b05ee402a232c0f101ea1534001800100721aec2a9831f062e18fc24985fd09f60b140a14435821200e435e86bb0aae153400f8021003a063c0df858d08ca16541ba84db094612742ff863f04ba10d226dc41b09b60d54192831708360a241b2805718be1bac2d58a3e89b72d140088bc288cb0c9418b801f003a11b420d82890042027c2a6818f0b1a1194254840504020a6c60344b580ae325c0f48b6e895302bc6338ff70269119600f902682130ca418b837b003e08441bd8021021110d60cf811f86520c9418f8317023d04262a68405021110c60808bba82d701140b5441b8d760c9418b82810c8110663828596882b1264141440f8922110a1d5c1471905059602b8165193104562d6811487070ca4192831f062e0e0c1e3854507820e0e02b8c4907862da21bdc54d06520c5c205821502110dce2e583a0869b009c0dd433d8246) (ReplayFast.packedGroup 6 0x45404480570aae154c03983e70186031c5ed80b3069211a406480e117cd02ce01f8ba300322f3a039c0c300e50256229842880e700fc04f81150112051c5ed8ba301c22f9c08d80c908da1d5c5f1403f822a0254044809f00ae00e435e86bb0d62155c2a9854d06520c9418f80d500e6046419c83bf078a02cc01f8ae915f616b44ca81f70196243c0bc8147093e4124313812b029a12cc0828adb1772204c23440cb81961aec039803f06520c7c02b811502321af457d85ad132a07dc0208251044d00fe03b80d501961aec03980b30d7a046408a85a915c60ca418f80570b5e26440fb809f07820ef40448557064a41240958107165a0d14090813306b200fc08f410782fa035435d80730d7a046408a85a9013e0f141df8339012a1ac40808107029e242c06b814d148e189c2a0414f81aa032c35d80730d7a046408a85a906520c7c02b85af132207dc04f83c1011204845d7414d8a5e0bec43e40cb823201cc06a8115012a155c1929049168e032c095c6bd0d7622542d4889a8167045408c8339016618bc313807301aa1aec1928317025616a41428a4a8257045408c8339016618bc313807301aa1af435d8325062e0a1452340b388da046403980d5022a025403b86bd0d76155c19280b3095a11cc095803b0fce014464890490bb62252095cc890236321a059c09508da04ac03b8089007202b408a8119067214a404f83c5078e0efc03986bb0d62153439d87230ed6209c32c830905f60be42058075016605342d489fb011a1ef20a6c6bd0d76242c04587b882572c34585811b80721aec42f41198232027c095811b074104ce039854d06520c5c2058215031504ae02686bb0112035406880570aa604641f383e302421af4039890b05f614bc04a809f0aae153419281472092225406c8ae3093e189c32c876b0dda41640b341218a9a0c5c0bb82510e41046e06a8557064a154c02b83e300ee01cc8248051022a1aec2ed85cb167610c444e411980e61af435d8ab5022a018c1b9809e819704045e240a78d0604e2039c0cb02320484095812501aa080c0658119024204ac04f8115011200e435d8325062e038408d85fd0c7e18f4140846d014e01cc08f896117222dd40648757024f0044668411f813e045404480a503f20582039c557064a412404f811500ee00e435e86bb0d6215341f583590816165403a824f00e6176c45e88fb10da256c0bd82d90a5e0bec0b3829d03f61f52053c46d0406032c08c81210256027c08a8077023e0fac1ac895b0d7a00e435d85950b9a2a6c053824e823f155c19280d52092045401c86bd0d761c6c11481a30b2e093c2ed8133112e2ee40808b368237155c19280d52092080c06581190242049c095804b012a153418b849f02360a145858bc3023e0bd4149814d02ca053c44880d7120d059645180d70fa5053e08a80950d7a1ac416c8511029e1b84258909b061a196429785df1209053617a852901ba036c32c87f10f861d9c16c85110a09047e093804b0232032c1018095023e12ac2948165029a23c406c885482cb228406c87ca829b045404a86bd0d620b64288814f0dc240d484d87170cb20bec2ee88ee823f28fc45a884d0eae047a095c12b044d049e08c8121044e032c093812b8dc60bb409e412786520c7c02b81f7023204840658325024a04ac09385f9015504ae02b855307ce0454044809f078e0e0c5b28349068a038447c80c916dd049e03b81190242015c2a983e701960494194831f03ee045404a80890d7a1aec2ab8325024e063c0c9825b0c3a119c1a280511006075c08e809b013a068c1ac812b0b5628b447f80dd155d04ae47e8a2b01ba2ab2093c557064a035482485530a9a0c7c454897f11ba205414e84b901b225f424f862703d61814303860908d2096c4b74125818e13dc09d41218082011408ec329063e015c0fb81150a9a0c5c2058215023a2d2c0f4837a823b045404f83f70239046e04f811501120384643411981a2046409381250d11046606880770662022408c81210d11046603b833101120cf2068c095071101e60f488dd0f2601e41d040cb81aa01dc19880890a9a0c5c0bb80450196046400640cb81aa153418b8177008a01dc198808904ca032c04a8bc501aa03442ab83252092082403b8051012a324c08a86bd0bb6225a065c11b01a203542a6831702ee011404a80570aae154c19283e3044e031c1289049178a119c0b2887701962aa208dc0d101aa153418b8177008a025403b83310112015c2a9811b07c6230413281648237034435e88d101aa153418b8177008a080c08a809500ee0c9418f8051044e04b409580c704a2233445c814d161a324c64485250c4e03242f382cb04b622ca068c0d105b2085a068c0d50a9a0c5c0bb8045012a034408d421781aa153418b8177008a025408dc227064a0c7c08c80c704a232240a680c904b6046a0a6cc33191203542ab854d064a0c5c142849f194209bc23e88b48237155c2a98469193a181c30488b081a303542ab83252092144406a854d062e05dc0228115012a027c02b80390d7a1aec2a9821707ce046c303869b0ebe12c40a6814f019603441e38875106e16ac40a8189044e165c3ff82510de9046e10b811b00ae0ca418f81f70325046e06a854d062e05dc022809501120c9418f822702360944644825b0192)) (q (ReplayFast.packedGroup 6 0x192c064858306fa2cda033c03f006e168c16a803b0bf2321402b8c830826321c0318c810c9603242c183750226149c1ff87c9040a2e42031c6bb0d7a00e42cb81bf007e00dc2d182d50826321c4028bfd0846067a026c6bb0486109c30581ac807700fc01b85a30e0d00de03c804d0076176c06880370e4e0e244028201057a2faa01bc38900ae01e401b804d0076034434b86990b56018c18f8317058a0ca44ba81f700ce01a4102804b0f5203f445d403b807602242fb80570125034601d80890bee015c06880938126325a068c079006e01342d581dc81270c7c18b82c500f203441c480570d7630a415e82df048a18b453d4089863e0c5c162838900f200dc0268057011232542d582f303ba08044028c0481130e2403c80370112015c348820e811301e41c4805706520c5c0448c9505e620141088c05040226fa044c6bb00f229ec01b80d10842155c2a9860708d2299203cc0d10712015c01d86bb063e0c5c03c85f7058a02246148c95057a024c02b8089071200ec03c8c29057a03442fb8c95063e0c5c16286bb064a19cc802900304b62812044c0d1007601e42fb838901121a4461686730cea1aec112842a81670fac1db4089811211b40598389057210ac0684089807e00ec05980490ac6022439385db0b6216cc1de83b707d607643e4408980f21aec320803f00920c5c01c86bd0a9a0ca41928595100a08441408089018640f4076c03f01970ccc37440b387121aa4353831f062e00ec03c82c501a2108401f80390d7a1aec1948a750b9a172c2ed89bd14be084410a819500ea0ffc04c88f7016618ec0d1827f14d6165c0a240b38d7629e431385570a9a190450f849d0526035413a81690dda1c2a049ca790d76091412e8641048611b4305842680f30e2401c86a101260af403c81f90402081460380cb173d01e601f80d1084215341c480b30ce60c7c18b86a1058a015c64b8093057a03b436e804906661af42ab8329064a01e41088215003e077425a815f001a127c1428be7209209140968a6701ba0a5a076c5ab0b9a076a059c3890d42024c15e831f062e0b1402b8c970d7a0ca453a85cd016608444de40d180760e2402b80d101da17ec2ff80f301de13a2079c6a1193503be068803b01da17fc1c48093057a0c7c18b82c50d7a1a4453a80ef0bb619fa077c31f062e0b1406886bd065229d440282110b9a26f2076c0d10712015c01d803f0d7a0ca418f831719061d4c2fb8c85058a308c34882bd0da229d426785cd0b9603240e489bd190208541ff813518ad034601d838900ae00dc06885f70bfe32143488c8281a300dc026838900ae03440768c830b56308c15e88051f96076a076c05701da20143fa40ed863e0c5c01d82c50bf61af401c86bb0b2a00dc0268563071200fc02b85570652018c2d586910dfa25d406384f503ee01841dd83d3211a0e4a068c03b0712015c0688c8b190217ec17940d1863e0c5c162804d00760e2402b86bb019217ec0688c29192a325c15e864b14f503462ed804c8193015c2ed8c8281271a84618408580ae09345de403b8076021406880570186031c5f0880b19062ef406482d70125034602b803b071230a415e80390d761a8415b8c9681271d5c64a4085810a015c01d8389007e0ccc194831f062e30a416282bd061608444168214810b015c01d838900720c7c18b8c29058a0af4042809303f208145cc80cb803e253a049c4390711021602b803f066600e419483170422115c4df89bd0ce615a41d88084807700fc19980390ad20e2401d82b9007e0c7c18b80930ce6013403185ab07520b1436d81da81270e2401d82b9007e0ca418b80930196084404483a902a225aa065c093071200ec15c86bd019602cc1768a7481970e2401d82b900721af435d831f062e18fc12e82c5137a29d40d185db0b2e091461340b3806e176c402867e81270e2401b803b05721af418f83170b9a15fa044c71b045100ee1c4803b0d2200dc350831f062e0b1401c86bb0da20af4618863d0c7e11b404485db0b9a309c35e80390d76165c0df8389057a09740cd880517d502261c4803f066600e436e84f50ad2308c1d682bb084a1eac608403b863e0c5c162838900721aec01d863d0112187c12380931862027e15e8242812700e435d863d007e0ccc1948325062e065c350806301260a0c108829b075215a2049c03f066600e42b483ad14e20af44028c2680771aec01d80890c3a187c2228247071202cc04f82bd0125027e2ab854d186230440cb82f7013e309a059c38900721af435d8093057a30c40cb86a1184e0ce44158594813f014424d40938712150c1218c3081130e2464d86fd0a8500ee01c86bb0c7e097401d86fd044100ee35d80390c7e0c7c18b82c5064a00ec14080f501e603bc01f83330aa60c7c0248139047a019203cc1fd009900ee35d861d088a00e431f846d063e0c5c1628389007e0ccc13f856900f200ec04483b1075a018c0b1880506ce176c0fe81a3031e078c0ed8389057a109c61140898dba176c40280ed190101e62ab854d093a0bdc216880507221b3426b40778b0e1e7c2da4073877602b42679006807f03440398077066202240068045007e01dc38c811c807f01cc113803f022a027c02b85530a9a0ca418f8317008201141f38b5303ee05dc0498b79078e01e2039c03f013e) (ReplayFast.packedGroup 6 0xd521f0c3e1007d12966fa8011199112862368134893b0dd423680b888ef0854095447589220dc2239c2ab0cdd105e1bb841680d70c6c17182e1017e01aa233c0191be91196091807088b30bf401d4457837a1df40dc443585fa10d2223c64b047d10d617f812a886309bc120442d8782216207ec0fd0775109617f81bc884715242a5846a81b3280447280d91065037606e88e701ae20f206ec0dd01b61f7220dc43f0836110a20fc30702ed08be11780be8837144c2354419962600445b9441786f2333220ac5130a320ee2209c357020b0fac36a83ba81eb13cc07a81050775103e24c802506e10f5e236825d0c92190a1e6c3d7007d0ce602c83ba852f157c14b424f8ae2093a055c231015501e6020807885df149417742f380860ce20fec32f05e502ee0fe80ba832f0cbc0cb417b82f60eda145c2a105150b561e882d486bb15ac1ae434f8ad60d3a17bc5a105ed0f161c782d68753031420742dd80860b720edc04303b503d62d180f4861307a40ee42fb80460ea2172c2e506110aee26282fa81d3009407442b1808e0aea09ac575026902e62ba80b881db1324076419b865e066a079c4bf01e502be15880ae8207008c08143bf899e11b422143ad866241321d5c48106a90ea62b9827f037909d60fa818e8217042c13a87090dad0e7e2c885f2872317f4831438980860ee21c1c181030604f21bdc4790f150dce2ff848f08850d9e193831504290d96350863686bf168402183d907710d7632f8594869f197c2cb434789b20e8a19ec02101350ce61e981c50772086c0288344865b11e43ab432b825e0dd43f4432984a200fa192c53109390c7e1bb8354862f0aa4186c4c7022d0c2e10285d6861301a40b042fb8556186c3374235846a030217cc46108c600fa17bc3d107710bd62cf868c85e714540cb42ed8666031c23a84f505bf158c22142dd87a60ed216cc5a30d09041630080890c0209dc082844085af116c09742d581a214cc1dc42d18ada0e342cc42cba0360d12160c32303020c540c2802501ee105407c42bf830206143f280db12050aee0c3818100420ffc04e40e98302061406280e88573197c30f42b78d2216da157c5590a9e15cc2ba84a2853b0e041bb8b2e85370a8c0dd4299854e0a7c0dd40a383ea064a050c0a10002028a14bc5970556185c12d429397f209cc5ea428b853e0642141c4a50a961282132c4bd093508761e9821c84a3130c25d8370849f191c31f84870cdd08a60f981ef0075089e0f681f100750896201818b007e0e2c1b8422187a216842e0421b808e0ffc1db418b86620d640c583450a320d1a10bc575004e044c3a780ac841f15cc8374209804609ec0de420388f6109a0fec1cf031e07b405f41fb8a6610320f5c56f0375076e1ec81f500dd07660dd8303053e00da0e4c39906e106b60e782ab0321066e26484c5068d065e298803f097a12ec1a3418b80ae14dc1a384bb007d05ee1a483b9068a130c2998513007d05a61b780ad00b314c402c41678d2218520b2c4d90749058e26c842882c31474032415b8a3601920a8c193054e063a089c0270225053e0c782e10321053624c80fa828b073c0c74135804e02b2099c63f0c8e12fc337412b8aea1aaa094c4cb0a190486279827680b312f402c411f879e0e2c01f411d84660b7401d411b839e15bc2cd40938ae2024a08cc2c50271045611885f2822715d41b741078aba17cc2e14105897603f629b803e81eb13cc1dc40f38c7221fa077c4bf0cd903b615786ae81a30f4420f40c9897a132c07d40af899a4122055c0ab0ad2162c2f940ab8b7617c2049c025093202b2044c5150a321102042c07100da08d405f4037806e24e203dc0370f8101e601b884080e700dc4414067806e1382031c0370581016601b807a80af00dc02c4051806e2042026c037057d00fe01b855a807700dc196403985c6096a01bc037007617e401c8c2d007e104c64d804d00a2323440289151809014601b8057007e168c1c283bd00a201241dc4051807e13e401b404d864a0c7c01b803b0bf2078c0554039807e00dc2098325062e013412e8283100a018c01c80511861018e01f8037184e014603382448073015c2ed804d007e00dc2098325062e0a0c142802300720ca422381bf037203b410a404d809a014402b803f006e168c3e483eb09f21ff2028c03f006e104c01c81f900a201e410281bd003e2e7a028c1f900ae00e402881b7037e176c22340518c9607e401f874100a20ffc0c5405180c6015c01f80370b460b5420985570a9a126c41884790bb60d92026c03f006e168c16a841300721af435d804d00e620d42ca83750402056c0288bf70a1e0d42028c063007e00dc2d1874100f2056c023805107fe20bc1dd835f099e0aea03cc03f006e104c23b4073809a00fc01b841300721af435d8079180e1064648404d80c600fc01b85a305aa104c2ab854d100a309c039849b0df604a4026407380c600fc01b85a300720ca418b80270d56085402383ff00e501e601f80370b460b5420980630aae153481380af08da126c03c8c2717fe086c21389290c1a26b203cc06300721af435d859700a206fc1698c1112462fc202bc05700f230a401b803b0bf23254042824280f300dc01f8067856613e43444063807e00dc2d182d500ce315c209803b0bf2321464380631902))) (q (q (ReplayFast.packedGroup 6 0x156e28984bb0a6200fa02cc12f069201642204557827214d40a0454387a60d12297c0170026006465243e98a3a0fa2112c02104490ce6024833881eb168c07a41fd83fa0d220bcc57302f1100e010840285ab168416a4529809214a225cc0490971103e2b8840e89c302a43d144b586660084397445188a23362259c3311fb512ae00c8d82885b216c0c943d98666163a1ddc5f90b3e0eb219dc4bd07250bd6199856f0969076600281d8833b011c1ff802103390ae6199882c82d30ffc38640e78bee0ae2059c01902d20eec05983d909fa2214073416982d20eec05983d9003213f425582f187e20bc20b4c00b02d212cc1ec80b3077605a42cf801909fa10b425640b381660f642d340b380320f64059833b0a0902ce1ec82f508ca05a400b84e106da12b4059891501cd0cee1ec800b02d2168c10780e705ea0cec23240b38b46002c00384b309560ddc059436d800e0db2059c0b30b510f661ec83ba8a53168c29444b98b4612e2259c56b20dd05a6259852f003205a2297c3d905ea112c259c2f50032149425983d91cfd149615e873c867711e41aa833b084d07ae0e781ea82fb06440c981cd044d05e613e820d0379037e0bc817d01bd135e1ba84a68963166c11d85f088cb030c72d444b80323aa20ecc56f03b10fb62b783ec87b311ec213833b094d0eee00c82f50a5d0dfe23d8fcc85eb108417a436588fa0d921b6c35f07b207d423242f580ee0bd205fc239017d0ce62d0837e85eb00642b34077803201dc2bb4255857a3f9a100c00b0ec105a60618e6680ef006410080770ada15d417a839b02d2153473982551cf1080600c807705ea05a410085750a0a157c2ae800707fe0eec2678338840315d428280e7056a080219cc0e704da09048078429048e12c4222862285a7153c2ac849f03910ad61368ffa80ef0db42a6801906da0ce423e826f01aa0bd41cd816900ee095415a82d307da1602169c245057a0b4c2ab42b59cea0fb475f425588fa09bc4b3851710e609043e6823f08960ad4329842b0c6e095429284d70e050ce61b682f502d2035419b80031cf20fb42a181cb042e0ffc05f801700260ce40ed8cb8896b168c40f42f585ea153425a455780163b143b08ec089cb040407142f580320bd42c044b5803205a417a80e7122a141217ac01902d20db417a857501aa0fb425a42f586da15d40b484e50aae3acc43985170a82235c1598eb11d6a133c17a45578026155c28b8cea8aaf002c00982ef19d21d8467644e580260ce21f6c003107d0db600c855682d300642bb857100260ce4005836d0ad217dc1f6816909c90fb62b8801300160db42b485fd07da33b42ad83eb02ca33822adc003101a02b2272c013002e001c65281f501460544035c06b04b50fb62b8801300160db42b485f7089e33a21bfc3fd007e0f5427283b886db004c2b88339043633b42d08ce10ae20bbe00184d905dd0ce603b8ce6861715c431e42ef8eb2081a10dc00b072108060618dea833b0dbc19c80ac80ef006403b40e78186399203bc57901ce15d42b8856d0abe15741778077033a08042ad8e688403039c2ba8571061506762a68e7908fa259c222844f06d901de00180070966141425582010bb61f240ce83eb04360eec1de84cf00ee10ac1ba88b685df15e407385750ae2157c210800305de0c2c23e896708561114227836d1d02038426c8e8c86db1534137823f1cee0904324875c86170e1c73c42ef8af2039c2ba85710ada000c259850509fa12ac10087c70bd20f041d185db104607841f583ed03c613642ea807703260dd41bf824706da24a42368c9f05de109a158c519010b146c04240e7870e039c00c85810032000c18581d9118a0c5419382b104290c2e2b384b50006004c2ed8543037e210c1ba836f07d60ffc1858cbc8b4f00642594557802611c60618cd681cf15e41c385a70006001c19b80190b5616042ab81cf0b02159c00983c1000633941c280e708e2208a073c3c101ce13640098cec8b5700640098ce08b53176c03b457f800615fa0cec19d034206fc136818f03c640bc0618e0e8b1f168c837433985620ffc19c821a8b1b0554042458b8cbe18f22c4c0111a1916060098cd88aff073c0ec81bb0322063c0a783150646096c48c834f050915f60c8814f04b5076646281cf032207640c74167849a059a2bdc299006d15e600c80c70aef004c67145678026336a2adc2010fad155e0c8818f029e06ec0dc8299045607dc181891d044d154e0df86490b09153613589128a8b188c30e82ab01dd150e0c885110375150613787cc8a7b0b6c12d452f8026337a296c37101da190a295c7511085100e24a8403015914a627c83b882d3000c00381688a430f04290452788420382290c42708da207405645178c9611f411f416984360ffc15881688a23097442d450d877614341db450f8b06192431e450d874e044c02c81348a17121c1b8416982d20eea284c2a50cdd141e0088d348a0b030c72a4503818e3ada27ec0c31cb913ce00a8e9689d313a400b80151d3913a66e980191b2d13860618d8089b7114c10144d78e521372269c2bd1fc909860ff8260899b004c00c8ce2897f176c18544b989f20eea059c3bd01660d4a1abc3fb06ad12d60098ce48967030c72b44b18186398a256c0c31cc112ae0618e5e895309fc0dd44a788f6) (ReplayFast.packedGroup 6 0x10432283bd01b2207404e40d981b2061418e8315058a0cc40548119012615cc013832720c607dc140874d0c8a153c2058215022606e419f85dc81b3024c0548573063a0c540c28331004e0c9c08c82c520c607dc140874d01b215fc0208645077a0a2419181870302096c12781910346026c82b8418830b0e0c04980a9030a123c09a83eb099e0e941444185866202a408c80930ae60c74193826d20c607dc02084cf0512061c0c18fe100d904662ff85fd04d903660138181030a030c24c80f8815302a402280d881d3167c34340d98232024c054801f0ab2153c19181870302060c18e8327062a09b40228633013a0abc198857507d60a1424f81bb017206240e7800d0cda0b4c06c82010bf218840fb833f00d903662a78559093e0c541918285030215540c2846906920ef407480d9074230645da824d18ed08463178bd481af084414e8c36815302a406b82af8126008c31a87fa81af024c1918327062a0a1423b80d681d30e845ea40d7862a0c9c10a831506460a1404982bf01ae15641cb854f09460c54191828501d22ddc5898b7f173a2e4c137848106fa288a074c0e907e62ccc1578c70857f073c2b781b681d3153c2038559094603a418a8323050a0abc6128bdd0cf2323a074c31506460a145918b1b0cf22d0a06bc54f080e0c541918285182a2e1c6328bd1086e09bc10289a08153024c191831d064e0c5400080d706ce23140548b1b050a2ddc404812b055e2f42054c00101260d9c462800703020c74193818501f211b40548b8b166631c41578c5101d201041368c6d03ee0eec63b8757176902a600081850302001c07c80930b5a09741b388c5015215642a7831d0aaa0c9c15f804104da126c0fb83bb08d20da410b83eb048a0acc1c184cf07490da62368349077a18ac215863104890afe00081850302001c07c846d012616b412e8367118a02a42ac854f01d2101c1cb82bf06d221bc27043698ab2000446280e9072e06140c0800701f211b4270812f000206140c0800701f216b4191831d04b606440d5836889c315641cb8211016a2e4c18f8b8286d300242ac855508d610bc1a2833d0ad10afe2ac8397170e02d414e8c37025e117c6308781176102a61938315042a30bc5bf80d71796024c59180010ab20c8c0c3831d0aaa0c9c462866d184a0abc60a80e9008209b460f81f716ae0eec054846918562ea4229864b0f690abe2ac854f06960df420383970169035e191831501aa0a1406b8b2300222ea206bc09301ae0da415782bf170d0da65a1801117810abe06a800101260c9c18a8369055e08540de436984de024c06b8187057e2cbc12282b3057a0e0c63484f7008231545af847d09c10afe193831508ed035e06a85590a9e061c0c0834b080e128c20c80d707e631ec137848106d1035e2ac80d50a9e0d2c2518187030a0afc33c8b4300822db4054878901ae1e82108c29d188a0df459440938126078c3c28210886f0fec31d8c508423061c0c0854f080a0c9c18a82110142106219ec31d064e01842de81f68583046413642898c6e2cca140c31d064e07dc020891c8127078c0498289064e0c54108818703020cf41404289808a0a062f48b7a84db153c2aa84fb0be904660c08183063a0c540638125023104de2e88bad00222ca2049c54f00ea102c09b80930ae20c8c18e8555062a0a0413682c50512191c1c1848f09f509b609b857106620c7419385fd04da0104149d06303ed09b62a78075081604dc2b883310bfa024c19180a706de061c0c1831d064e15a42cf81f7123a01b430783bd20ae2fe45ea8c1904d62442053c569000600040c08183063a0c9c2cf81f7014e18a209bc54f00ea102c198855906460c74193826d026e17cc48c856d0b7615a414485f90c02127c1b585911fd50a262a7818103060c742aa8315058a0e0c27d80c7086e40c409c426d81860b0209bc3150a9e081403a840b064e08441918181030a0a2409b882511c2268406b8be5178e09b45e5413786460c54144818703020fdc09b8c7b052626ba15fc181057e23aa322c1870306001c036463b87e20fdc5c3463780222ed231ac0230ab2153c0c081850662002c19a85ad01f209fc24d40b5830e060405a45f587060c7418a82c482970a7419385f5066e15641c98635029602dc5c983fb18b10a7614e8b3906f231622e8c01300322c5a0a5c3370ab20e4c14e85db016e27142e88a9c816b052c05a879700fa1e3a05ac187030202d231ac54f081a0cdc2ac8393172e2cf462e837907f602da319c54f030e060400f8405013918c626782b3070518be82b8b768c57415c5c746298ab2153c0c080788c2f000c084414d804a053230ac23303ad03b60cd80ed071a11cc0c8460f871a075a306c51908d1182e29b849e8c13066c33646078bc206f4183803a8c07022c05645e3832204740c945d987f617622f0c1bb045a06f22efc239018117760c486228bab0ccc3f744dd8e2e1cac26e45d384661ad22e6c51b08d1019617180648b6f0b8c0ad4459853e1162105c20b0eed037613f80230375036606e80d886530ca420645af8ae615d414145ad804603da2b3c4150acd16ae141849f097a0dba2d3c5fb0006016421f459b8cbe17dc2b981af0c7d08c618182310075163e0e781908b03132433445778abe15741dc8441088614642b3c4bb01f9)) (q (ReplayFast.packedGroup 6 0x63c1a2839f0b91174600183778ada0dda243c56b06ba197c25843a78a2a14cc1d386de88ab121c01f444f889e114c22a8f528b9f39fc0088d1a84ef019c13b45c789e200fa01bc2ff006d16f612c803a8b771454298803e8a1b14342bcc4eb007d12a6207856d004a09fc25485930af116c613e82790075169e1e880d909860d22150c00305420dc21e3c3c70709167610284388b23176c2d8458b8bfe110a2c0c29d069111de26284768aff0ab4833428586fa0eaa058c027016108de142803b046e0d3a277c4ef05b915ee01182628af3126432044bb89ea012416683b50ac60ff42208443024a12ec28d803e816b15b41c68595098a02d22b0c11f06910dde1c68376884b41ec10c85c0800b00142b082fd0849155e00580090aad15de69880b31aa5113e7418e89089e39f22b3c3f10e690b5e2c082d70cd1156e2fc85598b3e1a122aac1870539153e2f081bd053210da20fc2db004e15d421a85e1083d14be02380f48a1b110c2208489099b117401f446b879e0ff408f85710a1600fa20fc2990075101e2b8840686ef0dc4150836e863f0dc4305836e813314ec04c841e85e3129c1ba87bb04050b1e2af81f1837606440dc81af031d05e600f817883cf0fcc4ae4119857a077a078c573039a09e40db40798032004c66d8019002601e42928cec80f301e405985788113089c01d80838396063a03cc0890032004c19b84e10a1a020c03c8ce5028a073c2b7826303e20644013825b19be0a7c0d6811b0232251c1ba8ceb11a6133203cc0190026020c674833709c203c466f837706a60fac03c84cd089e403c16384cf077a0e740298ce080f3020c19b807909c103c6044850d066e138409a80b900824232041c0890032004c19b84e10a1a03c4675808319ca251c02084cd03ce414c66f41e786ee234a041c50d0026006413180270046337c66b8481010503c62fc80890a1a004c00c857307b23384078906319ce1f1c1f583f1026a337a078c50d0032004c19881d919be0bc467240898a1a0cdc2708089004e0cc40788147099903c619b84e1016608f2044c019002611b466f80838032004c286831f19ca051413181e3003e1e1465e40798c02031c4a381e7028e010427b84bb084603c423580790112146c03680830249143600c8013070e3362270c52f09c233740078d8689c300540088cac8997133469780111d25131e00b84a3994600446b7449f9e423c440708f1e86470c8c056449b8ae2123c22183e5887e02b4299851304a200fa1b5c4cb098e154409783e4820f08a408342f985b60be2194c4c90cd50a8629b807a845f0e342b6848f0bfe0dc41b58003016a0d6c221411d85fa064c0c882a1023906c62b5858a811b023411741af835e06c419443018aea0d3211cc27904fa089a05ec2390179044e089818b017108262d185f90759032606481c88277082413d83070b59049609d8301028103c6000894703ce1214078846b0a360492165c2dd07a60fac165431b861e0c6c10a422b86c608ac1878214891714cc205439f84760e7a23bc38f025d11d609c813d009213ea180c30102ed11662ff848b088510de16d82ff00751066013857503720d340c8818f06530c0c19440d181a20bdc02880d88647403418a82dc863b117c19142d5863a124401283ff07fa10f420a82d4880f125405643e19a320ddc68d43cd86fa0e047a743838552419a1b4c13506cf14cc01f435b8a66144c22d803e830303e407f84c703010cf60128474867317ec22f8058833b12ec24d405f8b46067202cc43f00be0162194c05f0af508c602f8230864f017c2b340fd80be03f2191c05f0b4d0c7602f8576862b017c2ad42f980be1162179c05f0bc50b5602f832885a7017c30341d980be07620bec05f02f90b1602f83e08583017c19c42af80be143207ac05f01e90a8e02f83cc853b017c17c428980be0bca112c05f0449089e02f82268453017c11441fd80be07f20c5c05f0315047602f811c832f017c0cb411f80be047a0bdc05f02f500de02f803680f7017c03d407380be01ca033c05f00cd018e02f806280af017c02b405180be0142026c05f009900fe02f803e8077017c01d428187a2000400180d1211a0d12136c3d10691086611b85f28423063c0c88345025e16fc2cc859d0ad6131430d82ab0cd5061e02382d4830b01140b88218830703e40c0c2a3022d05fe2cf820e826f0d6c1a24093891e251a02fc17f026e060c0c3805f012641a20bfc17f001e005458b417f969a0044587414b8b42171a08cc5fd0c8503661e8834481af15bc82240b7872e04ba05ac38d025d02a612e8240814f0f1c0f482b68127024c0548573016a00040028119014e0b0205ac327062a153c06c84050302085404980a90ae6156446283970be604640bf856902960b0419e834501ae02d45c5863b016d05fe19385f30ab20e5c19780d70ef21dd42e7877a8297024c054857301b2153c2028181064e0c5410a88c50232052c17d831d20c600340fb8645077a08440bf8437030e415c1028b33005a1e620bfc3270be615641cb854f080a2e2c5898b93172e2e1c1be817e829715641cb8327062a0854004856920c60cf41a280d7016a052c5c141818126061c0c0801f008a027206cc093015215cc0c38181063a0c9c18a8331004e04641448185058a418c0fb82810e9a) (q (ReplayFast.packedGroup 6 0x4473d431d850e15d431d841902260d9c0df83750cde1a0c6b642879a2e003c6db414787aa19ac1ef868b07520a1c0a382d79a2a004473c414784de0b5c0088147063a1e0468942d787be051c18e8e731cea0b5c73b86910c96292a345c377063a02d2335c66b0aea18ec20c811306ce06fc1ba866f0d0b1a0c65c801519d51a0e00780111b2919be3378683002a32d44988cb68d0733944988ce88cdf003c0088d9306b6363a335c5410c2b34540078db48ba7123400a8491801e336223bc0790c5910de69c800f1ba50f561ea84e100f20ea468343d5801e00440098d871cd60ea6013814686b709bc21b42ab88be05241ea84d5055509ce710827310d504fe0c88615032501361cd8b5b099e01342af83a8809b031409f4025804a0314248804d0abe110c1ad8058867b06442e9819283ff09cc06a81950fae19bc43581fe82930f541b3404d8292013419e40b588ee02d2322cd6500223b22316cd3900223a72308c1e90f0913360138575037a06e412e81bf086d0d6e1ad845b099a060a2fac62d0c21131622d84c48a57009c295452d8ae214b208fc571023d0a4614886448a1b1744286422f8aea08ba285c07909bd126e2ff849a859b13d4166414b87a2052a1b0c33106c10f3e1e78348851315d414444258ae2142a16ac5190be908b62b782d483a308b40e840dd8ae60372211c59f08490f5618e8682816b15b405a83d50be20c84335413f8922108c09f462b9ce60044687451b80223b1228acd3108c3004474a404d804a1244315851508c214ec02644e3807e031c271843d0a360492026c86900991a0e37b868b0912102a069c47d01a6109a340c6e90b5501de75080771d2519fe00a8dd48cfb01141988fd88cf311e423d8efe8ceb34cc2938d368ce70044740467188b6019a286c60100e701cc22d850c8cdf3bac3ed8f708cdb17f42b885c280a301442a146698ae20f62209c4790825101e0f4838487130dd4498421d880e08741e981c500a20e22203c043043a101c8064067818a019a307c0270c1d197623d82068bd30af43e681c303c108be013822f0bd10d3e00f872082cb05941a7820689271154185443b892610ea32dc3f102c919661f8895a8bd30d9c24785ff0c5614222a2c37d08390b461a387ad02c502d61688fff016a21921b3c54506cd170e1979062894311e410343e5804a12441d480c507c9125611485c286e315cc2d8863e869f0fac2504097837e02c418081f904ba025a146c44505190ade15b8691077a252a03dc57100060dc424a807a83a711e43db403b8bd2074c01d85eb069d02ae2b985ff066a15a40e78263015606440a7831d04b510ee2b985ff04fe191a19dc33b02350d9e18e843b10ba18ac1b380ac8a8b123c22f85448c77009c131458b8bfe18ea1c0c37d0702371a29ac0111cc9095612a8f1a864f17fc22083270b15122e1c287331085108e205848b0845142631e85090c8d13360628491029219142af8535099a10fa230c491018a00940c142df88c24032166c0c705be0b321f0c3450692098c2618396876b012427a82cd076a1c4c1f0464f808603422bcc5490a9611a2262c45d098a00fc1dc864f000e110a286c45d0a19060e0c180fe8a2b031c28a833f071615e421e42ab8abe196433682ab0c4519662af861c82d700740b545158a2a146421e465788b61312170c93f05c207da21dc45f0bf610ea211c443087a17ec211447788ee0f5229ec19302a214f21b0c04300a600341b08542846708cc3a2405780ae150a1f0c3ff07c115162fd85448cab219c01f4455892a11522ddcfc70bb63f0a1eac56d071a12c21acc3cf007d0b0602483590b42012416083b686b316841ea85bb01f90c562d0826d07a20c541d9835901b1193e2988537076519363c887bf126112366c180111951019e300803f00ce12342214645875212442af813e8c870fec1a9463b8ae60dcc2478289087d07f618a81fc8c6f004474d44df89be37c231ac07919e6004472c44e780223ada262c4e7098918ce0078d7a8c6333140078d748b7b00446ac41ff998607fc6824565827e125c01f45558396073401d449d839607342de817c808f011c1e885a705ee0d24129855508d10a9607982a506520dc221bc931093a196a20ac5f90c3d0ec6097860d06890d360c781e302310c8e23c86b8854f1054261803e8513009c1a640f58092031c07a40e588f603920e8c2a7086d02ae2ae81d10cce165c2b28563028a03c4055811a84d30ccc1344137808a01046b840538006001c1e9900d0512014c09b825107fe0ff4042803e8513000c144855d07620c8a317c007201a150c203c1c5082a130c1b7c401007d047e001850b000e0dbc203811f007e094c1da462b8716120c1b8450b8716142a14dc2ad053518a674280151b7d183e120825d0a5706f40dd81f9037e14ac3e4460b818e3aea303c3d30a5116560088d2a878f07a41e344df80223312258c4b10b29131626f803e83ab187c31184c50eb5074e2f481d503a600ea25dc001000e03ea147c27f051d0d36289825106d10b560e7834c8523031416a410b8522042a227c605089d0f8606384ba879b0f341f045f589861faa0d8c5f70361082e00f820a86cf14541b344038ae2100a2cdc56b0376166c0db45e984b2039a07cc0c301f10f7e1ef81f50bb9178e08a80b08bbb) (ReplayFast.packedGroup 6 0x11ca042c043201a0d8410e83d30a8623e40b48084813705bc04d46b59a76004474f416182c21ac665880111b151abe00a800f19cd1ab600a8df48467064c1198190867b0cf4171815a8d57094c27d4161802a003c670415b82b605841a446a984521772351c6a30d4f005435346a38d46364a053cced014e339a22cc015002232ba075c0eb08b11a9e0078ce88d47004465b4699863a32ea349c0111d5d0d961b28d2c87030e04656468b80f21654747467f9ca61e44727466d9b1200646e346678cfe3a7a31dcdf312c23a922d5c247013d14f6008800f1b190b861e7804909ea16ac17080650a7a050231bc45d00b118c626c80948c5f030c2ea4487871a121a311c5a508fd14261ed8463069106660cc861c86bf32cc00a8ce281d7152c2988508810f0d7c1b6826901d6021c0ed45e3844e063a276c5db09d90d7e07581fb06bd13b62c286490c3d0b662fe84ed05b1100e2018021084a00fa2e7c2d11c3916ce6be800f199916ae0c98191067a08cc0a04599857a254a2c9c191031e091c0f182b6813b008404e452b8aea14aa18fc025063d034e13780d280a318bc02844d5808a135214dc04905350f3e22e83ce8b1b0f44430814a898b16841e884c50691158666580111bed14a62d083ac87030e046e644f98a8a39121f4cfc31ab215147dc43bf88f611e478c43a587e61ae41df83a487133f341df8fd486cb0df47c0421d8aba087203bc07701663a3a166c26f06c9015e1e984f5059a219c02b82dc82bf008c0af42af87a214a2153c4f90a5201241f48140838b06fc1c44051800e07141e9805107710a862ba80070b460abc1fe82a1054e1582254ce37016638a2064c4a90191162e01285ce8afb004469e456b8b3e17e434342199a920044755414b82960864110454d80223512286cea90022351a271cf1d0a8a33e2220c3330881041623d81050d810ca6194859889af120427244d5803e2002264c2590c4512661e88422891f23e41a4423b8bc608ec2f9432788060a7418a428f84fe0a3a18ac4d50ee6100c01f426d862a0bdc144826c8537031c27a8326851f15cc011828f01f60a6c16941838a9614dc29d818289130e3c2b586650961120e2a8854b09f511062d0847e880311b43fb43b58d2216ca0b3c45302cd0d9e26b854285db100427742eb87f612fa023c007008e0342160c3d110b909de22d8276856b01041ee858c829b030c13f814c819315c4061840f093209fc064416b88a605aa0b8c3310ae20e420b5c24d0f210276022802502d602b404e81710b550aae26485090cce164c2be42a380223ab2148c0111a29095668580111cdd052673a80111a21051e1c38ed0812306fc44c40258122009207ec3851ca1024e0078cf0809b01343628f950f923e62026cf970f923e6a012c025009a13d402487130521013601284f5076a031c024804d05da110c1fe85fb024a0b940a88039032501360128049018e0ed427a848309120b0415181250a3a03f42b184410b6e0cf2012c04d094a0134271802501263b9c04984e3004a01340a481471e31052604984e3004a01340a482551dae15d431d841902260d9c78981bf06ea24c478b41498126138c012804d02920ad476b4149809a024c27180250a1a3c4c30083310aea10640899063037e0dd44218f148127138c0a3804d07521f6c02684e301263cac2ba863b0832044c0a48f69037e0dd44988f6a8127024c155804d04de091415e848e8557138c0a382aa8127013404983e4845f004468e409389c60bac2a6804d0c02024c198866d20c615d47a04093809a08bc0498f40845f14340268419022608bc0df83751f76210c7de42eb8fb6162c02684e30c4e14341758f2a8b1709bc275c241048e071c0c944e3809a126e03c84919a5a0044748448f9f7e1e0475a43e58ce634721d4cd5100223aca194c3290b2d0bae2ba841902261a4c17583670d3101ce2488d82809b0ea40268601018e01ca1d4c4e10cde1c641d483730a9a18d2130c6371a6d013602681470a1601340a3866f0ae217fc1f28635018e162c130837380f207920a3c571091e17fc1f280c709360dcc21f800109d6116c271404d828e0e6c012850b028e0e6c012804d028d18a603c82739a0e003c6d64147828e09cc251ccbf002237aa139c631028e18a425183df0d16153471282731985128e2518015001e32f234eccc3002237ba341c68319a518c60a3850a8a6b386c0098cc2898f131c318414792ae1a740a3839b0c6a0f7c34582ab0d4614d468046a38d3e106408981bf06ea25944988cff0022398a34fccef0022395234ec14703ff07fc0088015194d07fe66b800f1b010706677800f1b31051e0a386290d3a1a7c1ef868b03fe349c7b881c120591a7e0a3869f0d451a9603c8d188d473d6c0098d268d3f1f6c314469d828e1a6e81f8cab002a336a314c147073618a433783df0d160aac17586930d2e10640898699837e0dd44988d2500223a2234bcd050d2b004473446939a4e0044745466f80f234640088e7c8c5301e4337868d0c76106408981bf06ea18a4349857506ce24c4692800f1b851a4e3418d268d1b34140078daa8cdf34641eac00f1b710c7600780111b2d051e2a683d5028e0c741ef868b0cd615d420c8367037e19bc6b680111d9d19be33780111ac20d6c6b5466f9d8a0d6c766466b9a2e))))) (q (q (q (ReplayFast.packedGroup 6 0xabc0ec84090f0a08140f18193031e091c0df81ab034e0d5c2ec83fb025a097c7dc41a79f4a3e8c3268f9e825b0d5c23680ff077d02862cf80e9058615ac1898311061e170c1d683df055e096c0c981910d1e03040f181a709e204b420280a10f0a0762195c54b072e0ec2074c6d10b86167c06b838f127e041c0a880e90566415218fc0171cd506b62408446818b06b42cb40678c02031431b806685ef03d42c5856707c90ba600f802510b20ef41f042e1804a159c79442cf9e260df467b42c1818e0ce2156c1c7031d0aa60bc849c851b0e1c79441258a92144c092424f8aa2152c27d81248487094c2e3423190f2222a111c02501c2258444641fb92c2222a0c1ce770022344a02ec5a107a20b040128223030e07ec2628001000e17fc2d38349059e0fac2068183001e342468a805d19dd061e1e78187007e0aa41a04223891a0b743274139890e0dba004c3350016002419984fb02aa04e2110c02702fa098c188827d049d03be1cc831e817303bc38f80b881630884058803b051902c60588484844301e40588127004a05cc71680b1024e0eec0b98e35044205947154221810e08820b9c11307be1b44284838b061e10d401f815b02e607f60fe836884430094111823b0442131a111c03b039e09d420c832a83b702c409383bb03b100ee1a580b1024e095c0ed8573088200ec0ec8223199639142a28e3c8447076c0588127044615cc22083df04ae08c401dc1cf007609f42cd42238162049c0ed8573088201e471a865b1c55076e0ed83df0a15076e0ed82e1098e0f441bd868483b70bdc081c32d110a1a12058c223076602c466a8cc3057a090c1268cbc81ff008c07f80fb02da0ab40ed838e816302c4081850b07be052c19b837d001e10746bc410384460ecc30281cf04ea040c17480ab0322063c12381e3082e108c1a881191c21108e0078d7286a310c41a84417998632fc2188cd285d3073c13a84c68207073c2b780230876040a111c0b10696076411183df05d2098c2bd800101a20bdc20b8e271c3e19747014417828a078c1a581d9082e046472544178af60dfc1688e1085d30f7c0a5823185ee08c427c8cca84630b4424442238162131c04381f5028a01e46628e2b0a8a38ba081c2e9020607ac18d8231065102c611180b1010e131a058c60504460a3420581cf01610c060c485c8816302c4180440b804e15d410b840b0a6e152c0e4422384460a320b9c17302790c0e20c81cb039a044c1cf80ed004e15d424a82290ac6177410a83db0926115a152c00708320734089838b004e15d4094813b045217741ed8565030600fa111c223004e098c0a58025054a389c2e78e1e854b0f7c15242e18c66332a152c0270aea17a424442238c0a167c198820f054a08ec17081f904450b86302859f0662083c152812b04ba0b841ef80a310b614d2170c5b3099a1a0a0f7c1cd0b3e1252058c0b1060608540f78940854b009c2ba81cf045a2314152830305c100666ff80191c650fd61be8586872b105c1bc8cc4838b044c0e28418866f003c6be41d983b20a361468e2907be0cae6bb800f198d0a3619b850a83b3076403c828d1c5a392419581cf0af6064470f86d31c150cae722832b029638f2195c54519950a36146832b1c650d460078d7e86570f7c341428d88f20a340e784df04c606442bd8001048e034419584311f9a3822195cfcd1c390a3623c828d1c5e1edc662428d87be0a3409384230932156c1de84cf07460bda146c479051a0d2409783d106ea0d441958e3e86a3192c1a883f50b96160a0ecc59f041e15cc1ec81d9065e0e542048467198a38ac1bc83f10ef1119e19783950812105c3bc83f108cd13d61c680d90169117e34e83b30a4a117a244c31d19a912160cc812688bf33540088e0085ef1ab46bc4199870e222c2fd802505ee000c131850b08be21740978397033606621bcc37906fa38ba17bc3390a15049e0938dfc83f716341e881fa85c308542f5859680af13d402480c706720bdc02b82e084ef0314300805908ba09da1d9c3b3004a223a219c011198d0ece1d985670a150ece07a84a4871f06440c981f30aa909de0628067090a09da08bc2ad022d0b3e1d984330c190aa61c7814a81ef03dc07f82cf05521222245c08709c1075e011862e827f04fc245825b03ae053a156c2a9055a0642369c2470861127612b849d0bc50d061e8845b06810a2e145827b045109de3008277087d1b4612b8229031e064c12c85548c1b11a4306825307651b3e687800f1b6501ce03983df1952005466c407387be004403943b9802239ca1dbc607038107ee1dc81fb076d1b362b8833108fd1b2e0088d3880df010c1e980bf00dd13be021900d0a86014c84684ef05391b2671083851c451b1e68d800f1b751b1600a8cb48d870c0c31f46638bee04fc331861e8d7f003c6724657801e3642244c2ad03190216012808486df12241c683b085bb403422d83cf06de195c16e401d866a007235ec48b11850076062801d1fa114f672e801119ed122e190893f027d11ce0c98191027e0c6449d435f837e122a196c53d06bd0c5e1968cdc84cb004423941db862e045c1b58348833b09940ce812e810f0db404381db04ea12cc05f432d9a6a34ac1968d368d77192c7d94569866616842b4448f99be11ce0078d8886c3123c1a241698336) (ReplayFast.packedGroup 6 0xcf42ef8021027a011404c8456844b051c049800301c23b7c00182631e4a024478685451a01051e028814704c2014412f85251e35024e0288093044a3b5c76c82d11dc1089611282650ae6000c02885e91e350a5e0bc817c84cb089412f82618a4a3c8a12fc2d11a060044733422580a2051e7738ee905a23bc2049c13300a2000c0498ee71dda051c1318eeb012233c42a28ee481271a7c04981c38832072c0e681f300c61a220c3c78104ba1d5c236852c812704cc2b982250126000c13185fd030e070c2b38f06838715cc0e18f0b08ca114c12687570f020f5c30941c38266000c2a2847119fe33f432c81c30f01024e099800304c601447818f151e260b3c78b809310861e743c042258006098c02882251e060b3c72e86431c1200541548d9e844b000c131813312ca08947308235802233f2112c961078e08942a28e0705523672112ccbf0552329a0c3c4e3030d083e12c8414830f061c78f41fd8a7614e409a41f382260e2c12981fc812f10640e68003012e06c620c81cb01a305cc04ec00304c608ec08980ed01a20f6c04e40d1822603b42ee85c103e6158c1b8409d88061154181827d0c81025e2ba809d008a0f6c354409389fa0146063863501a206c402880930422369400a84ac812718d4029822480a306c404b80510126083c00182630c6a3c1c0298cfb001e368a107c63501223c3c10885991b39061e7828f1d0123044c048841882f70c8418c81f702a1024e31a81b106960844049817b1b4e1d8c6d0417b809607fa04bc09300a218d40688ef11dda3bbc0a386a11dd2000c1318eeb0ec63b940898097113101460c38635000e03442d1817b077a01440d882a1041e3c2478384071b39083e31a80d1030e168c028820f044b36940078cfc841f18d400385a302f60ef402880f5041e36842038f1c841f18d400385a302f60ef40288093041e104c792420f870a16a40f4837d194d06c61c3869e830f18d41c3800304c60eda049c63501a20e1c31a800b0126168c10783b681270e1c31a80930ae608747688ee11dba16646cc4093870e18d40498187046a097c0d88ed1044a366a12fc3870c6a3b841128da8846b0e1c31a8edd1b4a08960c5821083630e1c31a81b1031608446d18ca70bb63674001837d0b0e1e743e6421180060f4c1f041b18c6a366476d854306ea08420c3c3870c6a000c2e882631daa3b447708d99057a0f4c3c5850508da3f940d8818281270e1c04981871dc2166476e4187830e024a0c5c003000e044c08f846b03160ff41a4817b053a158c155830a830f000c2f4800f1a0503460038047030e0342108c09f043e210a09bc7631cf104ce1ef81fe82231f140de41098a9a3a9a045c5bd1d7901ee0f187c480db0e1c1b9403186ee0ee41ef83770bda0cc411e80410e32133c01285db002239ec0708e79084a01ec201811106ea0f740aa88430b5204f40368031073a022c440403b804a0cc40848d0706ee0b446878d17007634440708d150ae210943d783c712c2133c39e8ca9026e222c159823d064e0c5466c807b03060b542e68757027a01b4236860282130cc4059823d19520f0c084856d1a1e0f1c6888133074504261088d11021204ce26c81331a2d0846228852084171a1434d843103fd07be1788cf083b70fec476418586960f343218e1a81d30e1c074818483b33bdc7c78f8d035a3e2a074c0e9018213820d5c1cb128103a613a81cb03ea0514074418581820dca099c0c10266005418f4133818202b62558dac804300840128331030a1a04056412d84c204b42838e98825b05ac28b8e58824b007c0c882150622096a07fc5fd0ae609f409940e98be6211a060c03b014313dc3008558807700ec039c38700e50276112809c80ab1164247404f818603fa01dc32f02fe0f7c05085f9018200ec1318145039e15ec1f6800103e60644108804f069216fc14b404f867e16dc092836080770f7c050804f055e0cbc0bf85f900aa03a4011812d009e030443c803a81d3013c197817f07be0abc060803b014217e42af8055058e07340e5806303560ef41ed85f303de0c3c04d815b027a090c0cb836b01f2003c3c680e88357013c1a583e0818302842af83df003e082c13182c7003e17cc060804503dd01561ef832f00aa035c05886e9035607646ac8d271ad2097c68041d9910a0cb20d5cd4f1a3a352412f8cf681af02f443c87631a9102f643c8d5080ab098c0a2801f03c61e1401d404f87be0cbc0bf82af01ae015413181450af6009c00f82351a7a32bc6a28d3b050633d42048cc720ae11f41fb804f0f61015606b80a107be0cbc0bf82af0356076406186e90046076c163800d039a02f430482a5195e351469d8d3f08120fdc32583a10f0a01543d941d987be0764132825f1ab2338c189c26f0f01099668f8d2719b6114c4b3425f8d0a145c23e875719c9076667a8cfb038a34020d5c0d70142157c2fc83df1a86009c089841904760e2c0d540d78142157c1ef80d7004e044c20c838b073e06ae0e681cb048607bc031830f0136056c09e41a79b8a24c46df412d801e03a66f08ddf1bc636f46cf85171bb9026e187830505a50116022820d0135035e1ef826481430cbc2cf83ad01d20b0c050810f03b2035c3598b5a81af0cbc050810f0b860cbc0bf859f01ae03a4161856b01420c4430483ad07be)) (q (ReplayFast.packedGroup 6 0x30428d806300ee030403e82a3007a0114028847d00fa02cc15082091f261d5c74a40c1807a01f402880b31a6235841508d4a80ef018c03e8051000601dc6b0852701d2357203bc063002201f402880031d8a149c0748ebe80c700842a08044807b00f4031807d10f5018e03b802100a201140638517007a041403180e91f5d018e0828077008a0084063826f0c4e018c1c3803d00fa17e40608f3d04ae18240c5844510b61882082c021008a031c13780630482091c08240c7818e01de01e80770a19031e01e80c701d2039675280111a81031e01e81090042018c0828247048209742ed85fd018e0e1c01e8738818f15cc06185530c7d018e01e8051004202cc210806280ef00f402880b3018e01dc0728f7900a202cc01e842100420114166809f0b3a3dec12384a9026705e41c740e5807a014405980770842031c0108045059a3dec04f859d0b32091c25482971b8d01de06380e500ee00842d5810480ef014401e82d100ee00f40078d4081cb0144210804707be00f433382d100a1031e1c3803d00a202cc2108f3101ca060c0638f3d008e0b4412a4105832606440f1835e81cb0144210803d070e02cc7988021057a0b4412a80471e7a254c2ce8daf028e222a067c02110e60112063c387007a014401081671cd901de7d082111bb1018e2ca8076807b018c06381330079018e0998051008a11ec03e80b300c6033c0828f9309b63a52067c051016634d4213845319b9018e0108051008a1b0423d842b0a46109c27f84a7095e104430280b3033e03943db8b27165634dc3e8826f00c6033c071419f80a20114253819f06fa03920cfc051008a1b0423d842b0a46109c27f84a7095e104430280b3164e2cac3e8801506ae05a665682a919890416022805108f61eda072c051084201f42bb807d00a202cc23040c780a2031c0728255008a014423d807d004202cc0038bed17de3cd473582030d820414224844d07de0fe42d087230a8e10ac26e8f370e4a027c3e685990796092c12482670e7e1c3a072c04506fe014203ec00300fa0ddc1c381690e720144022838702d203941bf825481cb0e1c0b485d300fa01441b38044814b185c028407d82d20e1c02880b303c900f6010804504d606840cf81f9008a014423d802104d602cc001800706aa1b0407280e307d6057403e803d014a33120c5c05112ce0112010c0210316348400880211d0a062e022805102d2000c337837705e20a320b4c00304c50086010866e82670114178805080430144063802081a310640e5804501aa0342010c38702d20084794825500a61a32010c169008a035400181a70aea10640f981cd035e06c41178053031604cc19e8021027a07f404d81768363001c136822e835f001c0488e8704da3a020d3c1691ebe0844363416982d2069c68d801102d239fc0d3c05105a2069c0088e8d0122030474341a79a5203040488d2282d30e1c34b40c785e20112061c00303e10146063805101860e1c2c440c380a20e1c738406388620112028c4cb00a2000c131819501863dbc7d380630a05030e06180511d4201442be40c381860044196816909960144108841d1d55030e2658195018505a6265819506fa030e68f806319c50146265805111b5027622a863c80a3000c028841904c6048c0e5804501aa030c04e8eb701223ae2099c419039608cc17c841e824715d4005847f02e6070c2d2808b8aea062a028c08b00a2132a08cc5750006098c1008483074e168411d85c480a3000c131841902320734304800302e6044c1ba8419037e098c02880111d6e210c75c4051808a10642ba88db04de072c00582410f9a091c6ad8193054217e41078d4900a20a4a08cc119083206fc091800304c6139a08cc419037e048c08c80110c15046620c81bf02260dd449881191d79048e0018263008a347c6a98d5906b6355a08cc0450b7a004468f83131aad030e02280d5070e06c4001826300c6004469e8d5301223552031c00b000616240d38063018615cc0918193023207e40de825d04fa08e4099838f0c45048e2b98063000614440de81f90233004421c8d5a820306240dd81af0371030e02280d506960a0c2c481a700c604040c7819103c60e0c06181191f91030e06180448203011406a834b050615fc0b480c38902048c022848102020a1444986a1018505a6001826307d1048e7e68d4880c70cb40b4849d0696048c13e80628247000c0b482570bf2048c13186090482091c30f422586ea0eaa091c045065a05a424e825d04de0d2c2de8063858617e412b806302461a220b4c32d0182000c1318225045615cc2fe80ff02fa05a411a878104ba18fa11acfc11f6e15146ab422b8006098c022822b061e096c0c881bf046a09bc240878109ca355a11acfc31ab216ec1fa422b808a05f41238011048209bc6ac42258006011418881cd02fa091c14c829f0ae606d40fc824104de3f1c32c8fb880c715cc00185e100c606f402280d501361b0c09e864703360c920d3c589069608441964147a01a0bb414e41338f02355c0078de48187000c7a382631f89024e0d38dc281070854115808280a3000c1ef80e11aa901160618635018e0e1c09980510006024c0a3849f012604cc0288003008a3c5412a8f1904c63c4c0488f0308f21edc67b40458266089411a84ac804307cc20c85750006) (q (ReplayFast.packedGroup 6 0x5067ae8f59076a3d5a09fc3171a5d04ee17c811c82670154196820303fd040e081805482031874312855f020104b67038e0b0ec6383a091c2c109c1048602a86770d09047e0938119023e39246fb8e1f1c8e3914725864b049a1e0434885f50a7d047e08f84530c6219fc1268e26823f38046fd82d10cb605941a383c11c5104667208e3f1c3a37d40b58e3c822b0cbc006410f9dce34747b48f6d050a3d7a084c00f1baa35e40ed8dde820b01440e7856f12320ca2028c91900a103fe23d86b88007000c08740fd8006093a07dc003047903de00180f681d7000c07540ef80060a9a076c0030711037e00183a481a3000c14740cf80060d3a064c0030a5d031e001813a818b000c23a40c380060602060c0030fe5016600180588173000c2d640b380061752052c0031fa1027600184b28137000c25a409980060ae204bc0030835025600181208123000c3a6408d80060d0a045c00301f501f6001843e80ef000c21e40698006110a006c00300190196001814280c7000c0a040538d4219ea028c1cd0ade0312023c0fd1c9901166d783c91e7900f60078d0e8077000c1344039862203fa018c3110135008601380c880170e1c12a40078cfa000e003838706e601441c380070016095401082d1007a000c01d804500c600e473a8961078e1ebc39e888b1b060acc0184039807a01441c380070042000c0058255002200ea005c045007a002c003807d00a605ec01c813e808b0e1c00380510842011c12a83df007a002c2b8821b05a20a1a005c00b070e001c16b4039807a000c08f846b07fa1602005c387000e018c0108051008a145c0c1826f08fa08fc12084270c92091c2228624800f00f42ba80c30006011406a800b0072115c187806900ca001c1368053127601dc0c940698016022c1d4804501aa019401e80030aea002c01c8457061e04ac17e830503e604f40ad825d0042062c222834900d210b2045c04500a2008404580d3007a0194089838b0006011406a8575001600e422b830f02560bf418281f300a204f40ad8155007e147c045808d00c6008428b83df04ba3b1c42d8045007a15d400580510186073403e80b90c4a11144b3408d80c60114028847d007a01940898375000603542ba800b0072115c173812b04ba030c0df80210f5e08fc06782410b0e134435b86510ca60b242f385e501be1c42045c03d0aea000c032804501aa002c01c8457061e04ac17e830503e604f40ad83df00c6022c00880911d91022e01e80650016018c0488d6480ef04ac12e807680cb00f401c812b04ba008442d803d008a03542ba8003001601f407780c3039a094405c86250016014403180210166011406a812c807300e401e807d00a201942ba85ef018607e40e680210166102c18d825b0412078415e862c807300f403e8065008a03542ba8003001603bc10b808d0aa200e42f7810107fe0f8c13884e080ef091c120802080cb17bc0228247004210c401e8063012200e400586448073011406a803d00fa01dc2ba82170132045406185ef03a20734074806500720c041d3813c80cb0144210804501aa00f403e80770aea000c00580ef042e02642a880c30bde074408082590232155409e820d00ca0db4205407780ee00f42ba80c3008a03541ef85df012d01de18d803d0bde15d406181cd02e6096a005c03d00ee002c0954077811600f42ba80c3039616c412c80a4801700f42ba80c300c6068c2958095011617dc03b803d0aea0144059800b1d2e05fc294809c814b022c2fb8077007a15d406181cb00fa000c2d884c90c3e094431c81c8812b022c01e85750186072c031809504b216c42958011011617dc03b8051007a15d4059800b1a6605fc2948d3905de34b204ac063011617dc028803d0aea030c0df819303c613b403b80b30f0a004466281331a65022e03b80510166022c283803d012a19a403b808b00a2008412680b3013e1b2a04ac077007a014404a85fd011615d406180210006061c02880b30a0d0256045807700a200f42ba80b3018202540528f84812b025402840c18042014405980c11f0a134c7c440c180a202cc26c86ca813b3a441778e9c8117022c03b8051007a15d403180210166003c6c385251d3a05c42fe8e970442091c307408b80ee01440598cdc80ef00f403180d1013a01dc0488ce680ef00f4031809100a200f4091807701a2027404585fd0aea030c0108003030e358a04ec03d0aea030c0e6807d024601dc068808b01fe044c07685fd013a072c1b88157018e041400886568117022c0608693020b00f40488062818300f4031809100a20b440088eca8117014401e8063011602441688d66811700f403180911a9901de045803c80c701f402880b300c603040828d311a9601dc6af41058182018c01e807d00a202cc0828f951f76014c0078de8820b01f402880b308c2030403e82a300ef00f40458076818301dc01e857501860734031807d00a202cc0608d311abe044c16881231ac203b407f8ce50bfa155404e81570d8a01dc063c03d0aea030c0e68007044e0f7403840c180c601f406080111d850306028807d0166118401e805100ee003c06085750186072c0e6807d000e044c168812301da004476285fd01fe02741b8822707ba056403840c180fa1d9203bc38700fa18aa031c38700fa18ac031807d00ee) (ReplayFast.packedGroup 6 0xd40c3801a803b0e1c2e94019870e006400b802d1a0a006e00b802d070e1a5200cc017006a009400d80190bfe02ac014811b06760074261807c805317fc0798665012d00761c9811a8037005c01682c10cdd00660e7856f020a06ac0c6829f0be20ca200bc035004a006400d8017070e3cf200bc0350032009400d8f63002e00a419a805700063e8471c82770315006e00c8017066a006c0a18029070e015c37481fb04a9006e0128019002e0b0400d8f611f5200a421d8fab00a609dc7d6401b8bb6006c014827705820094014843b003a078c0c78193037e091c2c2809f0d763ed200ec025066a1e140ef82bd000638ea00dc5db058200947b282f71ece1a441da87950b21005e00c8025002e3d3c0128500802f006401a8025003a0cd400d80a5002e01347bc40178032007419a801b014a00bc0128f77002e375a017c025066a029433685db004a07a41e385990b6a0f247be80c91ee5007600d8029003200d401283871e763cf479885db003a36bc02281e90b69006e00c801b07660e1c0148035004a00bc79e896101ea0952017c3b3006a009419a8023005e3de407d804d802e3762017c205004a0cd44b0830901ea03ec6ea401b8032006c012859d11a9006e012844b1ef9006601a807900ce00bc2fd85ff0c02006402e8067005e157c300801b0052008c08a82c7039a17a402c812f069201341ba83bd06a621641fd8e4280b300a430085fb085e0c3404084bb024e380412e87808037019c01785ff02b6006c34d404d804a04bc1a483af00ee0e5a017c02f0142019c01783b307f601e406f835708da0d4c04a8364805f01740338079009a10ec0148059058200bc34d4059887600a401a8e1b1eae0bac7aa404d80ce01e401a8059058201340cc405980ce01e4056805907e23f5442c84cf077a01a42008344815b00d400cc04d1c36049c00c8e3100a638d2026c20507f6013202cc05d00ce016400d869b0d0a03b40148023022a0204056812708da192c3db853f19a9006e02e833502be015c00d40ad818604c40344081840a0fec1ab808108da055a033c06700b90286300805908ba0bdc3388028810f254c2794073801e373a02ec38706e600d4043805d070e01cc3028f2d05c209540ac82dd0b261af4239408780ba0e1c03c888b07f6081401a85d706a61e141ba8f2d03ce07a42ed82551e6a150c6d9405d870e017444583570b3a11b44a3866a80e70e1c0c182c106e5014e34882bd00a5013e04c8628806b013c039803500520cd40af84e0806b01cc1c380a1006901ce337804f809e0f7c34d404f858201cc1ef8029004615ec0a58067010e013c05380b902da0e3c49f8215037a06d40e68106814f130408b408784ba09ec42d838e8037009400d810e80cf0cd400140358a4a19aa016c029006a0f14033802d070e19ac02e859d1115017601483350dd100d6036802d8af600a6014805d003600b40e7814504c6053c0f68239057e166c092402d8052006c02e802d006a0b04017403580f21452016c02d00520cd4056805d014a021c16080790069021e016801b066a00a4056805d014a01e401780358a1600ce1fd88ed097e34ca017c5ff0ae603ac02c845b0ca900b60a38029066a02b402e80a501620f7c00d85730bfe418c03c802f005a021c0198f8907e6081403f403380ba16ac051402f8b3a34e200dc079015a01740258147005e120413780e506aa038c0198295019a12dc00d86d9021900be0148079066a02b402e80a5005e34dc6698057017900be0148335015a01740528011014e0dd41be8033005e00d476181cf0176046c0578786814f00a403c8335015a01740528e9b00ae3acc82e8dfe80bb02b406c805d0246051c34286a304de06b405387811b1d03b63b480a7802a1afa02ec0ed005202b427082c100ba17fc02c80d90ae603ac22d80a702c202641ac834506ea042400a800f0d5e166467641098212190c651410980220c742ce8d6e814f029c2928698814f005400780a70d4d03b627080f502c2159c05640d980ba00a40c384e080bb00a419a80d90ae60e4402e80ab02d613a202ec029015a036419a85730bfe04241c8805d030200540768ce08303149465d4109815a00a406c805d0bfe009419a80030162037c08440d98052051c06c868502f7073c369819081b302b4342817b0302138406c8345077a21643584181828e0894056417b82f6003c00b8147015a34c40d681231a6905ee0078015028e02b416086a7035a3392072c431028d02b60568057030102b60568029066a029422f817b03020f7c0724077897a01da0c5c02512c214947d84187858202ac0ae40e5804a25840724181804a1a2a0bdc0250d6905760828144815b009402a405d8bfe15cc2b44029870e00a40a3815d015a16840bd805d002e09ca0bdc17b057a21cc14d8db4815b00a40ae805702f60af4056801712a63cda0bdc0f50cd500a60ae8025007600a416e837282bb05740128179870e1ce20aec38704aa05740a380ed111217fc68a415d8016159c0088013070e39aa0a3c15d028e14f20b8c0111cb9057602b863482b30954064866a814b007c052414780f205640ae838719de3b4c292866b0022051a0aec15d0c6905ae0e7834c82bb0564174815b90f2117a0acc0251201055e0ae80c2828f03d412a82310ff239520a1c0250519)))) (q (q (ReplayFast.packedGroup 6 0x1c40338049027a1aac298853302690086089838b00ce090c09e401f8d3a008400d802d083206fc0898375004e098c017800f003e3702017c021003601c40168419022606fc1ba802704c60a940b9830304fa003c0494021803601c40168419022606fc1ba802704c632ac3088d23054a05cc181827d004100b601380908043348469289311a4d007e4218dbe8037005c00d8013003e008c13f869b0d3a00ec06b88790ce5007e00d8013002e007c0088e8305e2395a00fc1ef00b1006e009801b003e008443c8017093a09f40168011005e098c01d8ead1d66074c755402f84ba06a4488402d893a09ec12e88791222005c0d4803b1a9200961788cf68043006c00f849d04f609f412e8017002604b41788e491996135c6fb401f84ba244400f8013002e0d141ba832d06f6129c342827f03fd007e00b801b04ae14440c9801f016208a413e81210659007e00b81a90036073c2888193016600b40e581f70026007c2fc81d5099209fc2228132803f005c12e819303c6091415e81cb03ee0c3c0e782e5077a04ec355813d02ee09fc00b832d01da1a1418e8677070a333a00dc25d10b606440c9811d039e06a408a83e105ca018400f812f072e15442a5801a803f005c0d4811500c20b942bc85190037006c145804907cd006e0d4811500c21dc400d80b307cd006e00b80e90189002618780c7014e0342002c079004a01b40028009003e3a5c0108e5900360dfc009401b8662009c00d4021802e03540118021002601340b280e11d39008600b802300423a6c07084a11d39008617d81f90cb1007e0368005003e00440118009005e004c0b28021006500be004802f05f607e432c8d32805f008c00486751a6e128469c401f802201b40028009005e009c00f801319e603fc662402f80da0014017804f001234cc0288d310eae34d44b083c702d1014601a87571a69013e679847b00260cc407d8015195900be0368005001200bc33c801302ca00ce33a8d38805f01b400280090cea00bc7ae8f9d01a63c02017c06d000a081c0044025802e132a004c04f004a0024248805f005e014400b8f8b066600ec05280270046016c717402f802e017c199802f007602940138023002600cc1ca8e2d094e3812017c02f00d20af403980130aea018a039c0170696021c039402f8412005c009802f00e7372c6e8838111a500be0078d33005e254a034cdd31f3607a43c280991c69017e2b983d900be009c01d843700c7009c2f4405f802615cc1ec833300be01447cb80a50b3a38ba02fc03300be34cc71880a500e5017e2b985f70bb6017c3db837d08da143a02fccc51a7202942cc8cac809f00247aa8f511a32013c00980990309013e013803b07a9009601280091ea23d5c7ac804f1dc63d540318575004e00ec2ed8db903d21e140a0805f1c35018e00b8f530026113c101404f802e3d547a98023007636e418481f905f63d6c266801308f21edc68c4025804a075c02740519f2237342cc8953005e3e5a027c02500123e047c28f830bb6013c0108f87099a1c640fc83091b91013e00b8f811efe004c696836507ea234c0df80dd1f0d009600b8009004a013c7bf8f811f0e3e1428b8ef4809f002401280170666012427080a500e2004c09f81d90cf2016c1bc8354804b0144012857300120e1c03183330092013c03880130e7a0af47cb80331c690146012857300120144031c0171efe3e047488f851f06114c12682030c1e004a028c2d9013202cc25c8027081900962b98efb1dea3bf401283d91e01009600b80511ded002600b81cf0ade0024012815d01ba3bec77b8ef51dc63bf41ec8f0100a3059c72c402580a2009417a849a80a300242bd8ee2804b05ac23b400980123d440a28099004900260bd856f001205ac6968d3707b234e2004c009039e06440a7801102d60144188825b1d220bd474e4051828a073c0a78051011100260e78191048e053c0a2836301520afa002c0050011016e009867906ad0026245849a800b01b427080e90736016c24e80630162000c0b784d5000a0234299800880c70104038827503ea01d403483bd00c501c61988027001901a63c6801280c702fc138405b802e07d40a88041014603a402d825b00060b6c171806300e2155c24182c480af10640898129039a009c2ba8057018e18242aa82590326040414e81fd092e03e2033c419039a072c0138575086a04ec2a782f28063009c2ba81fd006205da02ec281002e04e405a40559b320b2c7f7900c8027004c02a405b84ea028c0e6806a80271a2c00986b502f2033c1ef863b002235044b08cc68027016c68d80110025016e00983870e6e026400984330d16004c00880550c0e16746a340139cfe0e1c66f8013013239b2009c00f1b1237cc0098e8f0c0e1674754404f814a013a02cc0171a3d015e20780dd02520532029c0170bfa0cbc0bf805304fa00e436182ff0c8e1984192868880a70c6c2aa821501060c842f1404d9cb2008474d4019802e0104031815502a60d84172801903250116366838d0cbe0d141ae85b9096100d60e780dd0b3609e413e858f04b208dc0a2402f856603a4077402d80b60f82014c0071115006e07d84e08033054412d401780320e1c00b802d006a34140c386a48033004c1c38019002e00b400d8f2703d6051400f802583c61e1470d401b802e) (ReplayFast.packedGroup 5 0x8c07b808b02ea067200ac3fb07e21292007c0090ae617dc00680010326006c0a2863f03360aec05b400d801e0024000819302e6019c00684630c320eb42d28689032e0a22007c04900e1003600d80010012095c038819304b2009c2ba82d300ce0d240068049001205cc013832f01f60f9a006c34904a6147409e40018002004c00d807b025500060e38001001a008400a8cbc80030034000832f038e000c651400d802e00342b98001065a003c00886850cee22146b780991b15003600d8001001a078c088802303fd00361788017065a00060f1800900360cbc06783df001a091c0c4841900020dd41a2812f0a86030430d811b004a1f140db4025802e0024011825706ea04bc1868345077a004c00d85730b5e06cc01282cf0f0a382c016c8851c1d00962048013004a08141fd89a1104a036c4ea40258d9210c4023400183c61e140168025001a062420c80cf0012095c0098227003600c40dd81b7000207e401b8307094e005c067800900260f7c00d8e0d0cb2382403283d3201a0b7c192837b0c32191c70740318ae6234c2538e0e805b0cbc0af4025801a062412380cf03c61e1400b80090832006c70f8e0b086239242b98035036e014c04f8e4a801b005c06781e3004a01043c28561068a0dd4197800d004601c40098785019e129c2514025805a0cbc1de833f07a60304089802300260094067885909490096009858f00621e34012803906fa0a8a01cc4a702e100c6009878d005f005c10c402d8012163c1978349025e0304013839703361892004c017006201c4009832f001a008c004802d019e01ac0c8819302fa073c0f1802f0c0e00e40ee8205024e04b408c888906fe3922017c0170012033c0188071005a01ac0c881cf005e064c197800d00460ad41b083d305ca03f401f403382520c34097403180820022017c017065500b600b83df019e006c0e6815103c600b415f81b701e215742af821d03ba077c1598687040a047a016c07b02a100261978003002e006c004802f002604ac0fc822d0aea00b419686a30d3603b428b80330d0a00540f082bd006232ea019c22d0256009c2ba85e919d600c4676402d801e005c01780130022006c116812b004e15d46c68d851b1e364c2f4802d063a1a14018c039042500be00b801f0013005c00d81ff065a008c2bd811501da1a8c01686850ae6037417d800903f215540ee81e301ee023c18d402d8ec60714009401b803600861978002803f0bc4196401b803e006c12e84ea8037007c00d8419037e044c1ba802704c60974010805704fe049c3c08df9126237fa010c01b004e0cbc07d801b006202c419e8021002e)) (q (ReplayFast.packedGroup 4 0x1a5c009800d00020e1c168866b0e7a0acc2b58015003200440074019870e0004168866b04460a4200ace79044639d2007c0e91a21003600b8001070e24d2003c017000a00040018013070e060c0068345069221841ba838b088a006c0078015007a001c24682b508d100561c38001002a063c0f18785005100561c3800103060d141ba8349088a0054430801b037e00640c485dd10863d3200cc38700023cbc39e84290566133c074801908e5006e00b838700023d147a180158f22087c498400f80020e1c3358349088a058c005400d800a000c00983bd070e0004014800120ae002a004c017070e00047384003802e00140008387126a0e1c00080030ec63452001c3870002004409b4001801e002400080030132063c0378193048e082a004c001031e00240c982590aaa095c01980c70ae60082001c017001a00040c7832f001e000c2048023034a005400d8561001a21e4009401b802e0034010800105060024009818f032609642aa82e704ae00cc00d8195004a0fcc191820513aa2684412807f08f611bc015810a804b0034010801306fe00b200ac0170002063c01181a5001a0cbc0078021000610241418013005e12941df8015040a2752011c00f0122058400b800d0205008600b800d0002063c004819304b2155412b80330036) (q (ReplayFast.packedGroup 3 0x522003c007070e001400085d2800f005c1c380050002001c445800300860f4c80682b106c200241568005031201ba004c0e70cc5001e00b8013000e003c002854306ea0e1c00084a70b120022007c017000a0e1c000804b0196015476c4007800a000406583870382005c00f80048007000c009800500020e1c003809b001e060c27a80150c0e1b3c1c3800111161e140f18193031e091c0df864d0c29005600084f5070e060c04d866b0b1a0e1c000888b0f0a078c0c9818f00de091c0df80111e9219347a64011870e000434881e9129a16446d9400f870e004c000800d89de174a003c00500060e1c000800b000e) (ReplayFast.packedGroup 2 0x140038387000a00040068013013a222c1ef800300162584004400d800a000400185670015001e000801c8007003400380030ae200141bb804500b900360028001070e001c006800f000a0214003400f870e00140008007000619a4335814b08e6091c1c380050002060c0048011056d00261c380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33927 : (runProg 6 (evenMask 217) (s33927,get4 s33927 0) p33927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h74 h77 h82 h85 h89 h104 h114 h119 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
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
  have good : Claims4 f s33927 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4944,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5592,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z2018,Z6432,Z2018,Z2018⟩,⟨(R u113 Z2936 113),(R Z7052 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5032,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R Z1407 u89 89),(R Z5759 u126 126),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2209,Z6632,Z2209,Z2209⟩,⟨Z3150,(R (R Z7240 u74 74) u89 89),Z3150,Z3150⟩⟩,⟨⟨Z567,(R Z5284 u127 127),Z567,Z567⟩,⟨(R u96 Z1601 96),(R (R Z5872 u126 126) u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),(R Z6777 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3533,Z7361,Z3533,Z3533⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5480 u127 127),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1834,(R Z6128 u89 89),Z1834,Z1834⟩,⟨Z2648,(R Z6901 u74 74),Z2648,Z2648⟩,⟨(R Z4720 u127 127),Z7742,(R Z4720 u127 127),(R Z4720 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4969,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1215 32),(R Z5662 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,(R Z6507 u89 89),Z2083,Z2083⟩,⟨(R Z2996 u114 114),(R Z7122 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z350,Z5061,Z350,Z350⟩,⟨(R u96 Z1444 96),(R Z5787 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2239,Z6712,Z2239,Z2239⟩,⟨(R u55 Z3222 55),(R Z7258 u74 74),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u77 Z650 77),Z5342,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1652 96),(R Z5980 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),(R (R Z6833 u68 68) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3660,Z7381,Z3660,Z3660⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5524,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6168,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2713 113),Z6925,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4841,Z7771,Z4841,Z4841⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4988,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z5697 u127 127),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2134,Z6543,Z2134,Z2134⟩,⟨(R Z3048 u127 127),Z7150,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),(R Z5163 u126 126),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨(R u77 Z1502 77),Z5824,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2275 112),(R Z6735 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3331,(R Z7280 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R u77 Z669 77),(R Z5381 u127 127),(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R Z1759 u114 114),(R Z6020 u68 68),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2461 48),(R Z6851 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3827,Z7610,Z3827,Z3827⟩⟩,⟨⟨Z999,Z5543,Z999,Z999⟩,⟨Z1930,(R Z6226 u74 74),Z1930,Z1930⟩,⟨(R (R Z2781 u114 114) u126 126),(R Z6987 u89 89),(R (R Z2781 u114 114) u126 126),(R (R Z2781 u114 114) u126 126)⟩,⟨(R (R Z4903 u126 126) u127 127),Z7820,(R (R Z4903 u126 126) u127 127),(R (R Z4903 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨Z283,(R Z5010 u126 126),Z283,Z283⟩,⟨Z1363,(R Z5731 u127 127),Z1363,Z1363⟩,⟨Z2176,Z6590,Z2176,Z2176⟩,⟨Z3081,(R Z7183 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z5227,(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨(R u96 Z1556 96),Z5853,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,(R (R Z6756 u68 68) u74 74),Z2327,Z2327⟩,⟨Z3451,Z7331,Z3451,Z3451⟩⟩,⟨⟨Z742,(R Z5416 u127 127),Z742,Z742⟩,⟨Z1800,Z6068,Z1800,Z1800⟩,⟨(R u113 Z2513 113),(R Z6873 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3879,(R Z7699 u89 89),Z3879,Z3879⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5567,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1970,Z6276,Z1970,Z1970⟩,⟨(R u55 Z2846 55),Z7013,(R u55 Z2846 55),(R u55 Z2846 55)⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4948,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u55 Z1168 55),(R Z5616 u127 127),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R (R Z2026 u104 104) u119 119),Z6448,(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨Z2959,Z7060,Z2959,Z2959⟩⟩,⟨⟨Z334,Z5036,Z334,Z334⟩,⟨Z1411,(R Z5767 u127 127),Z1411,Z1411⟩,⟨Z2226,Z6652,Z2226,Z2226⟩,⟨(R (R Z3154 u126 126) u127 127),(R (R Z7245 u74 74) u89 89),(R (R Z3154 u126 126) u127 127),(R (R Z3154 u126 126) u127 127)⟩⟩,⟨⟨Z588,Z5303,Z588,Z588⟩,⟨(R u32 Z1629 32),Z5934,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),(R Z6809 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3572,Z7365,Z3572,Z3572⟩⟩,⟨⟨(R u82 Z920 82),(R Z5493 u127 127),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1844,Z6136,Z1844,Z1844⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6908 u74 74),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4743,Z7747,Z4743,Z4743⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4973,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u32 Z1221 32),(R Z5671 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6516 u89 89),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3005,Z7128,Z3005,Z3005⟩⟩,⟨⟨Z354,Z5093,Z354,Z354⟩,⟨(R u96 Z1451 96),(R Z5800 u126 126),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),(R Z6718 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u55 Z3226 55),(R Z7264 u74 74),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R u77 Z654 77),(R Z5362 u127 127),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1656 96),(R Z5990 u68 68),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),(R (R Z6838 u68 68) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3708,(R Z7579 u89 89),Z3708,Z3708⟩⟩,⟨⟨Z970,Z5528,Z970,Z970⟩,⟨Z1900,(R (R Z6190 u74 74) u89 89),Z1900,Z1900⟩,⟨Z2748,Z6931,Z2748,Z2748⟩,⟨(R Z4858 u127 127),Z7784,(R Z4858 u127 127),(R Z4858 u127 127)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4994,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1310,(R Z5704 u127 127),Z1310,Z1310⟩,⟨Z2140,Z6552,Z2140,Z2140⟩,⟨Z3052,Z7156,Z3052,Z3052⟩⟩,⟨⟨Z471,(R Z5182 u127 127),Z471,Z471⟩,⟨(R u32 Z1520 32),(R Z5830 u126 126),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),(R Z6740 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3339,(R Z7285 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R Z692 u13 13),(R Z5402 u127 127),(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6029,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2472 112),(R Z6856 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3832,Z7618,Z3832,Z3832⟩⟩,⟨⟨(R Z1015 u18 18),(R Z5550 u127 127),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1943,Z6244,Z1943,Z1943⟩,⟨(R (R Z2786 u114 114) u126 126),Z6993,(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩,⟨Z4908,Z7832,Z4908,Z4908⟩⟩⟩,⟨⟨⟨Z293,Z5015,Z293,Z293⟩,⟨Z1373,Z5740,Z1373,Z1373⟩,⟨(R Z2185 u74 74),Z6598,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3099,(R (R Z7216 u74 74) u89 89),Z3099,Z3099⟩⟩,⟨⟨Z545,Z5247,Z545,Z545⟩,⟨(R u32 Z1573 32),(R Z5860 u126 126),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2333,(R (R Z6761 u68 68) u74 74),Z2333,Z2333⟩,⟨Z3456,(R Z7346 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z749,Z5427,Z749,Z749⟩,⟨Z1811,Z6084,Z1811,Z1811⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z6881 u68 68),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,⟨Z3883,(R Z7706 u89 89),Z3883,Z3883⟩⟩,⟨⟨(R u21 Z1105 21),(R Z5571 u127 127),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1976 u104 104),Z6292,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2866,Z7025,Z2866,Z2866⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4952,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z5642 u127 127),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2035 48),(R Z6496 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7067,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z341,(R Z5045 u126 126),Z341,Z341⟩,⟨(R u32 Z1419 32),(R Z5777 u126 126),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2230,Z6668,Z2230,Z2230⟩,⟨Z3163,(R Z7249 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),(R (R Z5312 u126 126) u127 127),(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1644 96),(R Z5956 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),(R Z6813 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3615,Z7370,Z3615,Z3615⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5503,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1865 u104 104),Z6144,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2673,(R Z6912 u74 74),Z2673,Z2673⟩,⟨(R Z4798 u127 127),Z7754,(R Z4798 u127 127),(R Z4798 u127 127)⟩⟩⟩,⟨⟨⟨(R u2 Z155 2),(R Z4978 u127 127),(R u2 Z155 2),(R u2 Z155 2)⟩,⟨(R u96 Z1236 96),Z5681,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2113,(R Z6528 u89 89),Z2113,Z2113⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7132,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z374,Z5120,Z374,Z374⟩,⟨(R u96 Z1458 96),Z5807,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),(R Z6723 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3264,(R Z7269 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u77 Z659 77),(R Z5372 u127 127),(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5996 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2428 112),(R Z6842 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3739,Z7588,Z3739,Z3739⟩⟩,⟨⟨Z980,Z5533,Z980,Z980⟩,⟨Z1911,(R Z6198 u74 74),Z1911,Z1911⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6964,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z4877,Z7790,Z4877,Z4877⟩⟩⟩,⟨⟨⟨Z261,Z4998,Z261,Z261⟩,⟨(R Z1329 u18 18),Z5712,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2145,Z6570,Z2145,Z2145⟩,⟨Z3060,Z7165,Z3060,Z3060⟩⟩,⟨⟨Z478,(R Z5188 u126 126),Z478,Z478⟩,⟨(R u32 Z1531 32),(R Z5834 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2300,(R Z6745 u68 68),Z2300,Z2300⟩,⟨Z3395,(R Z7321 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z697,Z5408,Z697,Z697⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z6036 u74 74),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2477 112),(R Z6861 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3861,(R Z7689 u89 89),Z3861,Z3861⟩⟩,⟨⟨Z1024,(R Z5558 u127 127),Z1024,Z1024⟩,⟨Z1956,Z6258,Z1956,Z1956⟩,⟨(R u55 Z2807 55),Z6999,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z4913⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z5019 u126 126),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1379,(R Z5746 u127 127),Z1379,Z1379⟩,⟨Z2192,Z6606,Z2192,Z2192⟩,⟨Z3105,(R Z7220 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z556,(R Z5256 u126 126),Z556,Z556⟩,⟨(R u32 Z1577 32),(R Z5864 u126 126),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u77 Z2337 77),(R (R Z6768 u68 68) u89 89),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3509,(R Z7352 u89 89),Z3509,Z3509⟩⟩,⟨⟨(R u77 Z765 77),(R Z5453 u127 127),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1815,Z6100,Z1815,Z1815⟩,⟨(R u113 Z2615 113),Z6888,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z4068,(R Z7721 u89 89),Z4068,Z4068⟩⟩,⟨⟨(R u82 Z1138 82),(R Z5579 u126 126),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u55 Z1989 55),Z6412,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R (R Z2890 u104 104) u119 119),(R Z7043 u74 74),(R (R Z2890 u104 104) u119 119),(R (R Z2890 u104 104) u119 119)⟩,(R Z4935 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R Z4965 u127 127),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z5651 u127 127),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2045 48),(R Z6502 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2982,Z7104,Z2982,Z2982⟩⟩,⟨⟨Z346,(R Z5053 u127 127),Z346,Z346⟩,⟨(R u32 Z1430 32),(R Z5782 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2235,Z6688,Z2235,Z2235⟩,⟨Z3167,(R Z7254 u74 74),Z3167,Z3167⟩⟩,⟨⟨(R u77 Z645 77),Z5334,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u96 Z1648 96),(R (R Z5964 u68 68) u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2385 112),(R (R Z6829 u68 68) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3619,Z7375,Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),(R (R Z5508 u126 126) u127 127),(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R (R Z1870 u68 68) u104 104),Z6152,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R Z2677 u114 114),Z6919,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z4818,Z7761,Z4818,Z4818⟩⟩⟩,⟨⟨⟨Z159,Z4983,Z159,Z159⟩,⟨(R u96 Z1244 96),Z5689,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2125,Z6535,Z2125,Z2125⟩,⟨Z3035,Z7140,Z3035,Z3035⟩⟩,⟨⟨Z382,(R Z5146 u126 126),Z382,Z382⟩,⟨Z1479,(R Z5813 u127 127),Z1479,Z1479⟩,⟨(R u48 Z2261 48),(R Z6729 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7273 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u77 Z665 77),Z5376,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨Z1723,(R Z6006 u68 68),Z1723,Z1723⟩,⟨(R u112 Z2434 112),(R Z6847 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3761,Z7598,Z3761,Z3761⟩⟩,⟨⟨(R Z985 u81 81),Z5538,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1922,(R Z6208 u74 74),Z1922,Z1922⟩,⟨Z2763,(R Z6982 u89 89),Z2763,Z2763⟩,⟨Z4898,Z7801,Z4898,Z4898⟩⟩⟩,⟨⟨⟨Z276,Z5002,Z276,Z276⟩,⟨(R u82 Z1351 82),(R Z5724 u127 127),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2162,Z6578,Z2162,Z2162⟩,⟨Z3075,(R Z7178 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z519,Z5197,Z519,Z519⟩,⟨(R u32 Z1535 32),(R Z5849 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2312,(R (R Z6751 u68 68) u74 74),Z2312,Z2312⟩,⟨Z3433,Z7325,Z3433,Z3433⟩⟩,⟨⟨Z717,Z5412,Z717,Z717⟩,⟨Z1796,(R Z6060 u89 89),Z1796,Z1796⟩,⟨(R u112 Z2483 112),(R Z6867 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3874,(R Z7694 u89 89),Z3874,Z3874⟩⟩,⟨⟨(R u21 Z1044 21),Z5562,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1960,Z6265,Z1960,Z1960⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z7004,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩,Z4922⟩⟩,⟨⟨⟨Z309,(R Z5028 u127 127),Z309,Z309⟩,⟨Z1395,(R Z5750 u126 126),Z1395,Z1395⟩,⟨Z2203,Z6620,Z2203,Z2203⟩,⟨Z3121,(R Z7225 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z560,Z5269,Z560,Z560⟩,⟨(R u32 Z1581 32),(R (R Z5868 u126 126) u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u77 Z2341 77),(R Z6772 u68 68),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3527,Z7356,Z3527,Z3527⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5472 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,Z6108,Z1822,Z1822⟩,⟨Z2628,Z6893,Z2628,Z2628⟩,⟨Z4560,Z7736,Z4560,Z4560⟩⟩,⟨⟨Z1148,(R Z5583 u127 127),Z1148,Z1148⟩,⟨(R u55 Z1994 55),Z6418,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u113 Z2924 113),(R Z7047 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4945,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u55 (R u21 Z1163 21) 55),(R Z5597 u127 127),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z2021,Z6437,Z2021,Z2021⟩,⟨(R Z2942 u89 89),(R Z7057 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z331,Z5033,Z331,Z331⟩,⟨(R Z1408 u89 89),(R Z5760 u127 127),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2217,Z6636,Z2217,Z2217⟩,⟨Z3151,(R (R Z7241 u74 74) u89 89),Z3151,Z3151⟩⟩,⟨⟨Z568,Z5286,Z568,Z568⟩,⟨(R u96 Z1603 96),Z5914,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),(R Z6778 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3563,Z7362,Z3563,Z3563⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5482,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1837,Z6130,Z1837,Z1837⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6904 u74 74),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨(R Z4724 u126 126),Z7743,(R Z4724 u126 126),(R Z4724 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4970,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1216 32),Z5666,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2084,(R Z6508 u89 89),Z2084,Z2084⟩,⟨(R (R Z2997 u114 114) u126 126),(R Z7123 u89 89),(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩⟩,⟨⟨Z351,Z5067,Z351,Z351⟩,⟨(R u96 Z1445 96),(R (R Z5788 u126 126) u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2240,(R Z6713 u68 68),Z2240,Z2240⟩,⟨Z3223,(R Z7259 u74 74),Z3223,Z3223⟩⟩,⟨⟨(R u77 Z651 77),Z5353,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1653 96),(R (R Z5986 u68 68) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R (R Z6834 u68 68) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3672,Z7382,Z3672,Z3672⟩⟩,⟨⟨Z967,Z5525,Z967,Z967⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6172 u74 74),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2724 113),Z6926,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z4843,Z7773,Z4843,Z4843⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4991,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5698,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2135,Z6544,Z2135,Z2135⟩,⟨Z3049,Z7151,Z3049,Z3049⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),(R Z5164 u127 127),(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u77 Z1508 77),Z5825,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2279 112),(R (R Z6737 u68 68) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3333,(R Z7281 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R u77 Z670 77),(R Z5389 u127 127),(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R Z1760 u66 66),(R Z6022 u68 68),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2462 48),(R Z6853 u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3828,Z7612,Z3828,Z3828⟩⟩,⟨⟨Z1009,Z5544,Z1009,Z1009⟩,⟨Z1931,(R Z6228 u74 74),Z1931,Z1931⟩,⟨(R (R Z2782 u114 114) u126 126),(R Z6989 u89 89),(R (R Z2782 u114 114) u126 126),(R (R Z2782 u114 114) u126 126)⟩,⟨Z4904,Z7821,Z4904,Z4904⟩⟩⟩,⟨⟨⟨Z287,(R Z5011 u127 127),Z287,Z287⟩,⟨Z1370,Z5734,Z1370,Z1370⟩,⟨Z2179,Z6592,Z2179,Z2179⟩,⟨Z3082,(R Z7185 u74 74),Z3082,Z3082⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5231,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1557 96),Z5857,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2328 77),(R (R Z6757 u68 68) u74 74),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3452,(R Z7343 u89 89),Z3452,Z3452⟩⟩,⟨⟨(R Z746 u13 13),(R (R Z5417 u126 126) u127 127),(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1801,Z6072,Z1801,Z1801⟩,⟨(R u113 Z2515 113),(R Z6875 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3880,(R Z7700 u89 89),Z3880,Z3880⟩⟩,⟨⟨Z1095,Z5568,Z1095,Z1095⟩,⟨(R Z1971 u104 104),Z6284,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u55 Z2847 55),Z7014,(R u55 Z2847 55),(R u55 Z2847 55)⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4949,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1180,(R Z5624 u127 127),Z1180,Z1180⟩,⟨(R (R Z2027 u104 104) u119 119),(R Z6493 u89 89),(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨Z2962,Z7061,Z2962,Z2962⟩⟩,⟨⟨Z335,(R Z5041 u127 127),Z335,Z335⟩,⟨(R Z1412 u89 89),Z5774,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2227,Z6656,Z2227,Z2227⟩,⟨(R (R Z3155 u126 126) u127 127),(R (R Z7246 u74 74) u89 89),(R (R Z3155 u126 126) u127 127),(R (R Z3155 u126 126) u127 127)⟩⟩,⟨⟨Z590,Z5307,Z590,Z590⟩,⟨(R u32 Z1633 32),Z5946,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2361 48),(R Z6810 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3578,Z7367,Z3578,Z3578⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R Z5498 u127 127),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1846,Z6138,Z1846,Z1846⟩,⟨Z2660,(R Z6909 u74 74),Z2660,Z2660⟩,⟨(R Z4750 u127 127),Z7748,(R Z4750 u127 127),(R Z4750 u127 127)⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4974,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u96 Z1229 96),Z5676,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6522 u89 89),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3006,Z7129,Z3006,Z3006⟩⟩,⟨⟨Z359,(R Z5101 u127 127),Z359,Z359⟩,⟨(R u96 Z1452 96),(R Z5801 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),(R (R Z6720 u68 68) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u55 Z3228 55),(R Z7265 u74 74),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u77 Z656 77),Z5367,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1657 96),(R Z5991 u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2409 48),(R Z6839 u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3710,(R Z7580 u89 89),Z3710,Z3710⟩⟩,⟨⟨Z971,Z5529,Z971,Z971⟩,⟨Z1901,(R (R Z6192 u74 74) u89 89),Z1901,Z1901⟩,⟨Z2749,(R Z6960 u89 89),Z2749,Z2749⟩,⟨Z4860,Z7785,Z4860,Z4860⟩⟩⟩,⟨⟨⟨Z247,Z4995,Z247,Z247⟩,⟨Z1313,(R Z5705 u126 126),Z1313,Z1313⟩,⟨Z2141,Z6560,Z2141,Z2141⟩,⟨Z3054,Z7157,Z3054,Z3054⟩⟩,⟨⟨Z472,Z5183,Z472,Z472⟩,⟨(R u32 Z1521 32),(R Z5831 u127 127),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),(R Z6741 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3341,(R Z7286 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R Z693 u13 13),Z5404,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨Z1765,Z6032,Z1765,Z1765⟩,⟨(R u112 Z2473 112),(R Z6857 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3858,Z7620,Z3858,Z3858⟩⟩,⟨⟨(R u82 Z1016 82),Z5553,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1946,(R Z6250 u89 89),Z1946,Z1946⟩,⟨(R u55 Z2795 55),Z6994,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z4909⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5016,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1374,(R Z5741 u126 126),Z1374,Z1374⟩,⟨(R Z2188 u74 74),Z6600,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3101,(R Z7217 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z550,Z5250,Z550,Z550⟩,⟨(R u32 Z1574 32),(R Z5861 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u77 Z2334 77),(R (R Z6762 u68 68) u74 74),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3460,(R Z7347 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R u77 Z761 77),(R Z5429 u126 126),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1812,Z6092,Z1812,Z1812⟩,⟨(R u113 Z2603 113),(R Z6882 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3885,(R Z7709 u89 89),Z3885,Z3885⟩⟩,⟨⟨(R Z1121 u18 18),Z5573,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1977,(R Z6408 u89 89),Z1977,Z1977⟩,⟨Z2879,(R Z7037 u74 74),Z2879,Z2879⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4956,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5643,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u48 Z2039 48),(R Z6497 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7097,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z343,(R Z5046 u127 127),Z343,Z343⟩,⟨(R u32 Z1420 32),(R Z5778 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2231,Z6672,Z2231,Z2231⟩,⟨Z3164,(R Z7250 u74 74),Z3164,Z3164⟩⟩,⟨⟨(R Z614 u74 74),Z5329,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1645 96),(R Z5958 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),(R Z6815 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3616,Z7371,Z3616,Z3616⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R Z5505 u127 127),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6146,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2674,(R Z6914 u74 74),Z2674,Z2674⟩,⟨Z4804,Z7756,Z4804,Z4804⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z4979,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u96 Z1238 96),Z5683,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2115,(R Z6532 u89 89),Z2115,Z2115⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7135,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z377,(R Z5125 u126 126),Z377,Z377⟩,⟨Z1466,(R Z5810 u127 127),Z1466,Z1466⟩,⟨(R u48 Z2255 48),(R Z6724 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7270 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u77 Z660 77),Z5373,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5998 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2429 112),(R Z6843 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3758,Z7590,Z3758,Z3758⟩⟩,⟨⟨Z981,Z5534,Z981,Z981⟩,⟨Z1918,(R Z6200 u74 74),Z1918,Z1918⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6965,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z4880,Z7795,Z4880,Z4880⟩⟩⟩,⟨⟨⟨Z262,Z4999,Z262,Z262⟩,⟨(R Z1332 u18 18),(R Z5716 u127 127),(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨Z2146,Z6572,Z2146,Z2146⟩,⟨Z3061,Z7172,Z3061,Z3061⟩⟩,⟨⟨(R u2 Z479 2),(R Z5189 u127 127),(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1532 32),(R Z5836 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2303,(R Z6746 u68 68),Z2303,Z2303⟩,⟨Z3397,Z7322,Z3397,Z3397⟩⟩,⟨⟨(R u77 Z705 77),Z5409,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6040,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2479 112),(R Z6863 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3862,(R Z7690 u89 89),Z3862,Z3862⟩⟩,⟨⟨(R u82 Z1028 82),Z5559,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1957,Z6260,Z1957,Z1957⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),Z7000,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩,Z4915⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z5020 u127 127),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1380,Z5747,Z1380,Z1380⟩,⟨Z2193,Z6608,Z2193,Z2193⟩,⟨Z3108,(R Z7221 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z557,(R Z5257 u127 127),Z557,Z557⟩,⟨(R u32 Z1578 32),(R Z5865 u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2338,(R Z6769 u68 68),Z2338,Z2338⟩,⟨Z3510,Z7353,Z3510,Z3510⟩⟩,⟨⟨(R u77 Z766 77),Z5459,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1817,(R Z6102 u74 74),Z1817,Z1817⟩,⟨(R u113 Z2616 113),(R Z6890 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z4084,Z7733,Z4084,Z4084⟩⟩,⟨⟨(R u82 Z1139 82),(R Z5580 u127 127),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1990,Z6413,Z1990,Z1990⟩,⟨(R (R Z2891 u104 104) u119 119),(R Z7044 u74 74),(R (R Z2891 u104 104) u119 119),(R (R Z2891 u104 104) u119 119)⟩,(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u18 18),Z4966,(R (R u2 Z61 2) u18 18),(R (R u2 Z61 2) u18 18)⟩,⟨(R u32 Z1203 32),(R (R Z5652 u126 126) u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2047 48),(R Z6504 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2988,(R Z7118 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z347,(R Z5054 u126 126),Z347,Z347⟩,⟨(R u32 Z1431 32),(R Z5784 u126 126),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2236,Z6704,Z2236,Z2236⟩,⟨Z3181,(R Z7255 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R u77 Z646 77),Z5336,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u96 Z1649 96),(R Z5966 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),(R (R Z6830 u68 68) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3620,Z7376,Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5517,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1871,Z6160,Z1871,Z1871⟩,⟨(R Z2678 u114 114),(R Z6921 u89 89),(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z4819,Z7762,Z4819,Z4819⟩⟩⟩,⟨⟨⟨Z160,Z4984,Z160,Z160⟩,⟨(R u96 Z1245 96),(R Z5692 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2130,Z6536,Z2130,Z2130⟩,⟨Z3041,Z7144,Z3041,Z3041⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5147 u127 127),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u21 Z1481 21),(R Z5814 u126 126),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2269 112),(R Z6730 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7275 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u77 Z666 77),Z5377,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u2 Z1727 2),(R Z6008 u68 68),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2436 112),(R Z6848 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3762,Z7599,Z3762,Z3762⟩⟩,⟨⟨(R Z986 u81 81),Z5539,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1923,(R Z6212 u74 74),Z1923,Z1923⟩,⟨Z2764,(R Z6983 u89 89),Z2764,Z2764⟩,⟨(R Z4900 u127 127),Z7806,(R Z4900 u127 127),(R Z4900 u127 127)⟩⟩⟩,⟨⟨⟨Z277,Z5004,Z277,Z277⟩,⟨(R (R Z1356 u74 74) u89 89),Z5727,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2164,Z6580,Z2164,Z2164⟩,⟨Z3077,(R Z7179 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z522,Z5198,Z522,Z522⟩,⟨(R u96 Z1546 96),(R Z5850 u126 126),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2318 u13 13),(R (R (R Z6753 u68 68) u74 74) u89 89),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3434,Z7326,Z3434,Z3434⟩⟩,⟨⟨(R Z723 u74 74),(R Z5413 u126 126),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1797,Z6062,Z1797,Z1797⟩,⟨(R u112 (R Z2487 u104 104) 112),(R Z6868 u68 68),(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,⟨Z3875,(R Z7695 u89 89),Z3875,Z3875⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5563,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1967,Z6268,Z1967,Z1967⟩,⟨(R u55 Z2841 55),Z7007,(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z4923⟩⟩,⟨⟨⟨Z310,Z5029,Z310,Z310⟩,⟨Z1403,(R Z5751 u127 127),Z1403,Z1403⟩,⟨Z2204,Z6622,Z2204,Z2204⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7226 u74 74),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z562,Z5273,Z562,Z562⟩,⟨(R u32 Z1582 32),(R Z5869 u126 126),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2342,(R Z6773 u68 68),Z2342,Z2342⟩,⟨Z3528,Z7357,Z3528,Z3528⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5473,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1824,Z6118,Z1824,Z1824⟩,⟨Z2645,Z6894,Z2645,Z2645⟩,⟨Z4576,Z7739,Z4576,Z4576⟩⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),(R Z5584 u126 126),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u55 Z1996 55),Z6420,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u113 Z2927 113),(R Z7048 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4946,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5605,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R (R Z2024 u104 104) u119 119),Z6440,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨Z2946,Z7058,Z2946,Z2946⟩⟩,⟨⟨Z332,(R Z5034 u126 126),Z332,Z332⟩,⟨(R Z1409 u89 89),Z5764,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2219,Z6644,Z2219,Z2219⟩,⟨(R (R Z3152 u126 126) u127 127),(R (R Z7242 u74 74) u89 89),(R (R Z3152 u126 126) u127 127),(R (R Z3152 u126 126) u127 127)⟩⟩,⟨⟨Z569,Z5299,Z569,Z569⟩,⟨(R u96 Z1604 96),Z5922,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),(R (R Z6807 u68 68) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3564,Z7363,Z3564,Z3564⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5484,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1838,Z6132,Z1838,Z1838⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z6906 u74 74) u89 89),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨(R (R Z4732 u126 126) u127 127),Z7745,(R (R Z4732 u126 126) u127 127),(R (R Z4732 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4971,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1218 32),Z5668,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6510 u89 89),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R Z2998 u114 114) u126 126),(R Z7126 u89 89),(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩⟩,⟨⟨Z352,Z5078,Z352,Z352⟩,⟨(R u96 Z1446 96),Z5792,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2241,(R (R Z6714 u68 68) u74 74),Z2241,Z2241⟩,⟨Z3224,(R Z7260 u74 74),Z3224,Z3224⟩⟩,⟨⟨(R u77 Z652 77),Z5359,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1654 96),(R (R Z5988 u68 68) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R (R Z6836 u68 68) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3675,Z7386,Z3675,Z3675⟩⟩,⟨⟨Z968,Z5526,Z968,Z968⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6182 u74 74),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2731 u85 85) u119 119),Z6927,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨(R Z4848 u127 127),Z7774,(R Z4848 u127 127),(R Z4848 u127 127)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4992,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z5700 u126 126),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2136,Z6546,Z2136,Z2136⟩,⟨(R Z3050 u127 127),Z7152,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5171 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5826 u126 126),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R Z6738 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3335,(R Z7282 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z671,Z5393,Z671,Z671⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6024 u68 68),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2463 48),(R Z6854 u68 68),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3830,Z7616,Z3830,Z3830⟩⟩,⟨⟨(R Z1010 u18 18),Z5547,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1932,(R Z6232 u74 74),Z1932,Z1932⟩,⟨(R Z2783 u114 114),(R Z6990 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z4905,Z7822,Z4905,Z4905⟩⟩⟩,⟨⟨⟨Z288,Z5013,Z288,Z288⟩,⟨Z1371,(R Z5737 u127 127),Z1371,Z1371⟩,⟨Z2183,Z6594,Z2183,Z2183⟩,⟨Z3086,(R Z7186 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5235,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1559 96),(R Z5858 u126 126),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u77 Z2330 77),(R (R Z6758 u68 68) u74 74),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3454,(R Z7344 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R Z747 u13 13),Z5422,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1808,Z6076,Z1808,Z1808⟩,⟨(R u113 Z2516 113),(R Z6876 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3881,(R Z7702 u89 89),Z3881,Z3881⟩⟩,⟨⟨(R u21 Z1099 21),Z5569,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1972 u104 104),Z6286,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2852,Z7019,Z2852,Z2852⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4950 u126 126),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1191,Z5628,Z1191,Z1191⟩,⟨(R (R Z2028 u104 104) u119 119),(R Z6494 u89 89),(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨Z2965,Z7063,Z2965,Z2965⟩⟩,⟨⟨Z336,Z5042,Z336,Z336⟩,⟨Z1413,Z5775,Z1413,Z1413⟩,⟨Z2228,Z6664,Z2228,Z2228⟩,⟨(R Z3156 u126 126),(R (R Z7247 u74 74) u89 89),(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨Z591,(R Z5309 u127 127),Z591,Z591⟩,⟨(R u32 Z1642 32),Z5950,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),(R Z6811 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3589,Z7368,Z3589,Z3589⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5499,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1847,Z6140,Z1847,Z1847⟩,⟨Z2664,(R Z6910 u74 74),Z2664,Z2664⟩,⟨(R Z4767 u127 127),Z7751,(R Z4767 u127 127),(R Z4767 u127 127)⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4976,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u96 Z1232 96),(R Z5678 u126 126),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,(R Z6524 u89 89),Z2110,Z2110⟩,⟨Z3009,Z7130,Z3009,Z3009⟩⟩,⟨⟨Z360,Z5108,Z360,Z360⟩,⟨(R u96 Z1456 96),Z5803,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),(R Z6721 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u55 Z3229 55),(R Z7266 u74 74),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R u77 Z657 77),Z5368,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1658 96),(R Z5992 u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),(R Z6840 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3733,(R Z7583 u89 89),Z3733,Z3733⟩⟩,⟨⟨Z972,(R Z5530 u126 126),Z972,Z972⟩,⟨Z1905,(R Z6194 u74 74),Z1905,Z1905⟩,⟨Z2750,Z6961,Z2750,Z2750⟩,⟨(R Z4867 u127 127),Z7786,(R Z4867 u127 127),(R Z4867 u127 127)⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4996,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1317,(R Z5706 u127 127),Z1317,Z1317⟩,⟨Z2143,Z6564,Z2143,Z2143⟩,⟨Z3055,Z7161,Z3055,Z3055⟩⟩,⟨⟨(R u2 Z473 2),(R Z5185 u126 126),(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 Z1522 32),Z5832,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R Z6742 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3393,(R Z7291 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R Z694 u13 13),Z5405,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1770,(R Z6034 u74 74),Z1770,Z1770⟩,⟨(R u112 Z2475 112),(R Z6858 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3859,Z7625,Z3859,Z3859⟩⟩,⟨⟨(R u82 Z1017 82),Z5554,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1950,(R Z6252 u89 89),Z1950,Z1950⟩,⟨(R u55 Z2796 55),Z6995,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z4910⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5017,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1375,Z5743,Z1375,Z1375⟩,⟨Z2189,Z6602,Z2189,Z2189⟩,⟨Z3103,(R Z7218 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z551,Z5252,Z551,Z551⟩,⟨(R u32 Z1575 32),(R (R Z5862 u126 126) u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2335,(R (R Z6763 u68 68) u74 74),Z2335,Z2335⟩,⟨Z3465,(R Z7348 u89 89),Z3465,Z3465⟩⟩,⟨⟨(R u77 Z762 77),(R Z5430 u127 127),(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1813,Z6094,Z1813,Z1813⟩,⟨(R u113 Z2604 113),(R Z6883 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z4056,(R Z7710 u89 89),Z4056,Z4056⟩⟩,⟨⟨(R u82 Z1133 82),Z5574,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u55 Z1980 55),Z6409,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R (R Z2887 u104 104) u119 119),(R Z7040 u74 74),(R (R Z2887 u104 104) u119 119),(R (R Z2887 u104 104) u119 119)⟩,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4957,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z5645 u126 126),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2041 48),(R Z6498 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7098,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z344,Z5051,Z344,Z344⟩,⟨(R u32 Z1425 32),Z5779,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2232,Z6680,Z2232,Z2232⟩,⟨Z3165,(R Z7251 u74 74),Z3165,Z3165⟩⟩,⟨⟨(R Z616 u68 68),Z5330,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1646 96),(R Z5960 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),(R Z6816 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3617,Z7372,Z3617,Z3617⟩⟩,⟨⟨Z936,(R Z5506 u126 126),Z936,Z936⟩,⟨(R (R Z1867 u68 68) u104 104),Z6148,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z2675 u114 114),(R Z6915 u74 74),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨(R Z4812 u127 127),Z7757,(R Z4812 u127 127),(R Z4812 u127 127)⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z4981,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R u96 Z1241 96),Z5684,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2119,Z6533,Z2119,Z2119⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7136,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z378,Z5132,Z378,Z378⟩,⟨(R u21 Z1471 21),Z5811,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2259 48),(R Z6725 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7271 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u77 Z663 77),Z5374,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6000 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2431 112),(R Z6845 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3759,Z7591,Z3759,Z3759⟩⟩,⟨⟨(R Z983 u81 81),Z5536,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1919,(R Z6202 u74 74),Z1919,Z1919⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z6969,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z4886,Z7796,Z4886,Z4886⟩⟩⟩,⟨⟨⟨Z263,(R Z5000 u126 126),Z263,Z263⟩,⟨(R Z1333 u18 18),Z5720,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2156,Z6574,Z2156,Z2156⟩,⟨Z3066,(R Z7175 u74 74),Z3066,Z3066⟩⟩,⟨⟨Z512,(R Z5191 u127 127),Z512,Z512⟩,⟨(R u32 Z1533 32),(R (R Z5837 u126 126) u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2306,(R Z6747 u68 68),Z2306,Z2306⟩,⟨Z3399,Z7323,Z3399,Z3399⟩⟩,⟨⟨(R u77 Z706 77),(R Z5410 u126 126),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6052,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2480 112),(R Z6864 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3863,(R Z7691 u89 89),Z3863,Z3863⟩⟩,⟨⟨(R u82 Z1030 82),Z5560,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1958,Z6262,Z1958,Z1958⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z7001,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩,(R Z4920 u127 127)⟩⟩,⟨⟨⟨Z300,Z5025,Z300,Z300⟩,⟨Z1385,(R Z5748 u126 126),Z1385,Z1385⟩,⟨Z2200,Z6612,Z2200,Z2200⟩,⟨Z3109,(R Z7222 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z558,Z5262,Z558,Z558⟩,⟨(R u32 Z1579 32),(R Z5866 u126 126),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u77 Z2339 77),(R Z6770 u68 68),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3512,Z7354,Z3512,Z3512⟩⟩,⟨⟨Z769,(R Z5463 u127 127),Z769,Z769⟩,⟨Z1818,(R Z6104 u74 74),Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6891,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z4384,Z7734,Z4384,Z4384⟩⟩,⟨⟨(R u82 Z1140 82),Z5581,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u55 Z1991 55),Z6415,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R Z2892 u104 104),(R Z7045 u74 74),(R Z2892 u104 104),(R Z2892 u104 104)⟩,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4967,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1209 32),Z5658,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),(R Z6505 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2993 u114 114) u126 126),(R Z7120 u89 89),(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩⟩,⟨⟨Z348,(R Z5055 u127 127),Z348,Z348⟩,⟨(R u32 Z1432 32),(R Z5785 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2237,Z6708,Z2237,Z2237⟩,⟨Z3182,(R Z7256 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u77 Z647 77),Z5337,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1650 96),(R Z5968 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),(R (R Z6831 u68 68) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3654,Z7377,Z3654,Z3654⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z5520 u127 127),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1873,Z6162,Z1873,Z1873⟩,⟨(R Z2680 u114 114),Z6923,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z4822,Z7768,Z4822,Z4822⟩⟩⟩,⟨⟨⟨Z161,Z4985,Z161,Z161⟩,⟨Z1255,Z5694,Z1255,Z1255⟩,⟨Z2131,Z6540,Z2131,Z2131⟩,⟨(R Z3046 u127 127),Z7145,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R Z403 u104 104),Z5153,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u21 Z1484 21),(R Z5815 u127 127),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2273 112),(R (R Z6731 u68 68) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7276 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u77 Z667 77),Z5379,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6010 u68 68),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2456 48),(R Z6849 u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3763,Z7600,Z3763,Z3763⟩⟩,⟨⟨(R Z988 u81 81),(R Z5540 u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1924,(R Z6216 u74 74),Z1924,Z1924⟩,⟨Z2770,(R Z6984 u89 89),Z2770,Z2770⟩,⟨(R Z4901 u126 126),Z7810,(R Z4901 u126 126),(R Z4901 u126 126)⟩⟩⟩,⟨⟨⟨Z281,Z5006,Z281,Z281⟩,⟨Z1360,Z5728,Z1360,Z1360⟩,⟨Z2167,Z6582,Z2167,Z2167⟩,⟨Z3078,(R Z7180 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z531,Z5213,Z531,Z531⟩,⟨(R u96 Z1547 96),(R Z5851 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2319 u13 13),(R (R Z6754 u68 68) u74 74),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3436,Z7327,Z3436,Z3436⟩⟩,⟨⟨Z724,(R Z5414 u127 127),Z724,Z724⟩,⟨Z1798,Z6064,Z1798,Z1798⟩,⟨(R u113 Z2511 113),(R Z6869 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3877,(R Z7696 u89 89),Z3877,Z3877⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z5564 u126 126),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1968,Z6270,Z1968,Z1968⟩,⟨(R u55 Z2843 55),Z7009,(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z4924⟩⟩,⟨⟨⟨Z320,Z5030,Z320,Z320⟩,⟨Z1404,Z5757,Z1404,Z1404⟩,⟨Z2205,Z6624,Z2205,Z2205⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R Z7238 u74 74) u89 89),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z563,Z5281,Z563,Z563⟩,⟨(R u96 Z1599 96),(R Z5870 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2348,(R Z6774 u68 68),Z2348,Z2348⟩,⟨Z3530,Z7359,Z3530,Z3530⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5475,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1828,Z6120,Z1828,Z1828⟩,⟨Z2646,Z6895,Z2646,Z2646⟩,⟨(R Z4620 u127 127),Z7740,(R Z4620 u127 127),(R Z4620 u127 127)⟩⟩,⟨⟨(R u55 Z1155 55),(R Z5585 u127 127),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2014,Z6424,Z2014,Z2014⟩,⟨(R u113 Z2930 113),(R Z7050 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4947,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u55 Z1167 55),Z5608,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2025 u104 104),Z6444,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2958,Z7059,Z2958,Z2958⟩⟩,⟨⟨Z333,(R Z5035 u127 127),Z333,Z333⟩,⟨(R Z1410 u89 89),Z5765,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2223,Z6648,Z2223,Z2223⟩,⟨(R (R Z3153 u126 126) u127 127),(R (R Z7243 u74 74) u89 89),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z574,(R Z5301 u126 126),Z574,Z574⟩,⟨(R u96 Z1606 96),Z5930,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),(R Z6808 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3566,Z7364,Z3566,Z3566⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5487 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1840,Z6134,Z1840,Z1840⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6907 u74 74),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4735,Z7746,Z4735,Z4735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4972,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1219 32),Z5669,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6512 u89 89),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2999,(R Z7127 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z353,(R Z5087 u127 127),Z353,Z353⟩,⟨(R u96 Z1450 96),(R Z5794 u126 126),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2242,(R Z6715 u68 68),Z2242,Z2242⟩,⟨(R u55 Z3225 55),(R Z7263 u74 74),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u77 Z653 77),Z5360,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1655 96),(R Z5989 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R (R Z6837 u68 68) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3677,(R Z7578 u89 89),Z3677,Z3677⟩⟩,⟨⟨Z969,Z5527,Z969,Z969⟩,⟨Z1899,(R Z6184 u74 74),Z1899,Z1899⟩,⟨Z2734,Z6930,Z2734,Z2734⟩,⟨(R Z4857 u126 126),Z7776,(R Z4857 u126 126),(R Z4857 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4993,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z5702,Z1307,Z1307⟩,⟨Z2138,Z6548,Z2138,Z2138⟩,⟨(R Z3051 u127 127),Z7153,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5179,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1519,(R Z5827 u127 127),Z1519,Z1519⟩,⟨(R u112 Z2281 112),(R Z6739 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3337,(R Z7284 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z689,Z5394,Z689,Z689⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6028 u68 68),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2471 48),(R Z6855 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3831,Z7617,Z3831,Z3831⟩⟩,⟨⟨Z1014,Z5548,Z1014,Z1014⟩,⟨Z1934,Z6242,Z1934,Z1934⟩,⟨(R (R Z2785 u114 114) u126 126),Z6992,(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩,⟨Z4907,Z7825,Z4907,Z4907⟩⟩⟩,⟨⟨⟨Z289,Z5014,Z289,Z289⟩,⟨Z1372,Z5739,Z1372,Z1372⟩,⟨(R Z2184 u74 74),Z6596,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3087,(R Z7187 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z543,Z5241,Z543,Z543⟩,⟨Z1572,(R Z5859 u127 127),Z1572,Z1572⟩,⟨Z2332,(R (R Z6759 u68 68) u74 74),Z2332,Z2332⟩,⟨Z3455,(R Z7345 u89 89),Z3455,Z3455⟩⟩,⟨⟨(R Z748 u13 13),Z5423,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1809,Z6080,Z1809,Z1809⟩,⟨(R u113 Z2518 113),(R Z6877 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3882,(R Z7704 u89 89),Z3882,Z3882⟩⟩,⟨⟨(R u21 Z1104 21),(R Z5570 u126 126),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1974 u104 104),Z6288,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2853,Z7020,Z2853,Z2853⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z4951 u127 127),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1195 u85 85),(R Z5631 u127 127),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2032 48),(R Z6495 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7066,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z340,Z5044,Z340,Z340⟩,⟨(R u32 Z1414 32),Z5776,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2229,Z6666,Z2229,Z2229⟩,⟨(R Z3157 u127 127),(R Z7248 u74 74),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R Z5310 u126 126),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1643 96),(R Z5954 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),(R Z6812 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3614,Z7369,Z3614,Z3614⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R Z5501 u126 126),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1858,Z6142,Z1858,Z1858⟩,⟨Z2671,(R Z6911 u74 74),Z2671,Z2671⟩,⟨Z4774,Z7752,Z4774,Z4774⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),(R Z4977 u126 126),(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u96 Z1235 96),(R Z5679 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2112,(R Z6526 u89 89),Z2112,Z2112⟩,⟨Z3018,Z7131,Z3018,Z3018⟩⟩,⟨⟨Z366,(R Z5114 u127 127),Z366,Z366⟩,⟨(R u96 Z1457 96),(R Z5805 u126 126),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),(R Z6722 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3234,(R Z7267 u74 74),Z3234,Z3234⟩⟩,⟨⟨(R u77 Z658 77),(R Z5371 u126 126),(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5994 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2411 48),(R Z6841 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3735,(R Z7586 u89 89),Z3735,Z3735⟩⟩,⟨⟨Z979,(R Z5531 u127 127),Z979,Z979⟩,⟨Z1906,(R Z6196 u74 74),Z1906,Z1906⟩,⟨Z2754,Z6962,Z2754,Z2754⟩,⟨(R Z4875 u127 127),Z7788,(R Z4875 u127 127),(R Z4875 u127 127)⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z4997,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R Z1328 u18 18),(R (R Z5707 u126 126) u127 127),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2144,Z6568,Z2144,Z2144⟩,⟨Z3056,Z7162,Z3056,Z3056⟩⟩,⟨⟨Z475,Z5187,Z475,Z475⟩,⟨(R u32 Z1523 32),(R Z5833 u126 126),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R Z6743 u68 68),Z2295,Z2295⟩,⟨Z3394,(R Z7292 u74 74),Z3394,Z3394⟩⟩,⟨⟨(R Z695 u13 13),(R Z5407 u127 127),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6035 u74 74),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2476 112),(R Z6860 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3860,(R Z7688 u89 89),Z3860,Z3860⟩⟩,⟨⟨(R u82 Z1019 82),(R Z5557 u126 126),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1955,Z6256,Z1955,Z1955⟩,⟨(R u55 Z2797 55),Z6996,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z4911⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5018,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1376,Z5744,Z1376,Z1376⟩,⟨Z2191,Z6604,Z2191,Z2191⟩,⟨Z3104,(R Z7219 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z554,Z5254,Z554,Z554⟩,⟨(R u32 Z1576 32),Z5863,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u77 Z2336 77),(R Z6766 u68 68),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3467,(R Z7351 u89 89),Z3467,Z3467⟩⟩,⟨⟨(R u77 Z764 77),Z5436,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1814,Z6096,Z1814,Z1814⟩,⟨(R u113 Z2605 113),(R Z6884 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z4060,(R Z7712 u89 89),Z4060,Z4060⟩⟩,⟨⟨(R u82 Z1134 82),(R Z5576 u127 127),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u55 Z1983 55),Z6411,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R Z2888 u119 119),(R (R Z7042 u74 74) u89 89),(R Z2888 u119 119),(R Z2888 u119 119)⟩,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4958,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1199 u119 119),(R Z5649 u127 127),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2044 48),(R Z6500 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2976,Z7101,Z2976,Z2976⟩⟩,⟨⟨Z345,(R Z5052 u126 126),Z345,Z345⟩,⟨(R u32 Z1426 32),(R Z5781 u126 126),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2233,Z6684,Z2233,Z2233⟩,⟨Z3166,(R Z7252 u74 74),Z3166,Z3166⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5332,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1647 96),(R (R Z5962 u68 68) u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2378 112),(R Z6817 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3618,Z7374,Z3618,Z3618⟩⟩,⟨⟨Z941,(R Z5507 u127 127),Z941,Z941⟩,⟨(R (R Z1869 u68 68) u104 104),Z6150,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R Z2676 u114 114),(R Z6916 u74 74),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z4816,Z7758,Z4816,Z4816⟩⟩⟩,⟨⟨⟨Z158,Z4982,Z158,Z158⟩,⟨(R u96 Z1242 96),(R Z5686 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2121,Z6534,Z2121,Z2121⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7138,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z379,(R Z5137 u127 127),Z379,Z379⟩,⟨(R u21 Z1477 21),(R Z5812 u126 126),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2260 48),(R Z6728 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7272 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u77 Z664 77),Z5375,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨Z1712,(R Z6004 u68 68),Z1712,Z1712⟩,⟨(R u112 Z2432 112),(R Z6846 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3760,Z7592,Z3760,Z3760⟩⟩,⟨⟨(R Z984 u81 81),Z5537,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1920,(R Z6204 u74 74),Z1920,Z1920⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z6970,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨(R Z4897 u127 127),Z7800,(R Z4897 u127 127),(R Z4897 u127 127)⟩⟩⟩,⟨⟨⟨Z267,(R Z5001 u127 127),Z267,Z267⟩,⟨(R u82 Z1348 82),(R Z5723 u126 126),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2158,Z6576,Z2158,Z2158⟩,⟨Z3067,(R (R Z7177 u74 74) u89 89),Z3067,Z3067⟩⟩,⟨⟨Z518,(R (R Z5192 u126 126) u127 127),Z518,Z518⟩,⟨(R u32 Z1534 32),(R Z5842 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2309,(R (R Z6748 u68 68) u74 74),Z2309,Z2309⟩,⟨Z3432,Z7324,Z3432,Z3432⟩⟩,⟨⟨(R u77 Z707 77),(R Z5411 u127 127),(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6058 u89 89),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2482 112),(R Z6866 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3873,(R Z7692 u89 89),Z3873,Z3873⟩⟩,⟨⟨(R Z1040 u68 68),Z5561,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1959,Z6264,Z1959,Z1959⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z7003,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩,Z4921⟩⟩,⟨⟨⟨Z308,(R Z5027 u126 126),Z308,Z308⟩,⟨Z1394,(R Z5749 u127 127),Z1394,Z1394⟩,⟨Z2202,Z6618,Z2202,Z2202⟩,⟨Z3115,(R Z7224 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z559,(R Z5266 u126 126),Z559,Z559⟩,⟨(R u32 Z1580 32),(R Z5867 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2340 77),(R Z6771 u68 68),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3515,Z7355,Z3515,Z3515⟩⟩,⟨⟨Z775,Z5464,Z775,Z775⟩,⟨Z1821,Z6106,Z1821,Z1821⟩,⟨(R Z2626 u119 119),Z6892,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨(R Z4512 u127 127),Z7735,(R Z4512 u127 127),(R Z4512 u127 127)⟩⟩,⟨⟨(R Z1145 u85 85),(R Z5582 u126 126),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u55 Z1993 55),Z6416,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u113 Z2921 113),(R Z7046 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4968,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1210 32),(R Z5661 u126 126),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),(R Z6506 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2994 u114 114) u126 126),(R Z7121 u89 89),(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩⟩,⟨⟨Z349,(R (R Z5056 u126 126) u127 127),Z349,Z349⟩,⟨(R u96 Z1440 96),(R Z5786 u126 126),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2238,Z6709,Z2238,Z2238⟩,⟨Z3184,(R Z7257 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R u77 Z648 77),(R Z5339 u127 127),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1651 96),(R Z5977 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,(R (R Z6832 u68 68) u89 89),Z2401,Z2401⟩,⟨Z3656,Z7378,Z3656,Z3656⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5521,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6164,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2712 113),Z6924,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨(R Z4825 u127 127),Z7770,(R Z4825 u127 127),(R Z4825 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4986,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z5696 u126 126),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2133,Z6541,Z2133,Z2133⟩,⟨(R Z3047 u127 127),Z7146,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),(R Z5156 u127 127),(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨(R Z1489 u13 13),(R (R Z5816 u126 126) u127 127),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2274 112),(R Z6732 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3330,(R Z7278 u74 74),Z3330,Z3330⟩⟩,⟨⟨(R u77 Z668 77),(R Z5380 u126 126),(R u77 Z668 77),(R u77 Z668 77)⟩,⟨Z1749,(R Z6012 u68 68),Z1749,Z1749⟩,⟨(R u48 Z2458 48),(R Z6850 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3764,Z7602,Z3764,Z3764⟩⟩,⟨⟨Z989,(R Z5541 u127 127),Z989,Z989⟩,⟨Z1927,(R Z6224 u74 74),Z1927,Z1927⟩,⟨Z2776,(R Z6986 u89 89),Z2776,Z2776⟩,⟨(R Z4902 u127 127),Z7816,(R Z4902 u127 127),(R Z4902 u127 127)⟩⟩⟩,⟨⟨⟨Z282,Z5009,Z282,Z282⟩,⟨Z1362,(R Z5730 u126 126),Z1362,Z1362⟩,⟨Z2170,Z6584,Z2170,Z2170⟩,⟨Z3080,(R Z7182 u74 74),Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5225,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1548 96),(R (R Z5852 u126 126) u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2326,(R (R Z6755 u68 68) u74 74),Z2326,Z2326⟩,⟨Z3437,Z7330,Z3437,Z3437⟩⟩,⟨⟨Z741,(R Z5415 u126 126),Z741,Z741⟩,⟨Z1799,Z6066,Z1799,Z1799⟩,⟨(R u113 Z2512 113),(R Z6872 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3878,(R Z7697 u89 89),Z3878,Z3878⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z5565 u127 127),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1969,Z6272,Z1969,Z1969⟩,⟨(R u55 Z2844 55),Z7010,(R u55 Z2844 55),(R u55 Z2844 55)⟩,Z4925⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5031,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1406,Z5758,Z1406,Z1406⟩,⟨Z2208,Z6628,Z2208,Z2208⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z7239 u74 74) u89 89),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z564,(R Z5283 u126 126),Z564,Z564⟩,⟨(R u96 Z1600 96),(R (R Z5871 u126 126) u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),(R Z6776 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3531,Z7360,Z3531,Z3531⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5479 u126 126),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1832,(R Z6126 u89 89),Z1832,Z1832⟩,⟨Z2647,Z6899,Z2647,Z2647⟩,⟨(R Z4716 u126 126),Z7741,(R Z4716 u126 126),(R Z4716 u126 126)⟩⟩,⟨⟨(R u21 Z1160 21),(R (R Z5586 u126 126) u127 127),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2016,Z6428,Z2016,Z2016⟩,⟨(R u113 Z2933 113),(R Z7051 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4943⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33927 ok33927)
