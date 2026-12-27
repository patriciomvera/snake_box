import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s23102 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135039058432458864) (lf 90117) (lf 90117)) (lf 1515577) (lf 8523603999) (lf 3547567)) (node (node (lf 927837190414786698) (lf 8559964868217642598414) (lf 927837190414786698) (lf 927837190414786698)) (lf 12819325111) (lf 1144045712696787118) (lf 3449251)) (node (node (lf 50031738740763) (lf 129755660517446) (lf 50031738740763) (lf 50031738740763)) (lf 59928551661581) (lf 136905775456441) (lf 810737553593761820)) (node (lf 103365905588364) (lf 47834326425623) (lf 3178761) (lf 1080959579020197934))) (node (node (node (lf 11342585993) (lf 78074452492296) (lf 11342585993) (lf 11342585993)) (lf 16711622837) (lf 66528037642281) (lf 3162451)) (node (node (lf 792713258540826760) (lf 130851414065166) (lf 792713258540826760) (lf 792713258540826760)) (lf 1564857) (lf 1085498367919587536) (lf 3408255)) (node (node (lf 10537361549) (lf 134156391448686) (lf 10537361549) (lf 10537361549)) (lf 131405666967695) (lf 13946297033705294348346) (lf 837759151492251678)) (node (lf 3288719405) (lf 1108004270018969750) (lf 3326231) (lf 918834390481076278))) (node (node (node (lf 24740957921293) (lf 8781695088973470040072) (lf 24740957921293) (lf 24740957921293)) (lf 1548349) (lf 16846266603) (lf 3473761)) (node (node (lf 47832447049751) (lf 134150485868566) (lf 47832447049751) (lf 47832447049751)) (lf 14295867589) (lf 139104933028053) (lf 837759150552727568)) (node (node (lf 104464276209806) (lf 134156257230956) (lf 104464276209806) (lf 104464276209806)) (lf 14027448465) (lf 14020088509751603462204) (lf 837761900606865448)) (node (lf 16174686381) (lf 2040025) (lf 3473695) (lf 1080966176089964602))) (node (node (node (lf 25840603766799) (lf 1146892) (lf 25840603766799) (lf 25840603766799)) (lf 16980091061) (lf 1080994218401956012) (lf 3408241)) (node (node (lf 1261056277933662216) (lf 9224480004834669281302) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 15637995657) (lf 140204444672183) (lf 819744752580083736)) (node (lf 860201) (lf 1089990970954113218) (lf 140204511772910) (lf 927836092177694764)) (node (lf 134153036562613) (lf 6241869853) (lf 3457327) (lf 1135020366734786638)))) (node (node (node (node (lf 13020446858) (lf 1144052854756982908) (lf 13020446858) (lf 13020446858)) (lf 8120639543) (lf 761945) (lf 3293509)) (node (node (lf 10035244958226898321416) (lf 84671925010446) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12819292335) (lf 13577312605488510992464) (lf 3187075)) (node (node (lf 120407194837147) (lf 1900648) (lf 120407194837147) (lf 120407194837147)) (lf 114912724033677) (lf 136905641107641) (lf 927831143905607708)) (node (lf 1433647) (lf 119311441748167) (lf 3358987) (lf 819754099167117364))) (node (node (node (lf 1006739467) (lf 8781325793804024987656) (lf 1006739467) (lf 1006739467)) (lf 9150418326558640242840) (lf 197920146923560) (lf 3342675)) (node (node (lf 12147990681) (lf 8707908115977032499214) (lf 12147990681) (lf 12147990681)) (lf 1515697) (lf 16846332147) (lf 3539327)) (node (node (lf 103364630364300) (lf 115461874925636) (lf 103364630364300) (lf 103364630364300)) (lf 130855844044942) (lf 139105067163867) (lf 954852741804097566)) (node (lf 3288703017) (lf 8120901719) (lf 3490073) (lf 963877534855512118))) (node (node (node (lf 81000834017446539126980612) (lf 9076870015751124008968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 8389107771) (lf 68726792478765) (lf 3162467)) (node (node (lf 100615985504407) (lf 9076680872263355498518) (lf 100615985504407) (lf 100615985504407)) (lf 179226167271490) (lf 1135043461982863572) (lf 963859940119330832)) (node (node (lf 3557105669) (lf 137455329034356) (lf 3557105669) (lf 3557105669)) (lf 1974481) (lf 139105000128748) (lf 963862690173468712)) (node (lf 8855234388183685070992) (lf 51133398278171) (lf 3195173) (lf 927853684363739212))) (node (node (node (lf 43432789794827) (lf 130851279847436) (lf 43432789794827) (lf 43432789794827)) (lf 9298010295745849426076) (lf 69826572574767) (lf 3506545)) (node (node (lf 101715094462601) (lf 115459056353306) (lf 101715094462601) (lf 101715094462601)) (lf 14564237449) (lf 1144050661371822262) (lf 927831143637172248)) (node (lf 128104984289417) (lf 12544308438262711230546) (lf 3162371) (lf 1080958479508570156)) (node (lf 516151) (lf 8389369933) (lf 3309875) (lf 1117009266760155220)))) (node (node (node (node (lf 106501) (lf 9298113862040845713436) (lf 106501) (lf 106501)) (lf 8120639529) (lf 23757406274) (lf 3227975)) (node (node (lf 10035389090457605734408) (lf 130851414065166) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 17114325167) (lf 13577312604388730732592) (lf 3391869)) (node (node (lf 837756402579759242) (lf 2015350) (lf 837756402579759242) (lf 837756402579759242)) (lf 114362968211596) (lf 1121530463204868280) (lf 1116982328255512604)) (node (lf 11142328850567662002190) (lf 135804250415255) (lf 3375377) (lf 954862087988478004))) (node (node (node (lf 9597722763) (lf 115457848393736) (lf 9597722763) (lf 9597722763)) (lf 8254873627) (lf 16712016041) (lf 3408215)) (node (node (lf 12080873624) (lf 9003083042754686468110) (lf 12080873624) (lf 12080873624)) (lf 680003) (lf 16846315731) (lf 734170311808974864)) (node (node (lf 10551960982613777399822) (lf 134153707094086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 7583965263) (lf 9372081034555501134010) (lf 1116982328389730334)) (node (lf 7583703081) (lf 8120901657) (lf 3375389) (lf 1135007172595253302))) (node (node (node (lf 95118293082253) (lf 8781289767206029213708) (lf 95118293082253) (lf 95118293082253)) (lf 8389107757) (lf 62129722466349) (lf 3309923)) (node (node (lf 100066162573463) (lf 115458787917846) (lf 100066162573463) (lf 100066162573463)) (lf 14027382981) (lf 2023543) (lf 1134996725959720976)) (node (node (lf 3691372585) (lf 9003083092232709718120) (lf 3691372585) (lf 3691372585)) (lf 50033618231379) (lf 2089087) (lf 1134999476013858856)) (node (lf 20535787574) (lf 138003407855771) (lf 3162407) (lf 1080976071694614604))) (node (node (node (lf 87420906365067) (lf 115458116829196) (lf 87420906365067) (lf 87420906365067)) (lf 4228341791) (lf 69826438094895) (lf 3342709)) (node (node (lf 14564139161) (lf 130852219371546) (lf 14564139161) (lf 14564139161)) (lf 1044953874766020804) (lf 66528440393833) (lf 1080953530968047640)) (node (lf 127555161366664) (lf 14295916741) (lf 3293443) (lf 810743601377476654)) (node (lf 4228309015) (lf 6376087631) (lf 3522875) (lf 1117010366271782998)))) (node (node (node (node (lf 1188972292932182020) (lf 76974940848136) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 12416639129) (lf 1990819) (lf 3457357)) (node (node (lf 114910844559503) (lf 8781532962685419290638) (lf 114910844559503) (lf 114910844559503)) (lf 499761) (lf 132507192074449) (lf 3506557)) (node (node (lf 1286173) (lf 135255500439656) (lf 1286173) (lf 1286173)) (lf 1695823) (lf 68727731871803) (lf 774708756708950046)) (node (lf 130854635831471) (lf 135804116066455) (lf 3490065) (lf 1116991674574110772))) (node (node (node (lf 1155085) (lf 107761266884616) (lf 1155085) (lf 1155085)) (lf 104466222637210) (lf 8255283307) (lf 3318163)) (node (node (lf 1237015) (lf 1228822) (lf 1237015) (lf 1237015)) (lf 1613893) (lf 66528305913909) (lf 774708755769425936)) (node (node (lf 105014032031887) (lf 134154512400466) (lf 105014032031887) (lf 105014032031887)) (lf 7583965201) (lf 14020088513050675347548) (lf 783718705078321192)) (node (lf 11879702673) (lf 14564384921) (lf 3522845) (lf 954865386523361338))) (node (node (node (lf 918828891648401546) (lf 9076473701182937939980) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685107357) (lf 139104396091565) (lf 3309929)) (node (node (lf 1253401) (lf 9076743922658138800150) (lf 1253401) (lf 1253401)) (lf 15638077639) (lf 69826975031351) (lf 756694357796782104)) (node (lf 1384489) (lf 120410953392339) (lf 140204578889967) (lf 819749701120606252)) (node (lf 7852236853) (lf 137453652033690) (lf 3309863) (lf 963883580894396494))) (node (node (node (lf 113810124955787) (lf 9003074034455920082956) (lf 113810124955787) (lf 113810124955787)) (lf 8523341879) (lf 1144046262788374734) (lf 3309943)) (node (node (lf 32437673631771) (lf 134153572876356) (lf 32437673631771) (lf 32437673631771)) (lf 1044953874766020744) (lf 136905775554793) (lf 734173611149213724)) (node (lf 7315234829) (lf 16443416773) (lf 3449251) (lf 927837191689322542)) (node (lf 104465954168982) (lf 8523604055) (lf 3440961) (lf 1117012565295038554))))) (node (node (node (node (node (lf 141841429250052) (lf 1144046257687216240) (lf 141841429250052) (lf 141841429250052)) (lf 3825655861) (lf 778333) (lf 3178821)) (node (node (lf 927837191354310794) (lf 8781325797102559870990) (lf 927837191354310794) (lf 927837191354310794)) (lf 12819325103) (lf 1974385) (lf 3473785)) (node (node (lf 50031738707979) (lf 135253218738246) (lf 50031738707979) (lf 50031738707979)) (lf 12249124504285802504204) (lf 136905775325369) (lf 819744752848519196)) (node (lf 129754989985965) (lf 65426781003799) (lf 3211529) (lf 1116988376039227438))) (node (node (node (lf 11342651529) (lf 8781289765007005958152) (lf 11342651529) (lf 11342651529)) (lf 12416524441) (lf 197920146980969) (lf 3195219)) (node (node (lf 936845489248256140) (lf 134149948997646) (lf 936845489248256140) (lf 936845489248256140)) (lf 1564849) (lf 1085498367650955440) (lf 3441023)) (node (node (lf 12684861595) (lf 135255903092846) (lf 12684861595) (lf 12684861595)) (lf 131405532684431) (lf 13946306040904549089338) (lf 878304192522305566)) (node (lf 3288719401) (lf 1108003719927611542) (lf 3375385) (lf 927841589735833654))) (node (node (node (lf 42333143965709) (lf 9003056017858387312648) (lf 42333143965709) (lf 42333143965709)) (lf 4094124085) (lf 16846282987) (lf 3490145)) (node (node (lf 1252030385236410391) (lf 135249997512726) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 116561924366530) (lf 139104933028021) (lf 918823943845543952)) (node (node (lf 104464276177038) (lf 135255903092846) (lf 104464276177038) (lf 104464276177038)) (lf 1712333) (lf 139105067245805) (lf 918826693899681832)) (node (lf 11879653521) (lf 1777817) (lf 3490079) (lf 1116994973108994106))) (node (node (node (lf 43432789811215) (lf 115458116829196) (lf 43432789811215) (lf 43432789811215)) (lf 12684992669) (lf 1135037413930401964) (lf 3441009)) (node (node (lf 10268893321) (lf 107762474844186) (lf 10268893321) (lf 10268893321)) (lf 15638077637) (lf 136905775308983) (lf 837759151089598488)) (node (lf 7046766601) (lf 1744981) (lf 140204511772862) (lf 954857689941966892)) (node (lf 1499191) (lf 6241820749) (lf 3162419) (lf 1144027565989544014)))) (node (node (node (node (lf 872488965) (lf 7896026202248525037592) (lf 872488965) (lf 872488965)) (lf 3825639465) (lf 1585318752055656528) (lf 3342661)) (node (node (lf 10035389073414974177288) (lf 1163278) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12819292319) (lf 13577312605488510992432) (lf 3219847)) (node (node (lf 120407060603019) (lf 1933420) (lf 120407060603019) (lf 120407060603019)) (lf 130306155323533) (lf 1121531563521933528) (lf 963859940924637212)) (node (lf 3288719375) (lf 119311441748119) (lf 3178765) (lf 837768497676632116))) (node (node (node (lf 1812045835) (lf 9076473698983914684424) (lf 1812045835) (lf 1812045835)) (lf 1531963) (lf 16712081641) (lf 3391829)) (node (node (lf 14295474329) (lf 8781695092272004923406) (lf 14295474329) (lf 14295474329)) (lf 104466222612656) (lf 16443662547) (lf 94568939282476)) (node (node (lf 1302559) (lf 137452107808836) (lf 1302559) (lf 1302559)) (lf 130855776862350) (lf 139105067032763) (lf 963859941058854942)) (node (lf 3288702993) (lf 5973401625) (lf 3522841) (lf 981884785264377910))) (node (node (node (lf 81000834017453136196747268) (lf 78074720927756) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 4094074925) (lf 59930564993069) (lf 3195235)) (node (node (lf 118208171548823) (lf 108861718052886) (lf 118208171548823) (lf 118208171548823)) (lf 1468220762757849154) (lf 1135043461982863540) (lf 981874338628845584)) (node (node (lf 160531650772996) (lf 137455463252086) (lf 160531650772996) (lf 160531650772996)) (lf 1712273) (lf 139105000128700) (lf 981877088682983464)) (node (lf 3959873589) (lf 52232909905947) (lf 3260709) (lf 954875282128011340))) (node (node (node (lf 43433863536651) (lf 134149814779916) (lf 43433863536651) (lf 43433863536651)) (lf 1564735) (lf 62129856700463) (lf 3539313)) (node (node (lf 119307280507017) (lf 129752707727386) (lf 119307280507017) (lf 119307280507017)) (lf 15637979273) (lf 1117028513516011702) (lf 954852741401444376)) (node (lf 128105521160329) (lf 12544308438262711230532) (lf 3187075) (lf 1116987276527599660)) (node (lf 450583) (lf 6241755165) (lf 3326259) (lf 1135023665269669972)))) (node (node (node (node (lf 565253) (lf 6863008549512073887796) (lf 565253) (lf 565253)) (lf 8120639513) (lf 1925315) (lf 3293511)) (node (node (lf 79724190736521) (lf 134149948997646) (lf 79724190736521) (lf 79724190736521)) (lf 17114325151) (lf 132507192107241) (lf 3416479)) (node (node (lf 981871590655615114) (lf 2048122) (lf 981871590655615114) (lf 981871590655615114)) (lf 129756332400780) (lf 2056315) (lf 1134996726765027356)) (node (lf 131403519221903) (lf 135804116164807) (lf 3408145) (lf 963869287243235380))) (node (node (node (lf 10403029131) (lf 127552476479496) (lf 10403029131) (lf 10403029131)) (lf 11585104751533025091610) (lf 136355549880488) (lf 3424599)) (node (node (lf 14228357272) (lf 9076870019049658892302) (lf 14228357272) (lf 14228357272)) (lf 1614019) (lf 2007157) (lf 734172510832263184)) (node (node (lf 10551960982613777367054) (lf 135253218738246) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 5436465169) (lf 9298289549712696230074) (lf 1134996726899245086)) (node (lf 7583703057) (lf 14564384981) (lf 3391773) (lf 1144014371850010678))) (node (node (node (lf 112711552966797) (lf 9076437672385918910476) (lf 112711552966797) (lf 112711552966797)) (lf 8389107741) (lf 68726792233005) (lf 3342691)) (node (node (lf 117658348617879) (lf 134150485868566) (lf 117658348617879) (lf 117658348617879)) (lf 14564253893) (lf 69827109511255) (lf 1144003925214478352)) (node (node (lf 19730382888) (lf 9076870068527682142312) (lf 19730382888) (lf 19730382888)) (lf 1522263958689046594) (lf 14093884496544902398014) (lf 1144006675268616232)) (node (lf 1482805) (lf 16779010258) (lf 3211559) (lf 1117004868713644108))) (node (node (node (lf 96217938927759) (lf 137448349712396) (lf 96217938927759) (lf 96217938927759)) (lf 8523341883) (lf 140203907735759) (lf 3211639)) (node (node (lf 119309428007049) (lf 9003074042152501477402) (lf 119309428007049) (lf 119309428007049)) (lf 972891882010476680) (lf 13872496543863466033208) (lf 1116982327987077144)) (node (lf 127555698237576) (lf 16443416787) (lf 3318163) (lf 819750800632234030)) (node (lf 7986405399) (lf 8523604059) (lf 3350935) (lf 1135024764781297750)))) (node (node (node (node (lf 1188972293469052932) (lf 7231754255613330292744) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 16711622839) (lf 1597603) (lf 3539277)) (node (node (lf 97316510998665) (lf 8781541969884674048014) (lf 97316510998665) (lf 97316510998665)) (lf 466993) (lf 132507191877809) (lf 3539325)) (node (node (lf 1279072875734867994) (lf 130857722298476) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 61028197523471) (lf 69827243630651) (lf 783715955963707422)) (node (lf 130853696299150) (lf 1108004270019068102) (lf 3211543) (lf 1135006073083625524))) (node (node (node (lf 24740152582155) (lf 127552476479496) (lf 24740152582155) (lf 24740152582155)) (lf 137451705696443) (lf 8255299691) (lf 3375457)) (node (node (lf 30238650343447) (lf 115458787917846) (lf 30238650343447) (lf 30238650343447)) (lf 1459208065340948484) (lf 68727329169461) (lf 783715955024183312)) (node (node (lf 105014031999119) (lf 135254024044626) (lf 105014031999119) (lf 105014031999119)) (lf 14027448525) (lf 14020088513050675347516) (lf 878297596123529256)) (node (lf 16174686383) (lf 1777877) (lf 3359007) (lf 963872585778118714))) (node (node (node (lf 918828892453707914) (lf 84671790792716) (lf 918828892453707914) (lf 918828892453707914)) (lf 16980091067) (lf 139104127393965) (lf 3457387)) (node (node (lf 1261038683667218440) (lf 9076843001849941131286) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 14027382921) (lf 1684412239320891446) (lf 774708756306296856)) (node (lf 401449) (lf 981902380739748034) (lf 140204578889919) (lf 837764099630121004)) (node (lf 958517) (lf 6241869909) (lf 3326247) (lf 981897979403911246))) (node (node (node (lf 113811198828687) (lf 9076861010750892507148) (lf 113811198828687) (lf 113811198828687)) (lf 4228243487) (lf 1144046262788374702) (lf 3375481)) (node (node (lf 50029859676187) (lf 137452107808836) (lf 50029859676187) (lf 50029859676187)) (lf 1044953874766004360) (lf 136905775554777) (lf 756694358065217564)) (node (lf 11068532865974057410572) (lf 1098997070630109380) (lf 3482023) (lf 954858789453594670)) (node (lf 135252682408119) (lf 6376054815) (lf 3473729) (lf 1135026963804553306))))) (node (node (node (node (node (lf 1335435) (lf 1135043456478969976) (lf 1335435) (lf 1335435)) (lf 3825655849) (lf 778329) (lf 3195205)) (node (node (lf 1187857) (lf 9076473702282449567758) (lf 1187857) (lf 1187857)) (lf 12819325087) (lf 62129856946281) (lf 3506553)) (node (node (lf 10404369013426501148682) (lf 137452242026566) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 100344827939109294114897932) (lf 136905641238745) (lf 837759151358033948)) (node (lf 129754184654988) (lf 65426780905495) (lf 3293449) (lf 1135002774548742190))) (node (node (node (lf 92369178460297) (lf 82472499068936) (lf 92369178460297) (lf 92369178460297)) (lf 16711622825) (lf 1621361844068098088) (lf 3277139)) (node (node (lf 936845489248256136) (lf 135249460641806) (lf 936845489248256136) (lf 936845489248256136)) (lf 1548473) (lf 1085497268139327664) (lf 3473791)) (node (node (lf 103914386186381) (lf 137455463252086) (lf 103914386186381) (lf 103914386186381)) (lf 130855844044998) (lf 140204713140443) (lf 918823944785068062)) (node (lf 3288719377) (lf 1777753) (lf 3424537) (lf 954863187500105782))) (node (node (node (lf 42334217707533) (lf 9076842994153359736840) (lf 42334217707533) (lf 42334217707533)) (lf 4094124077) (lf 1941613) (lf 3514795)) (node (node (lf 1252047979033067543) (lf 137449020801046) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1630279) (lf 136905641074869) (lf 927831143100301328)) (node (node (lf 3557138473) (lf 137454926381166) (lf 3557138473) (lf 3557138473)) (lf 16174948557) (lf 139105067245757) (lf 927833893154439208)) (node (lf 16174686377) (lf 16711884953) (lf 3522847) (lf 1135009371618508858))) (node (node (node (lf 43433863553039) (lf 127552744914956) (lf 43433863553039) (lf 43433863553039)) (lf 16980091053) (lf 1957999) (lf 3457393)) (node (node (lf 12416393367) (lf 108861986488346) (lf 12416393367) (lf 12416393367)) (lf 14027366537) (lf 140204310192311) (lf 878304192119652376)) (node (lf 7046766601) (lf 48933972369477) (lf 140204511707326) (lf 963864889196724268)) (node (lf 466999) (lf 8389369941) (lf 3195187) (lf 963886879429279828)))) (node (node (node (node (lf 73733) (lf 7822338307344378200092) (lf 73733) (lf 73733)) (lf 8120639541) (lf 1777873) (lf 3162439)) (node (node (lf 10035389090457605750796) (lf 115458251046926) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 17114325175) (lf 13577312605488510795824) (lf 3244411)) (node (node (lf 120409073885339) (lf 1949806) (lf 120409073885339) (lf 120409073885339)) (lf 130305886822541) (lf 1121531563521802424) (lf 981874339434151964)) (node (lf 4228243471) (lf 135804250415303) (lf 3293453) (lf 918833290969448500))) (node (node (node (lf 1812062219) (lf 108860778528776) (lf 1812062219) (lf 1812062219)) (lf 8254890043) (lf 136905372803241) (lf 3424597)) (node (node (lf 14295670937) (lf 9003056021156922195982) (lf 14295670937) (lf 14295670937)) (lf 565315) (lf 16846348531) (lf 98966985793588)) (node (node (lf 17044242358287) (lf 127556637229126) (lf 17044242358287) (lf 17044242358287)) (lf 1712209) (lf 140204578660539) (lf 981874339568369694)) (node (lf 7583703085) (lf 8120901717) (lf 3277083) (lf 1080963977066709046))) (node (node (node (lf 86321394720907) (lf 8559928838321111941132) (lf 86321394720907) (lf 86321394720907)) (lf 8389107765) (lf 68727060930637) (lf 3228003)) (node (node (lf 118209782161559) (lf 8560181045397803286550) (lf 118209782161559) (lf 118209782161559)) (lf 14430101703) (lf 1117027414004367540) (lf 1080953530431176720)) (node (node (lf 160532187643908) (lf 9076870056433054236754) (lf 160532187643908) (lf 160532187643908)) (lf 16174948497) (lf 139105000063164) (lf 1080956280485314600)) (node (lf 20535754804) (lf 67626072694811) (lf 3309861) (lf 963882481382768716))) (node (node (node (lf 43433863667727) (lf 107761535320076) (lf 43433863667727) (lf 43433863667727)) (lf 4228341815) (lf 69826438324271) (lf 3277173)) (node (node (lf 12416393353) (lf 130852219371546) (lf 12416393353) (lf 12416393353)) (lf 15638077577) (lf 1144050111280234678) (lf 963859940656201752)) (node (lf 101166882300040) (lf 14564368595) (lf 3195139) (lf 1135001675037114412)) (node (lf 974903) (lf 8389369885) (lf 3359035) (lf 981902377450422358)))) (node (node (node (node (lf 1122313) (lf 9371765743541136310324) (lf 1122313) (lf 1122313)) (lf 12416639157) (lf 1925283) (lf 3342663)) (node (node (lf 97316511015053) (lf 137448483930126) (lf 97316511015053) (lf 97316511015053)) (lf 516157) (lf 132507192107217) (lf 3441021)) (node (node (lf 981886983818403978) (lf 137453047332946) (lf 981886983818403978) (lf 981886983818403978)) (lf 129756131000460) (lf 69827377979451) (lf 1144003926019784732)) (node (lf 131404458745999) (lf 118211661586583) (lf 3440913) (lf 981883685752750132))) (node (node (node (lf 10403045515) (lf 130851011411976) (lf 10403045515) (lf 10403045515)) (lf 138001394393243) (lf 1925227) (lf 3359067)) (node (node (lf 14228553880) (lf 84672461881366) (lf 14228553880) (lf 14228553880)) (lf 1630403) (lf 68727597867093) (lf 734173610343907344)) (node (node (lf 87421577519247) (lf 8560235114981610897478) (lf 87421577519247) (lf 87421577519247)) (lf 7583965261) (lf 9372076526007534436538) (lf 1144003926154002462)) (node (lf 11879702701) (lf 1777879) (lf 3473693) (lf 918836589504331834))) (node (node (node (lf 774704907479523466) (lf 7748308127873434304524) (lf 774704907479523466) (lf 774704907479523466)) (lf 12685107381) (lf 139104127639757) (lf 3178857)) (node (node (lf 117659959230615) (lf 135249997512726) (lf 117659959230615) (lf 117659959230615)) (lf 15637995717) (lf 69827109511223) (lf 734172511369134104)) (node (lf 19730448424) (lf 1522266157712302146) (lf 14093884496544365527102) (lf 783720904101576748)) (node (lf 466997) (lf 14698561690) (lf 3227943) (lf 1135019267223158860))) (node (node (node (lf 113810124972175) (lf 8707809035685718540300) (lf 113810124972175) (lf 113810124972175)) (lf 4228309039) (lf 140203907735727) (lf 3252619)) (node (node (lf 972878684850667656) (lf 1605700) (lf 972878684850667656) (lf 972878684850667656)) (lf 1044949476048404616) (lf 13872496543862660726840) (lf 1134996726496591896)) (node (lf 1417261) (lf 14564368581) (lf 3326211) (lf 837765199141748782)) (node (lf 135802102669463) (lf 6376087583) (lf 3375425) (lf 1144031964036055126)))) (node (node (node (node (lf 92919001391241) (lf 8707493781512778776584) (lf 92919001391241) (lf 92919001391241)) (lf 12416622761) (lf 133056612024482) (lf 3359055)) (node (node (lf 114908697043081) (lf 115458251046926) (lf 114908697043081) (lf 114908697043081)) (lf 1441185969646010416) (lf 132507057856721) (lf 3359103)) (node (node (lf 10478164998020038606860) (lf 135255768875116) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12322920488879407095822) (lf 69827243499579) (lf 810737553727979550)) (node (lf 130854635823246) (lf 972895731106496662) (lf 3277079) (lf 1144013272338382900))) (node (node (node (lf 42332338626571) (lf 130851011411976) (lf 42332338626571) (lf 42332338626571)) (lf 137451571470490) (lf 1630370142700273771) (lf 3408225)) (node (node (lf 47830836387863) (lf 127553416003606) (lf 47830836387863) (lf 47830836387863)) (lf 1459212463387459588) (lf 1675405039931916340) (lf 810737552788455440)) (node (node (lf 87421510402190) (lf 130857453863016) (lf 87421510402190) (lf 87421510402190)) (lf 1712335) (lf 14020088513050675216444) (lf 810740302842593320)) (node (lf 11879686313) (lf 16711885013) (lf 3408159) (lf 981886984287633466))) (node (node (node (lf 1171471) (lf 107761535320076) (lf 1171471) (lf 1171471)) (lf 12685058221) (lf 1135039063399416012) (lf 3285391)) (node (node (lf 1261056277933662230) (lf 9076870023447705403414) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 15638143175) (lf 1684415537855774774) (lf 783715955561054232)) (node (lf 466985) (lf 1089988771796639938) (lf 140204578824383) (lf 918828892922937388)) (node (lf 16443187381) (lf 6241869901) (lf 3375405) (lf 1080977171206242382))) (node (node (node (lf 783713206245908618) (lf 82472901722126) (lf 783713206245908618) (lf 783713206245908618)) (lf 8523341871) (lf 1080995317913600174) (lf 3408249)) (node (node (lf 32437673615371) (lf 1622086) (lf 32437673615371) (lf 32437673615371)) (lf 1679437) (lf 136905775554745) (lf 774708756574732316)) (node (lf 130304007577741) (lf 1761367) (lf 3514795) (lf 963865988708352046)) (node (lf 135252279746710) (lf 8523604047) (lf 3506497) (lf 1144034163059310682))))) (node (node (node (node (node (lf 1597579) (lf 1144050655733727352) (lf 1597579) (lf 1597579)) (lf 3825655833) (lf 778321) (lf 3260741)) (node (node (lf 9346855575561) (lf 84671925010446) (lf 9346855575561) (lf 9346855575561)) (lf 17114325179) (lf 62129722695729) (lf 3539321)) (node (node (lf 102815008792731) (lf 1720402) (lf 102815008792731) (lf 102815008792731)) (lf 130306155323589) (lf 136905641238713) (lf 918823944650850332)) (node (lf 129754989961356) (lf 103367511432038939215151126) (lf 3326217) (lf 1144009973803499566))) (node (node (node (lf 1138699) (lf 8559964864919107715080) (lf 1138699) (lf 1138699)) (lf 16711622809) (lf 197919610052648) (lf 3293523)) (node (node (lf 936845489248239752) (lf 137448483930126) (lf 936845489248239752) (lf 936845489248239752)) (lf 1548465) (lf 16577896691) (lf 3506559)) (node (node (lf 12684861581) (lf 108864805060676) (lf 12684861581) (lf 12684861581)) (lf 114363102445710) (lf 140204713140411) (lf 927831144039825438)) (node (lf 7583703087) (lf 5973401685) (lf 3473689) (lf 963870386754863158))) (node (node (node (lf 42334217805837) (lf 9003083039456151584776) (lf 42334217805837) (lf 42334217805837)) (lf 4094124061) (lf 68726792478797) (lf 3539297)) (node (node (lf 1252047979033116695) (lf 107762206408726) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 179225630400578) (lf 139104664330421) (lf 954852740864573456)) (node (node (lf 3020234757) (lf 135256305746036) (lf 3020234757) (lf 3020234757)) (lf 14027432081) (lf 139105067180221) (lf 954855490918711336)) (node (lf 16174686353) (lf 1794139) (lf 3178789) (lf 1144016570873266234))) (node (node (node (lf 25840603750411) (lf 129751768203276) (lf 25840603750411) (lf 25840603750411)) (lf 16980091037) (lf 69826572574799) (lf 3482023)) (node (node (lf 14563877015) (lf 1261594) (lf 14563877015) (lf 14563877015)) (lf 15638143173) (lf 1144050661371822294) (lf 918823944382414872)) (node (lf 57727649128457) (lf 64327135158341) (lf 140204243271870) (lf 981879287706239020)) (node (lf 3825655831) (lf 6241820701) (lf 3277107) (lf 981901277938794580)))) (node (node (node (node (lf 4630585349) (lf 9298077833243826683932) (lf 4630585349) (lf 4630585349)) (lf 3825541145) (lf 1769680) (lf 3211591)) (node (node (lf 10035389090457605750792) (lf 129751902421006) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12819226783) (lf 13577312605488242360368) (lf 3342715)) (node (node (lf 120409073901723) (lf 1998964) (lf 120409073901723) (lf 120409073901723)) (lf 129756332400836) (lf 1121531562716496056) (lf 1080953531236483100)) (node (lf 7449468943) (lf 119311441649815) (lf 3244303) (lf 927840490224205876))) (node (node (node (lf 1197971795471335435) (lf 1114120) (lf 1197971795471335435) (lf 1197971795471335435)) (lf 8254906427) (lf 16175145129) (lf 3359063)) (node (node (lf 14295670941) (lf 8781713106670514438158) (lf 14295670941) (lf 14295670941)) (lf 581699) (lf 16577880275) (lf 117658683621443)) (node (node (lf 10551960982613777399830) (lf 130855172161606) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 5436465229) (lf 9372081034555501134042) (lf 1080953531370700830)) (node (lf 3288670225) (lf 5973385241) (lf 3326235) (lf 1116992774085738550))) (node (node (node (lf 112710479093899) (lf 8707502790911056789516) (lf 112710479093899) (lf 112710479093899)) (lf 4094009373) (lf 68727060930605) (lf 3260771)) (node (node (lf 118209782210711) (lf 9224263832052555104278) (lf 118209782210711) (lf 118209782210711)) (lf 117661570228418) (lf 1135041812513849524) (lf 1116982327450206224)) (node (node (lf 160532187676676) (lf 9224480037820018114642) (lf 160532187676676) (lf 160532187676676)) (lf 1728595) (lf 139104597409980) (lf 1116985077504344104)) (node (lf 20535787572) (lf 12765696389844770185242) (lf 3326245) (lf 981896879892283468))) (node (node (node (lf 9961593105864873598986) (lf 8707745985290935238668) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 4228341807) (lf 61030076637231) (lf 3309941)) (node (node (lf 14563877001) (lf 135250265948186) (lf 14563877001) (lf 14563877001)) (lf 15638143113) (lf 2039929) (lf 981874339165716504)) (node (lf 127555698294953) (lf 134704470319301) (lf 3260675) (lf 1144008874291871788)) (node (lf 7986405399) (lf 6376087639) (lf 3506491) (lf 1080981569252753494)))) (node (node (node (node (lf 22541666230281) (lf 9298113888429124780108) (lf 22541666230281) (lf 22541666230281)) (lf 12416639145) (lf 1990851) (lf 3375437)) (node (node (lf 114908697059465) (lf 107761669537806) (lf 114908697059465) (lf 114908697059465)) (lf 516145) (lf 132507192107185) (lf 3473789)) (node (node (lf 981886983952621706) (lf 129757942218856) (lf 981886983952621706) (lf 981886983952621706)) (lf 1062963875027648652) (lf 68727732002875) (lf 756694358199435294)) (node (lf 104465417232526) (lf 135804116164759) (lf 3457297) (lf 1080962877555081268))) (node (node (node (lf 84671925944459) (lf 135249057988616) (lf 84671925944459) (lf 84671925944459)) (lf 138001528610971) (lf 7449976939) (lf 3391835)) (node (node (lf 14228553884) (lf 108861718052886) (lf 14228553884) (lf 14228553884)) (lf 1728707) (lf 68727597867061) (lf 756694357259911184)) (node (node (lf 105014032031895) (lf 9076870049835984470086) (lf 105014032031895) (lf 105014032031895)) (lf 5436448785) (lf 2072701) (lf 774711505823563816)) (node (lf 11879702697) (lf 16711885015) (lf 3490077) (lf 927843788759089210))) (node (node (node (lf 918820095555379338) (lf 8707538819708075819020) (lf 918820095555379338) (lf 918820095555379338)) (lf 12685107373) (lf 139104396091597) (lf 3211625)) (node (node (lf 117659959279767) (lf 8560235088593331830806) (lf 117659959279767) (lf 117659959279767)) (lf 13356277897) (lf 66528440148023) (lf 734173610880778264)) (node (lf 19730448430) (lf 1522266157846519874) (lf 14093884494345342271550) (lf 810742501865848876)) (node (lf 499765) (lf 16779010202) (lf 3260711) (lf 1144026466477916236))) (node (node (node (lf 113811198713999) (lf 8707908114877520871436) (lf 113811198713999) (lf 113811198713999)) (lf 4228309023) (lf 140203773255855) (lf 3277175)) (node (node (lf 1269787) (lf 115461874925636) (lf 1269787) (lf 1269787)) (lf 1044953874094915720) (lf 13872496542763149099064) (lf 1144003925751349272)) (node (lf 3288702989) (lf 16443449557) (lf 3350935) (lf 918829992434565166)) (node (lf 135802505322647) (lf 6376054863) (lf 3408193) (lf 1080983768276009050)))) (node (node (node (node (lf 10268844169) (lf 5534662808028219293704) (lf 10268844169) (lf 10268844169)) (lf 12416622745) (lf 1908841) (lf 3457359)) (node (node (lf 114910844559497) (lf 129751902421006) (lf 114910844559497) (lf 114910844559497)) (lf 1564861) (lf 132507057856689) (lf 3383707)) (node (node (lf 1279072875734867980) (lf 137454792163436) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 114912858267791) (lf 67627146502203) (lf 819744752982736926)) (node (lf 1450033) (lf 1108004270019068054) (lf 3293463) (lf 837769597188259894))) (node (node (node (lf 42334217674763) (lf 134149546344456) (lf 42334217674763) (lf 42334217674763)) (lf 137451705688218) (lf 16040960235) (lf 3440993)) (node (node (lf 47832447000599) (lf 130851950936086) (lf 47832447000599) (lf 47832447000599)) (lf 11953868503918561476612) (lf 1675407238955171892) (lf 819744752043212816)) (node (node (lf 104464276209814) (lf 135255500439656) (lf 104464276209814) (lf 104464276209814)) (lf 16174948559) (lf 14020088513050138345532) (lf 819747502097350696)) (node (lf 11879686289) (lf 14564368537) (lf 3440927) (lf 981891933633462330))) (node (node (node (lf 25839664226315) (lf 108861046964236) (lf 25839664226315) (lf 25839664226315)) (lf 12685058205) (lf 1135039063399415980) (lf 3375473)) (node (node (lf 10330573028832560988168) (lf 9076897045045469675542) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 14564253833) (lf 140204444672215) (lf 810737553325326360)) (node (lf 335881) (lf 1089990970819895490) (lf 140204310388927) (lf 918841537910636588)) (node (lf 16443220149) (lf 8389369947) (lf 3522861) (lf 1117005968225271886))) (node (node (node (lf 927828394321764490) (lf 82472901722126) (lf 927828394321764490) (lf 927828394321764490)) (lf 8523341855) (lf 1144046262788145326) (lf 3424633)) (node (node (lf 50029859659787) (lf 115462009143366) (lf 50029859659787) (lf 50029859659787)) (lf 44535388872717) (lf 136905775456473) (lf 783715955829489692)) (node (lf 130304812884109) (lf 65426781003847) (lf 3547567) (lf 981880387217866798)) (node (lf 135252682399894) (lf 6375989279) (lf 3522881) (lf 1117024659922944112))))))
set_option maxRecDepth 524288 in
private def p23102 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29b6130854e94d7086c2864a6994d2015a0ffc2bb13d2052a0fec1ff054207f2534c2630305299e16c82dd081d0dbe1b789c094cb0d241dd82f094c712c41b04095812a0152530c1dd099915ae2b582ba94bf110c32e4a5d84ce14ca52dc1f3018d17fe12185fe94b3084c2ff468b82be1a2a52bc59b018d17be2e185ee94ab187c2fe4a5392b20b22528c3b70a19293e0ed81cc949b07ec525c21901a5292611b896e9487038c0124a15801e262a4e1c5e903992696332848e846f08d411b496f8952110c29a85330aba15141554237846e0aaa34fc3c5016919f633e86910a79021e00782ba8093021c024469583a6073a349c1650d1700340a54689839a1a064b7814e8cdb00440a54667806619d232ec2b305e5196e13d8a148caf038c05945e18bc215d232ac12100b519460198a428c8f0ad44e3464583621a5231cc2b713850b0e15982c28c0308744d245f3842e07e215fc2ad057d0af615682bc85770ab415d42c9855e0b222f8c6010be1177e30085de8b7318042dc45c38c8a170a001c5f3000517ae2f985ea8b5f17cc2d745a18be616822c3c5f30b0d167e31c859e8b1b18e42c645858c72161221ec6670879187e333861e8c33199c30c45e18cce1782319c6810c6518de3498636805f1a7c01746358d3e18d2320c65d0cd916b632e85ac8c7f1a2c32b45838d16160a31ec6890ca910f632d843c88231944208440b8c8e102a2fec641081517ee31f840a8b1318f4205429d8bfa0a722bac5fb053900be2c4802e800715d4001456d8ada000a1a9c2b106a50d5e1588356948f0acc4ad42cb855e0b2a160c3bb0581291610e89e0936f08744d3435d856e0d721adc2b706b50d7e15b835e86c30adc1b045ff853a102c4db85fe9487048408a45f58bea0a72520c29d0c0217fa51fc13500fd0c8e19182ce947b00c40498058947704d44c44a2b8872242a0cec0351455066e0cd82a3033928e615785da946f13c426d46778cba19da163c2af058d28d621b8970930f0abc4c38156946725543024571800615c42ec4a318822000c2b88650945f04d406b4a2d8ba60552515c1350105194e3298410945306fc05142f7869a071c05242f585ea103417b4a2784ce1532512c343081d288e1a580a29443069c2464a1f898e152a50ec2530a7d286e2dd85a294330ed44de4a17887e120250ac32f00da165e205859702650b0e22d82c294270eac05e80dc9423093c020811e941f12ac15b837306bd176e2ed8154941b19a42ccc6450b31282e0d983390119280610983b101ba280427b4a098d3216de32285b68b8b129c20e457f8afe171234ac42104221a34248462d8d2a15e62bc862d06d127ae12983ed0a7a27ac2794a07841a0ec406e45a58d0216922fcc5f9053927764ee829c940b169434085948b6716cc08e4a03842613cc0708a018d0a16a632285a88c77033407a45978b7618ea2bdc57b0b2d27fe32f85bb8d3e16ea339c68b0ce527f611889688adf15bc00149fb81c603524fac2b313e927e626589f7815e13224fac379058525664ac841093e707a44c846498c921042332c57b0cc927c604885950af2169407049ef92c618324f6c1b3067212424f5c67d0d231a4c34849e98b9a182631c860893cf12ac20e45ab8afe16aa301c4110c061a243244989806a045a312c3570006189432e856e8b031a242c045db8bb6262416449e5872a0b3a4f1c035001127860de816c93bf0a7427a89dd8cfe17e2167c2b5059d0b061a182c093b700cc02c49d9821600224ebc40b0aae1a7431d49d5856e0e724e9c2891389274612c89cf85020aaa4e6c9c307a9272e15489c98542065a179c4a908390b36166832685830b0417949c7806600222fbc5f7053927160db819693870d6c1ae84b107ad26ce4d9829c93830acc16149bf877602ca4dec33d081d26ee0198054937312b427349b78afe191a33fc5790cfd16ce20585b30d2618f2321c2a302d918ae349862a8afb15f4321840a936b0a742ab89b38bea1a7634f869c93630eec05a459b8d16166a4d7c3c10a1d26b62208462935710c428849a9895a10724d3c25d03c1269612e81bd0555268e1a182c105f52686220841c933f0a0411c499d856a00224cdc0b1016e0efc07a467585660022308c2b30839163e037858f0c2117562ea858f8cea163a2f6c69f0bd92666221841c932f1564276499587fa155a4c9c6930b652646247868d853a199433385fa8c5f19d434646278d3e18ba30ec69f0c3915ce31384bf0ae619ba325c64b0821263e2eb859d8cba16724c3c987058d184e31c8612931b171c2e8498b800615c62b985708aef15dc2ed49898aee18524c3c6130c721762307c60f0d16188a2b5c6030ad615a62b48002930b004c0a745cf8aee173a1aac2b106a918864b1862092bf000c4af814e930718e4313464f88220d5432789818cba18922e9c4110ba61a2c325497f85620d5c0e8897d8c4e18e42f4497b831e055a4bcc16102a925de0f68969882225a40e8497592aa17924b9c1ed03a125c6327841092df178c2e3c6890b8d25b64b58969082125ae0ed81ce8b171a242c549698c9e179e32e85e692cb0adc4b24967812600c4040496586e20b0a4b1c6890c052586160830e92bf171c344856892bb1054209895b806200224acc64b12af1a2c307464d8c9a10424aac68b0ba5) (q (ReplayFast.packedGroup 6 0xb1a211c63f0845030e06c80c297d317640ab4be7886e28c25f2c1eb17c7057c5684be188d6054a4fec02d146110e621c89fc97bf13bc2144ab5855e2ad2562c1611589295e52b85e497bb0abc5b64bdb81260152562c1eb02a92b065608ac497b307b451c414f86ce076c0a74b2386ce2c8a0ffc16503fd2f5e012815903fd2f562088bd38c122b624bfc62312fe166c07e80c692db08c421c896c8d1f17ac3474aa5954a2b625e8c1b905552f3e1e6843b0c9d2f36147813e9797171c4b1863d15562b64228842697930e041644bc7824202ca451c8a306ce22725e2c33b061d2f0e12e8182978307845dfc25f0165180e2c285cc888f09540f0414f8026180c223814e92fb25f41a94bbd8616027402c4bbb852213a25dcc60b05792ede02b826300b12ed614781429767076c4584ad1829a2b442e54bb1852215920bfc17f02fa0aaa591cb2305792ebe0b08a3694fb0ef42854a3783e6055453e8a36975b076c53f438b87160db61b6835c9757036405a444b8896052a56ecaa5057927be15e89ef059128ce0ed8adc889328cc15e414f857e182c30385cf0c8211240a7460380260ab44b886530c0619042e784bf08a6053a540c0490ca5111e009844b088e053c54086410b952ea60b08af4974f0df40f184ef09d5224e0ed8892974b0bf45624ba382be2bd25d0c231079a25fa5cfc1bb032d15ae156856a8b670fac2d9420384da080a301c0130c052e4e0d98b92971f069c5c74049855e000a005c00b00912e3622189a8962309445884b8387622e325aac339170505ce1f68b5482e305cc154817096bb110c5ae4b4587622d1257dc43f15f52bfe21f8afe932f12b44cb4b17895a2c5a50ec3ed143917ce14485f296df0a2c5b74b9d8526158a5cdc293028526ae1e089aa9603089c58044e3876e138a59bc287166d2e662498432972f0a8c15481f8972b0f8c1814b93867202345068b82972306d40cb42038486080c2ba4b8f88d6123a5c6c21309e92e2e12281ab14812e262398564970f169406e4b85887e17122b9c1db0ae60d4a2f8c5f10d352e0e0d9848c94b30ec452c45b58b6a02425c0c3df0a320f3a5bfc4f90865277e10983b113bd16de2db829c95e710045794b7d8cfa13da5bdc5a901b92de62fd8633070d2dde2bd857496eb000c30a82c696e72dac17d4a53855e294a5b8c10902512dbe067813e96db00b40014b6b867a0b3a224c449097d2da613281b503012d9e22084a90a8614ca5b2c363016d2d8e0c2875c96c310dc3244603855a180a327c2b10c9d19b60bc866c96bf129c2764b5d8ab211e24c6c98d02951a060008681039d2d6e27c84ca96b3046c09785bb0b6117e606e85a50bf12d5e200827f02612d56129853c8b2b19fc2ca4a6f94de07422edc2ad0bb528a61e68356830f00941a58a28830b0614153818696a700945a8c3b5169f0d2c2074b4d83660ce42474b4b851e11d42b34a0584260ec406f8a05011d2d261da839a968f018413d8132968b084c2794b43879a0d52310c3530c420af25a0c4e50acd287e1308a1e8cb3182432c4b3f8b02006259ec38106a52cee149814096730d8c05a4b378a5a158a551c29115452cd6146856296670f0c05944a588f212040dd84a496630d2425145878b0e0062597c4e909da0edc28845878b0e182a596c21d01692cae1d980b496530ed45124b278516033c0a14b25837a095c1554b238c420d52590c2af0bb52c7e21382c70c26196258ec34909412c6e06382cb0b42185258cc3b3081d2c5e2ac84e6954f07ac55344e389c629aa586c44f16192c561d98359073d2c4e1cb84af06b926ae11289aa96230fb40238453023a282429f4b0f841a12dc2794b0d835a1232585c28d09ca158a584c3b5160f0f0c06a4b05824e02c2581c399059d2c061e2851095ff124c57d8afd852211e257dc49308f908fe2498460847b08f414f823e95f300a44c54af7897e0d544c1866e95eb004c15e89e993d20532579c27f0aa9180e30182be95e31a742aa4aef86b20f52576c415083214bc087853095d71a642dbc5b702352ba608e8a0b0b6b15ec2da4ae784260ec427a8ae5891e2b8e332868295c3069c234833915bf123c506808e8bb70e140f985da95bb07ac0e64adb806a28fa037c02d00dd2b6600982ba95af004c15e4ad586ce0af2569c97115a3179c0e6465580661952567c1d3159b048405b45d38ba625ea565c37306b916ce12780470b652b26097857f08152b1e15a841c958b004c15f4ac382c2054a0ffc01303fd2b063108352957f26340a94abd83c6073255dc43f083901be096806e957317a40e84ab7831e054a55ac02d13152ace30182bc95631d343a984690e712abe3c384670f012ab6348858893db27b45068a0a809300a40244aab8026052a554c5c912aa0552553c57102a92a964f782c6954711dc2b34aa18252097c05a4a9f84b204a254ec28f02812a6e25883d106bd2a661448a97843207ea2fbc2490a7a1a442fb4a9580ca023a549c1ed02a92a461428238951f0f445314a8d83de0742545c2b7138d2a2615b89e2950f0f4429a44f189e210a2542c4a91507131c2994a8186ce12fa53fc1ed039929f633b85d694f7038c05a4a798906109a52dc38314b529de1bf82c8936726cc2aa4a7588fa071c0404a7386c60f1c1aa4a7186fa0b2a537c5e70add) (ReplayFast.packedGroup 6 0x31a40a04cc784b608ea662c7c708e21dd2661c005030a095c02b81bf0305330612b8180803b00740b6445984ca11640e0818294b7001452d4cbf865e0c7265ec1b5033132ee12b81149973008c0b84cb78ea2113c3a64cb597a617a2659c49708f932c60028bda941328240b94caf800a095452d45198a321f3a656c16116f932ae07c85b691d71f143e184b50f71216e42d817911d532a602080430eb9329e6078180994b105465281848af30fbc1a883a70af217ea652c45d03820602651c01501bd32861f8832f0b11309e0028057184e016a48fc04710cd146628c891e993f1c4c2298706993b10640fe81f9051a139a422c1ed1089326e108842109e932660d9808e92ff0dc44bf4c97800e00144cc4c95826a034a649c11304b208ea648cb6b081d263e0ab898f018d174e21d85d29283076c4a0484383b6210a647c3d706c128ae5158912991b1b74500878299170b6c207497f92fe0d722c6c33d06922d72005c58d001532265f8890a990f10dc2084c8582ea26b2641c5cf0ca52fa64c58be88ae30abc2b881528c4b0ac43124c81802605324e1c98b138531fe006815f18fb31c40a64c7b86ce2bd263cc3b118ef084c2798b7b96f61a1263ac421140131ce0ac8a3898e3262c2e64c6f83c6313a303c1130471145e073837701650dd61ba840e897f182c30386090bd6190420881cf0a2e12fa34fc3bd0d3d29ae1e08a6a98db0ee41df835c98d70dcc05b4c698516035409e49b587fa06cc23389b498cf035409f4c6589d6158a631c5270ac518de2938b9c8b130f742c48637079d1b9637186e500113186131818097a30a245e84c5f837e0602391c7210e46002258fc56509cd071e1a681c695bb0a2c61e463b84c60aac0de81bf0049186e10c863a8bbf05840098aa5163e317c1638add0c1a0f8c2e3814d0496285401f8335035a0c0c30d85df02f5317e5528451163d317613d8130939f08544e74c5b8562262a15ec3d516cd03664ab8a7680371614304801b01b20af20c3c0e3030d316609480b097b30dfc5ec4abf801a057c55f814c925324a41e6892a98af0ed41cf4c53827e01f261cc243041617d260ec0e301a5071e0e380a297fb0a240dd82aa97d712a426784c9078208842874ab380260ab45594bcf88c21174132854a9757255c1644ba781c60b6c1d04ba18faa2d8c22787d0971f0ed41ae4b758242015a546c509078a03540698a6f851607ea52dc23d13d308ec1428112857727a415d497b805225ea52bc15f1471196e1ff865a942b0abc5ba497f965227022cdc331171d0316062859b039924c609080b081b3036459c45d1856a256a061c0130185148612b8238818714844848931055a2b140b085d90ba215dc553859f0b8e2ee407e814d06c6030a498c1eb0a4224245f581d09147150c29740c383a6072c06180b48bc7058461545a186c6074c05a45218026148415680ff870207ac2d0897f020603fc52b45a183d60e042b7862518a629ba2cdc1d3175514860098521055a24441c18bfd187217a454685a10206166c31183568b43296c07e8c388a43148447e8013095a16845dc836306ce243c60e81d303d607342f185c7029a057c41fc2e1105d168600982ad16da17ac2d082dd111607ac00181d101fa031c1be831f059d12f61b381db097a0d4c5d381cc8d1f004c0e686890bd205d43048ba508c5148648985210d1e13e42538231017207ac5d081d106fa17a427584e71306157c5a181f906c6085460e468f926208c41a7868f06ce07ac5d081d106fa17a41708323107e228c0168a148d1f08c43474931846224c41b3868f968618a42f581eb03a114864868913179e0d9c1b183cd046210ec48784a7183a311c0e98537039e1a3c2904bcf979e244a5adc4a716b526b62a189ac98ab150c22f45ab8b560372310c0130c4130d62548c3482d705ac1144c538b3a0404063497f870225fc1ab4c518bda08ca627c161147125f61bf897d12e531361d984ea98970dfc1a94c498b7604ca623c4a709f21322622c54308b92ff65fe898a9887070c0524c418546159a61fc34b05f52ff61c18bfc987b085c0fd4c3b8526159a5fec59f13062ff261cc38303de15bc312859d0bce031c0808a8c986f12a44d0497b8ae225ea60cc54318322d9a61ac543099d30ce0f6897a986300b444e4a15855a2852617c91308762432501c3b1140530b62f58bb897bf074c5ef84cc96470f345914c2b9552052a613c1bf178527764ee84f297fb2ff452d412d805a04b4613856e9853244c254890e984f16740634c25894e3072611c431135d30862ab8133183f15fc3544c1d89f2133260dc4f909cd2fee2758bfb09cd306629782870acd305e221890c982b0e641914c0b82c2302a609c29108ee15925eac2ad06022f52537c1eb14dd3046007856a980f004c6034c0f8616103a606c2fd15b1302e2b88ab6863f0c7c2074c098546060a603c2ad1461301604980569807065c23e4c018512065a5ffc1eb12f52416118890497fb03fc1ab4bfb851a15925fcc3d50a692fde142813e97eb18642fe4bf3918a22fc4cb88c292eb25d40e84a5794ae07425f8c43712192cf633f8b828be317c4119458d8b1a1732538c31914e126360b0898d1585183e5e4860f1679288e51180248b5716ac34d4bef8c6a0f3a5f6ca3317d725d4562458f8b1e))) (q (ReplayFast.packedGroup 6 0x13042864cfb80c2069404744b9875a12e267cc35107de2de2673c227078a03d2672c28502853266064813e98c700c451e826300ad30fe1e282270a192ece26c8552866b0cd42464b8189be294259bc28718c52b7e19c8c98920324040bc885e81bf02f406f462d8c5a14f24acc2af12b229da10dc61d043525460b081db12a1210e0f581ed1055168e0d881a90ed1142e3bc87dd08d21f8a283cce50dc1086e10d85a286b3090c12687c4860b11d40cc421b9086089c110822513e20d6436f821b0f1210341968507060a105415482a106960d2435e8797035e2cdc0cc8adf08f2107c28584df01aa1e4c05f8404966f05443b84adf85520a844e5819900ba119456f49f186960092421c15f0a0d1b7636e80170d7517fe2ff88278dc2005c1a586be8bff33940a8801706961aea1acc507060a0a841ac88270a02159c4f881510bfd0d661138359060a088405a8507104e103418280050436089c15085010d36268c2b182e313960d2c1bd807f151e319a1accb3706b217fe283821b044e0aa415085ff10861e1c34d819886b3088411380b5081a0c1420c841504360a9415084df0a16159c2b1841f05b212644d183a10736272c068813506b20d2c02e823918b214cc01c854f088a2e040e587c113da1b025c0c7ad13da1afa59bc305081a141c150818902a227c426f850b1346159a4f8c21b0bfe1eca4d1c415093211f2421c7b3054a0a840e5815103d61f1c3c384050472272c09a80d08bff0c1428385ff104f058442145ff860a141c10d82a905421a6c0cc85ff104e211e3bc81510f45209e238846708561e0234dc415093211e230ec3c1137917fe0ed88468b570d242074507844a089c36c82210e7a086c39f8305054a0aa415085a3067a1d14283834b06860d243a185ab09be1d241d585ff03961d022ffc239047614b407b851319421d2a2d5c74d0d6e1d1400284150ea611e423381990e7202040328bb28a0f089411385a3067a1d1428382210e7a086c39f830505520a8428585ab0332159c39c875308e21ce43a2800506961adc040806503da22ca2d5c5ab083e1cfc20a82a50542119416c849908fa0e843a689cb01a20d2c09a86b7047206cc5a687410cca080a2d5c41f0e8a0cb436c873f082a0a8406a874919da0fdc27e84d90ea6159c232849908fa1d344e5834b00ba1adc5a6865f0c3a0c722d1c40f0a0f088434f44fd83b6237a203c7430e9a1adc002841500b21cdc230804508a22072202c161104d100e0af816110890c16182850913790c1627e84b308320894110821b044e080415083050806101428384070e7a1d141fe83f707e21d4c3a4874b0ac62cdc29285130e82133c3a88243162a14f405c85aa880f1424182840f080613f425982210436080415084070f121e3c1fe83f10f3a1e542b18b370a4a144c3c5879b04da092429e869b14820d2c0d786bc880f0a84113821b04420c1415285a307fa101a2d1c7a303961edc0588239021a041c3ed83f50e4d101e10d822509fa0c14284840f0402089c11085070bfe101c20282a505520fc41a585a3035e27c407080390b4e06042bd808f00ba01944e58cf08bff005c2a083fd07e20d2c2d1c6bf0da61b2c0e58b370d8115061a586c48a0f001437086df0dd20ff41f886f70dde2cdc0e586e4860b089c1828c3f0dd21ac419985410dce088467385070a1210642d189a3099d168e11382210b45150611382250db2088436f821b0dc212cc2a085a3898202d22a0c6b1035e080415282a90dea09341f481450db6060c0c084450072150434b869b0af62904046827500ba272c36e4305987e339c27e85070a1212cc11282210436089c15282a90b461cfc39e87450d6e0ccc2ff81810e6e28943a18045016a13043a8830508a607b443d45ff844a168c3a28c3f0d6e0ccc28485ff144a1d0a2ffc039044a1adc110873d04361cfc67385070a1212cc0028201054a0aa415082fd00b2060c18284c10a8611643a3823b0e9a0ebc1f18741036617fa182c44505fa105422e83050ea1168e2d18c3f19ce141c28484b3000a1054110821b04020a9415482a1002e1afc35e86c5170200e451286c300b20cbc0c1844519f21304368845d060b09341f483490a820bec34b82b90c320c1267cc6bd0832133c363854308b20ebc1f1823b0d9a1b040d885ff84da17fa5c0c6bd0302051435c45a3987e339c27e85070a12001420a82250442086c1138201054a0aa405a80b106e60de426082fb05ea0d0c1a48b6b18ae117405c80d10306036c02c85a318b22dc431a80f7020e33cc5c04cf78f461e3c0e587b699eb1eac3ca81cb0f7933ce0b0883a97031d443a58b810e8130fe67385070a12088411380b506f230fa678c73919df05143aa4ced8e7e02fc3a44ceb99d61e9c05d872a99d702f405f871e99d3091c07c8b5899cf14241128227169e0092672c6d902a21b7260fc12f183e154a671c1b10be933861fd84010fe912e625c820d09e5337e1408a9699bb0e044a64cdb800a08f41418c92973f2e7c23c4cd992b20b1a5c7c419171d0db620c836c99af039c2074cd584320a340fd4cd38a4a11725c7c3bb171d334620a840f144a125422e852508f1333e10a80b4999b0ba4172840e99970c344e04a9981a62a6406b4cc9886205c22c9c42f02e10cde19b83e9011a14fc348859298d3) (q (ReplayFast.packedGroup 6 0x106427689b9043607e405c87f507f628943eb83eb16b1224e39587bb01f22142404c10d17d518b620a8419137213b410d8531050207e406983c5144a106427689b904361054298828103f202e429784d10a26330c31682a7047203dc08688931b0621443b7871516222022449c7250fae2146670827f183d18b620a89b904361064298852f0c5a35fa229c45108a62002316c41909da105429882810c5a11940cc89cf1372086c4e8852f198607e406983c5081e214456585108a17142c557847108d6200a428c00500b602e410d84d109f230740b688510682020c050485196d61194002807d065635d44578899112518b620a89b904361064298852f09da0a04661846303f2034c1e280b909a20014289862d186a0f44207823916d60a9c12a825900b62b2c288897f183a05b467781990696001403e88af065622644284cef89323592457c73919de1dc244ccd8100c201943934851915e214418088989b031ad43698c210a8130d620a89b90436106429884ed050207e406983c5186a27044fa851105c60dd261ac9b9082a106429884ed0502086c0fc80d3078a30d460d840f16d6307417a4c359372105420c853109da0a0410d81f90a5e034c1e2837b186a095412c80b6986b086c0f08d808c5b086c392875d0faa33841288c35096626ac223862c9b071c643998b110df1360611c810d016d35fe11b83d49acb344c5ae81971a030c842074cc38a42095c0868ca502fe330a61ac7d70faa09fc57986a10d4e1a442e18173025e1c1c07b8beb84b208e250bc3e907d61c4a316c7250fae1d0c3c6875d19c209fc10581a9136516d63ea875d0b6a1c1a24ec4a90a86132430e8c350c5a09742548543099208845f581c1055612741438441194e10ac50b8b30893b11042a184a90939329e14882830a613106142810f02811246198849097d712a42a184c917d614142a18441144a117260cc28103f52fae2a18beb0a86110422e8c350c5a097425484c909f6329c2548543099213ec220845d1aca150c220845d0c5a05f41a1831096f704ac1be8ceb01821b82251c7150dfe3084384449d8a6215742ad84a3081a127428744a39a02128a5b2c3b7073918b64d684410a86117c1a284a9099234042548543099226b4220845f068a18b415a82b307820bc2451c38303e61e9a316c9ad16ca228c2a18441095214c4316834f08be0d145bd84c88c5b26b4220854308be0d1425484c9186a088431688a316ce0a1c12a82ab092e103c27d8c188c5b12a4220862d06fa0d744d6854308be0d142648b650a622dee5bd83d4979b0e1447f4b7b821a103c1e280b296cb12a422089ad0a86117c1a284c9186a0884207850509f62d942ae849703be0aaa5b2cc41094518b64d684410a86117c1a2862d074a103a316c9ad0882150c22f8345095213242598513081e0edc20e87e50fe61d9412883e50c5926ee5c183b116f5205e2708b349023270419e8374901f00c40498c528d2706dc144819883e304844dd41e78a860c4a0b1c00d02c60e045e48a390c1a07c40f385810b8e18f400c8693029a109c0d58a0b04962dda2c5c07f179a020215fc2b7095e2aea025c58b12c6012c15f811916c92036408880d07ca0f9c407480d902220341f6881690230f8c1f483eb102135f611a85309af713041bd44c384c2130a6bcc69f081d35de22b830e9aeb1e743c7871d18421dc26b9ccf1028a1c643b78761184309ec6104d71838a05ba252c415094a128254ac1a3002e2a5253ec4c114f935be1e282270a1d35b60af8cf29ad7063c43e484182be05844204af184e62bc461c445588aa1532261c22109860782504c27f0aa50476504811c9ad310341ce4d67868a103a6b2c307081d358e0b08ad0914712a422088a2872712bc1c9435b86e20d6a6b0c3430625357e19e834b00fd357625384f909d6356e1c8840e9ab312c44bf4d57826a355607180d09aa72dac6a8cb09081d353e0ac8ad09a9b0a8c0b74d4b88862d7424081bb18013526140828b0221029617b80a5145f0d1c2304095806202520cec19d14e228ba4ccc4b1056e26626a3c3cd120d351620683269a8704ac1be80d687270e4c6a0c35d16d634fe1dd840e9a7b081c05f80dc9a7703ec08d45b583560fb42da49cf84aa273a69cc525137134de19d840e9a6b0f042864d3385c6103a062c59d0bce0312626c3bd1899298614f82a7032d1426254850906ee29824e4c1b7139205b2698c21503f60a7c0f04d1b9a36054a169c2d3081d180e30180189a5f086c0fa84ea9a5b038c69642fb983a034c07382fa9a5b31a460e4d2b81c6349a694c1ed14ad349e012834b05e12f065e080b4955305840f68aa91901349615382a903c10aee0af82ba9a4705846404d219a4223541ca89329a430e4c1cb88ca9a3f0dcc54d4d1d954202ca68dc0650031346604b807e9a2f0a4c09f4cff87f233fa5d9c3f91765345606481429423071410b82aa8b6b284402085b49a271564221847a8bef09c42fb4d1180ea2e6a610c40100da11c46104d0f844605b208ec3ed04a60472686c27707fe04ca5b4c2910ac52d5e22e8b6908c127fe5ab89ff1699342e1da840e9a130a045924adf969a283456f4a3f800e28fa565c4ab1595341e0e2842f1661341626085109a0713fc2074d018a0a103a098c271026133fe269855299fb) (ReplayFast.packedGroup 6 0x33c207ec0b902921ab43c58757048a17bc07e81cd0bce30740b6873d028e15ba0a4c0b90572075c3ad86ab0bde03f40a48737058730740b6414983462bc40a4846d14610ae60ea824b03420ae42fa818f189105ee3b7879d183a05b40a28752814b034c18b80b919c2106420a89d10e2a02a442882430bde03dc0948c1d015600e40b684cd0a9e11144da82c3100606840bd85dd0d3a16ec0998b4700ba063c0528af30da50b0e22c82c308660bd24dac78709a61e0a2f7c12f0bde08ca38ac9d1000a04444da80f90e2a134c38849d18f8e134c3e149b591ca0dfc474469f95961a7a47fcc510be91a7e00f862d03fa2a6417f88ff09a61e1c069821918321f1c20c835d082a14c46368cfd03f60a8c13580890a2634c460e885102da02ac12187530d3e1c5247fc01f08320d7431681fd01a6086420a8c190a6231b467e81fb054609ac54c82ff0112144c3e18783159634c460e885102da02ac121874f0e221a7e0d18c3901f23142316c2ff0112007c06b87e30e6a086c47f83bd0a1a1a7c4d58acb0c5926ae1bf8383116d23fe20c835d0c5a0dfc1c1869f116d18b645d838516f618b447f489987062f32428c79d09a61e62401c76f09a61daa3f1c4d309ae1eca39ac80709b21eba34fc3c1192114ae07380d289770014041807d0682103a1fcc0051abd0dae1a6847886ab0ac462d8410862f0f0c64842ff803e244215cc1d503ae26ca044c01f0e6a022439581fd0e3e136408fc1eb1185022604487290e6a1cac1fc801f0832105428980b91532035c069871b03c608641df827d183214c429a8cfd078e1cc426983a919fe1a8c33f8633070e0d5431485eb039a08340ed84f281131cd4395801f083210541b1835d023e022429a872d06a20ae40fe8a4b18310ae639580d70e3e13640f588d8823f1cd4395801f0832105428985310e66047c10d8c1901ae1c7c13c84d917661a8435186910b4a0ae425984bb088e1c7215ccc190e3e1ccc1d3836308320ae426781730df202a469e86d6823f1ccc1b1872b0832132439884b509a6047c15c8cdf01ad0ae60fe88df04e707ac38f411f81a61b5c0fe8ceb11bd022639583a70e6a0fe400f80050a2614ac391827301121cc42698cff0d421a8c35389930c5619fc2d284b90e3a047c06986d703fa33ac10980dc823f098410f80a903c21be42598543048e0f9c2be811f06d60cb401c82ff05720c5c39240898e6a1cac00f821b09861c7404484d90e3e07f40fd80d3053e0a8c61f854303061c64071821b02da051438b408989861c74002852b0e4602240e5871e8c5b35bc1708ce68113144c39a872b07f20014295872304e6154c35286650d4e130c38e821b074e007c0fe81fb01722a64069829f05461c6c61f83c50a8618b40c18727011235cc38b462d9a6e103c392832d07c615f2215c0ab01a50a761d383db19f104c6261869e8237130c6bc401f803e18744dc405388b6014c0c2401f937218b4261821b083213b426884150a26007c29a825b050208e40fc80f70172034c1e2840f0262046c6ba8ce110a21e1c13d812f0b760a743a9842b08b235ca215c20b0f0e09ec0eb8802853b0a04155819f1a121dbc12589aa82370a04155872d0e561cd4393871d07de1c6c08d827d0e2e342450881c30e321cbc35a824b03aa26d2098c00517a22ff403f8b5d0335046e3938735065a067c38d827d0aa61a942bd834b0d6a01940af808e803f26e431684c3083213b426880050a2614ac08d826b053e0a8c0fb82890106007c391872b0e6a1c9c38e871b07f2154c23886a50cca022438b81a315e1022610d816f083e10b42cd872e803f086c00f843102dd007e67084150902130c21587f50f8e1f8c3ce87530f0e090c10581a300da30e414e85bb0b3204c409980f701f202f438a86f70252339c01c80150112007c369442b94121a7421584a3113126ae0ea85f491331dc439c89d1036206a43c084590ea9128e0368471112110ae3db878f0e8a1de40d18c38823718b429589b90986086c20c84ed09a2144c0fc80b9023610ac6708899135609fc50486a70d3a170c099805d1a96066c2518d7504ce0aac0cf89d118421edc61c874493a31dd461c8738935713443e3879d0e2a1d4c138824304ce082c401845917fa35ca401c7e316ba200c67185bb02660174036819b0f0d2266215862d1372086c20c84ed000a144c44c87e30e2a099c1558a11036e2d742858787010622be03688909133338420c84ed043607e405c84d104fe282435286a70cca170c099805d13a6128c13382ab142230740cf81c30a1605c420f84f90a9e111424586cd00c61f72215c9b90c5a130c10d841909da134400285130e461cac39a86f90e4e1c7413983f904ce154c155869d08561c5c50881b703862d74041850b0e361ad4449c065112110ae0cf82731871046e20c84ed1372086c0fc80d3017218b429584c309a2001428981191132224c1fc811b115e1c8c13985530d3a10ac05b48af89a2144c13f8a0901f21a9c3db85c3184204cc3ba805d1a96066a215c3c50436130468280ad135610ac38e87170e5e06c461c411b8a26134405c889307f20b3c00288510e46091c13985530d42264c60e811b07d60f9c39282c10e512266316841909da26e410d81f901a60f1444c8734881310245ac48998a561f1c07c8271048e)))) (q (q (ReplayFast.packedGroup 6 0xf24587879101561c041298d3a87930f7c3f48799049a02ac69d8710852b1cc438e83a9049a2c3c25b867c848f0a342898527067a0d0c2828349052a001408b832d0696091c1d487f90e621f0c3c187df0ffe040423588f0848f00140418117048e1cb43ed86cb00c6222a123c0050106091c393872f0d6a1c6c1aec46b1125091e12387b70f92040413883dd1591091e12387750eee04042c4424784f601b42cb888907922272097c40d065a106420a85330ff6201405283a909960d0c39987d507ba33e43f5837b102214143f0865b0f09046600f80d7051a034c10c81fb09c209240448051000a144c292852d048e0d74204812f023204441ea4409881a2892097c40901ae034c10c832d025e1ccc3f58713100a1f541fd83e302f617ec3cd867f097104be204812f067a0a52097c0d701a6086405c832d025e03dc1ea412f883213240028415025e05ec4d3811108c6016c42d86fc88130ea41d387e8852b0fec1fb8726825f102420585fb0afa15fc33f8699025e1cc4587871c825f04bc14a827111d614f2204c3e507d21f2a1aec00507aa02ac0884247803e14b429280d7051a034c10c81fb09c202e4124808900a20d3c589824706ba10ac37c871307f61c441c386270cf62c3c056870086bb0ea40558710848f02e4196835d048e10941fd80f904e204bc2df863308120e1a212c32d0e621ccc1d483ed16f20fdc19e872686bb1c843e187c507f60ea41f68b788493007c268824901ae3354069424989a202245b58051003e10640fe8249151e298c1ae852d084a0d4c1c280ab03de1c7c3cf870301f22392212c4d103da07f4002871f084a1e8c55183410ee61afc03e852b80c221f2212c71f07f221f40368424849313440fe808916d60144124846d935622ea212c0630ee61afc14884058372065a124c08916d601444518bcc8113022406fc3c3081d0226212801f0112037c202841f00a20d4c06b851308da14ac292852d081e0e941dd82e705de14e437087af0f4a1ec43cf821304920f9425a8b7c8a7310642648539108616f42ee87e90fd6135c0af84b718f623222eec53906ce07b446445bd83da237a295c05101120d4c06f840501ae11b446181ed0a561eaa29cc1ed11b114ae20783bb0f4a0d4446842bb80260aea282c0050a09109606f8425081d14160cc819b037201fa212c21b077a14145e044058832340c27540df8112106406f821b080a103c27d8c4d1781101610d89ae81bf0144044835301ae1064275840501be05c439f874f09ae230a06fc419011213ac028835301ae230c00a840508320224275805106a6007c0f6871f0dc21ebc39f83fb0756084c06f802114361092236c36d081d109638f80050d7e2d1c3b98291154606dc03f8196880b022402880d706a6100c20c84eb02c2236c21282df171e101446644258806056420c8c911a4e23344bf840586fe235a201c15f08090d4e5bd8ceb0dad02260448317842a086417fc9b1081d022600f828d05fe07e2028c05101120bfe295840e8113007c02880d7051a034c10c81fb09c2156404482c3062e0c1417f816c862f05c46b68748860b0d2421942ff854e1df43958005082a28440e181bd0fde1b2403e8765068601843e6846100b21144022884e84d7001417f4089983a014600f805104d6156c0fc87a703d6022217fc09700f90b0e0028d5f0335022620c826b00a2007c2ad81f909d61e9c04487bb0e56144c0e5879309861fcc17f80f90e16079416142ff883209ac028801f0ab607e427580890f761e9c0e5879309861fcc39580050a2622d40f281110587097c0f082ab015e12cc0cf87e507ca17da135c1fd0f4e09ac15cc1ed118509ae0fe814682f7106412f89f703c1014639580890f7609c400f841905420aa4152820104361fc40bd86ed04d61e4c10a821d0f4e33ac275874905860ae4123824504921c2c3b287f30302014422c80250866100a161c1a303621df418287ee85730ec42fc426b82f61bb410d87f105520a8439580890f7609c400f824304d607f410b84d10ab21d240cc877d0346277c20f842116621fba135c0890f76072c3d3417b81121eec10c821f02931e9c0e58792814b001412a80a90c0d0226044801f050e14b43f685270fe60f7c28980a502921fc40f587a7172e07e410b89cf040208643a487930dda09341d88cac8293086c0fc8146814b022400f85270fe602940a3c1eb0f4d03f6176840e814b07f45cb84e1139e1fc425b879281131cac00f82870a5a1fb405283f50a4e1fcc1ef841906c208ac0028513117622d408980fd0966022207ec7f30d5e106446080fd0f4e07f427089f881fb230420c81e304ee07b409788c317e616f427584f90d2213bc45e853902c212145b0863d0849029607b80fb04720964385408983b625ac3c985e9088e260c10d8353096a1fc200fc089014a1fd413f82ff19c2007c20c841503da1e9c0fe80d304323064298814701fa1e4a0a3c21918321eec0fe80b91a6202a4263870b0fca0f9c67440fd803e029417f81ed0f4e07f4069821903f60a8c14f8415083230642988a990efa02243fa827f19c2144c0a481db08b2060c3f7847b0a8611a449040a585fe0224670801f0832105428981ed0c5a07f454c80d3043230640fd853104d60a7c151869f014a30fc2618543030605ec07e87710586) (q (ReplayFast.packedGroup 6 0x12642bf89db037204240838a491876126413484b3052615fc0fd832d04d62e6c06a80a90156165c29cc53d0a7216c602288608b2f1afc35e857983961b0229cc5390ec914f63d087b503961e3229cc7670eba1d8c1ee85788373007c61d808904d212cc149853903710c2e24c8433036e0a6619e89a284d3126420684150a1a10cc052833d036e11f20dcc00500b6126420a8461151e03dc00f857f083e11945b5832d0a2604bc29581b904d21c1c35986fd193e0c2a134c11d02e632a434b89a50d9906e607b840d0a26067c14b8299055608dc052826903721434262880d0be214f22bfc415068210b4039847c8a73001431b8525022914ae20a846110021b443ea85390ed90c2e48080450a55014638180510f6106e63e287b50e0a2c443ad40898692007c14981fb01122e6c06a8b3b151e03dc206850f18762dac196851303720c2c3ff83a90afe2a8c5c887dd0ed20fdc1a187d1194216cc3fb81090e1d15fe20a8408861710b4206850f082a0c2c2048b9106861dac36784150fa6276c2308539808a1144480852b90f60dfc43a442d882a0d04202847c861707ec1858421085a135c20a833d068611f40cb8b91036e1cdc4ed84610d6e1d0c022845110f510b665c873e861707ec232841506161afc5a686630cfe10241d4819714c22e440db87590e7e084427b84b303c205143c4430b89ae24620dcc01f173603543d387f103721d240718170837308243f78465065a105421081b1091e102433086910cd6007c59d8293032e2e440dc87650d920c2c3dd83c984da2e2a185c01f0a26149c08387f30e16113c50e4089881a143c044801f052607ec61d846500ba0c84135816f055609041618b4b00e60f2418587f10e921fbc29686c8861710b418587ff0a561b3a18ec61f063914ae0b0852a86170cb429c830b0a5a1f7229cc2110d7e1b3421081b113e50c2e1a1830b0a5a1f42185c3f707520cb4289842b0a7214941ea834f0afe135c3d6830b0f6115fe1d48b79070e0fa431388010cf6326a29cc7f70a5b1084295c15f15bd10b619685130e9e1d143a683a907ee0d0c3a1830b0ea210ac292874a885732fc1ee8a5487930174206850f16d6007c547813508560f2415c873e8793100c1e4834311860ae40918c630f420dfc35f870300862152215c7f10e921fbc36484030842102e00a8ade85870c84002841501020d3423e426b864200141354089803e30ec1498b6b000a02e409f8b9b064202240a382ab04d7064c04c8080828f007c547829303f60a9c0b7814704932444451838503da24d40b0873e81130c8400f80b9027e07ec232840d0a26107c24c89a300e6064c15580a50a1a12cc524854502120224097c7ef0d921fcc5a6870b0cc21a440b940a5893210cc176816c811302e412082370932107c232840d003e001420a85130a1a12cc524854502120d0c176845d00ae339c0c28269098a2034044853d0d2e19940f587ad169a1afa044c7b1017e1bd2028c17307da2baa00fc0510112103412480a5025e086c00f81fd0a1e230c1a982ed19cd030600281b702da34640cb401f814a02245b5801f0ab61564060826b0586102c212c1b70331102e08c832a86170fa42268aad0a7d0b0e282811905861c9c3bc830b0a561b12185c0850a810b0e282811910fe0d2c139c4250e36019435a426b81120294097801f0ab21384060834906160b0c135840b067a0bb41398247108e10940b08880884b01b403186ba88170d2c04443c982c22332185cce7069600146af833d033609cc1858507104a005c36e86c508d61b32185c15f105109ce0cd87170d6e1d343a2873908d6018c44142538436094a060c01f025e13842ac80a5011201441a98ce70586008c0604253885a35c2060c01504a60d2412380c10ee61eb41a5833d0d7e1e8c030846b02c22b7a123c3c90e3d04be052808900a2007c20c8247025e156c27581f9042e086418289f104e602f46b6871684e727c41828d6d0db104be0978247014a0924044840d00a2007c0fe835304e60a56111802301e909ce0fe825306160a5413943c982a21c6a14ac015060a03043d783a9052a0f243b982910336065c551846508ea06e43d187ad0d7e10840318ade879300540c483c90482102c2b382a316621eb42108918881710542ae82ab0936102619e847c8793068c13d8211065a15d4520857b0d0e33ec64d86bf069a1eb214ac2a105520a9410f89cb0ace1e2414a8772861707f4129840d01ea0a8415482a5043e272c2b3827301821dcc3d78789052b09ec14a81450eb10a5619684150302060c222830b092a11743d685270c8a090c3cf412f814a0924044801f02320a440978b171221094e39f80c10e2d091e04480051abe02941248089003e091c148819b032e2c5c23b81b70372221418288db02c21c5c3a280630d6d091e052824911860294044801f0832156c2ac84eb03f2085c10c830513e2100c39c8d6b117d04be20c856703322e5c2754119800a01f41a08082814b0924044832d00a2007c20c84150a2602e406b80d3051a08640fd855909c204641b082470a6604bc05282530e5a1fe43ca83fb07522c3c10684b70d0a27ac2be870d07ca02ac3f34253865a00141f783df052a094c1d483a70792357c1a585b103361b3c2dd8b470f05094e1ef83ef081617ec67c85b90cfe) (ReplayFast.packedGroup 6 0x1afa2fdc3f1012214f42c883dd17dd17de3c9878d0f220e9c650402396d602242ac83490b52106427580990656007c149819b0436099c15585f70386008a2fbc21b0526099c15585dd8696072229cc73f0e82080c39e40998832022427585a90a4a0d8410d801f05c615642ee81350986103405a80f5013212cc2fb42e38436103468282e31af5026620c808909d6086c00f82930b52099c15580990ab217740908135081a03d405585390bef0bb428845398832022427585a90986149c2cb8525093a061419683430a71177620c84eb04360a4c13382ab0132001409485dd197a17be19e80808bbb026400285b9868601622d4c419003e0a4c20a85a907be319c2dc8beb0a6516e620d80ab13990f7e20c841502120f7a27bc4310d85114e22984f68b6b057c40e44319952011c35c4023843600142188cc902de008c0db80d5029116a61a48005082a0d2c1a1845d00ae14fe2bf853f0afb105422e81850afa16c437e457d882a11740c2857c8aff105422e800500ae061436187070afb32a4430453f830a1b3436886b30d72113448f453b8b6a1b0a00ec1c3003914ae04881b3034a1e02204c4191a5d0fa60dd819887930a4c00282a903ea06640a4c081173502261a4801f052630ec04482a9082a052402e84088293022410d81490ffe0f2415282a9003e30ec23283e90ed6060c0c08445093300e45c943e98112086c0a487ff0792007c61d846504a20d0c3e94251808a11445c941498792022400f8293187606ac15282a9081a0cb400284990cd219942cc825105fa14ec02e83210afe05241d48a8f14c63344292818300b204a450b85a8829302241e484990cd21664128853b00ba15fc00f8c3b05860c8417e8665052606ac0a482a5055211945b5832d000a14fc1f4803900b2282c0ba87dd0afa0fdc21543e985fa10545ab81810a9e14ac1f485a98bfa0fdc3b087dd008a282a2bfc2a505521fbc5058039008a06043b2453f87520ec41d687ef0dda1f9450580390086011405581810df914ee00f82931876022415484150813065c20440e581ca333c06a425189320f24044801f18760a941548465082a09441a1875d0fa2060c0c0844508ba00e431b8525172601743288b3a84a31984348801f052630ec0d5814901120a94289834304a10f7e083853284a305d400284150fa20164230854f0faa113c1288a1d0a7e1c1c1ef8b710f9d12661e4801f052630ec0d5814901120a94154846509321fbc5aa84450306153c1a1876508a61f3224cc3c9003e0a4c61d81ab0292022415282a908ca10341d484990a7615fc0c18181088a303c5aa87d08aff0d0c3ae453b854a1194196853b16aa2c34222854f06861f5229dc3430fa112661e48089003e0a4c61d81ab02920a941548465093214ec17e82a5055215f45aa844d088a060c2a7876c8afb0a9415484150ed21fdc66981828a770bf4002841502ea011402c84610a9e114c433449985fa0cb400283ef07ba17f430c849902ea01642d84499893211140c1854f09ef1da4226876c89330f741968b550ed2060401c83028793022410d801f052630ec0d58149054a0aa4232840d065a105428986c90d9a1b3c1d483c90d72060c0c08445181e117436185250d960fbc1ee84990cd2288435d89cb1546150402e842a8933086c36783a9065a15f21e4c21b0d9e1b341528465065a10540ba83c90da2153c1a184608793113c1288b0d0cc21a4429d8a1d096e12d435986bd015e1b1a0d5c34d0afd05261a484b30112086c10082a50552007c61d8465065a12642a1818302921b2436686cf0d720ea40d681ab08421adc10b82230d7e035435880bf817e0ae20d5cae509ed052604484990a86149400f8637043612cc1008c3b08ca06ac20f8433042e088c10e85f7079205243dd43c9875213dc34186850cca16a45a687ad1a7a1bc20d5c089054a0aa40c1821b003e30ec23282930bba06ac10a821f043a03544f88b9b00ba06e20d5c51308ca0a9415481830bba086c100801f0b7217dc1d485ef07921eb43e087690f2e135c121826d035627721e4c5dd0402086c2fb83a90bf6135c27986830d0e19945aa86070eae0f243c546078366181c3ad824304da2902303c1cb08a20d0c3da45fb8f561cfc1118c6701ee0cf41a18cf70bf332843d045f78f5e1f0c0e587988bdf17bc2f8c7ad0f82072c3cb45b9854a0aa40c182170b72085c15282a90306086c10084650be217bc3cc81450ed517be1d484210bde13da2f8c21b0e9e1d2c1d483ef08ca0cb420a833d08fa1d144e5834300ba10ac3a145ef95c62d322eec32d0fde1eec3b281b3048a17743c981cb0f4e085c0a287488bbb086c3f88201042a08743d3874904da16f621089908933022410d841903ba132a0dcc0d502e61d3c39f86d909ae02fc4614173880607ac3d7852d0f5904be06a86c90d7e1adc35880bf0805022600f8c3b08ca0a4c5b58419000a144c0fd8089083e12642bf8269096606e459d8c6704d60aac05282410a8a0d0c21881df1596133c1ea80ab12de015c09785210a5605cc36186b30d72011c43041738b722d3433086910a7605cc22687068b731d343b481450f2d0a66359811d0da106e61a1801f187602241348293093215fc002841503720a64155854504c6117402b8184853306d414c41b9803e30ec04482690526))) (q (ReplayFast.packedGroup 6 0xbd400a84f70de61b6421086f0825f0ddc20740f18046103c00f848501e226e41e283bd016503c600f84850046103c0538419082a29bc583814319ca0a7c29883c3016603c426381e081e3022400f40a7814e008c078840e814f029c00f82a118ce08542fc40a7804634fc2fc821501aa106410d84eb0c3203dc1b682a90542008c00f85130166121408483df0242159c5cd840f08ca2e6402e832303720c444e082e908ae029c0b9812f0dda18b43f7801715bd0c4620c84eb0372103c1d280d517360bd4188802500e6344428446438dd61d1c00b86c68c6f24c40c0463387be02c230cc21d0bf3008c17f45098a0e14243f687d919421f32284c847017e17e43d541b981aa06e21b6c619054a008c00f8419082a14242a783df1522103c29982b986da0f520dcc6d90e7e33b415c417381aa2e6c02e8465086606e4688802502e604ba0dcc05d08ca10642758433082a11f40398025037204ba316c7f108421fba284c0230a12103a313c6f10db6113c37a445188a21d0a30fc2150161010600280550eae1c0439e87970f361af4020844f0b691866011841b937e103a011c3490045043e20c84150a620a1408740238696008a044c4850161008e00f80230112109410d840d0832106c20f850f09da0a2c30c833d021d186600f8023081a022410d841b083e106428784ed051607e406484c31a0a02d2087c419000a1054298852f021e310454880810c0f0a9c0cc45ef882a134c62a8419082a116c298852f050a043c290441b8686106a2c4c419082a2c940de853104ca0aaa286c29f1811106e00f80230112086c2068419083613b428684d30b1216e40c2843190c2026604c84310eb916e620c8415090a04a42a282590a611626002805900ae098c2428183054606d42f7814088370cf420d44d3882a311220dc01f00460224212828b083632f410d81f90192001420a80810282121402b818508ba130c05844c18e121b1402187c8890b106420a8109020e14d220dc0890436007c14581f90046109420d8419000a1054230833d090a020409a8199054e267c29885350a9e13044e64485867a008c212819b0a161214176893c890b007c145814100460224212819b043607e40648419082a33240e482ab046e14c426182670161109620a84248113008c20a8089084b0cf423c40898046007c20c84e701120eac195834b12460cf4285828f197a0b942198343127e1054230800500b2247424286cd0fa216c43b443c98fbe10843ee43ab85162a5a195c32b0e6a1fc2044c34b0832008c273801f082a022456e80d507920bb419e847905ca0eac0a182a11a990f2620a833d08f20b941d581430542190a195c7e30fea13543d342e5851e1092044c4190046139c20a89f1067a11e417280890ea61d343a4874509a6119c4a1408993e210cc04486cd0de205842c44089804627c419e82e5082a11e4219841909ce10841e485890dee022419586e88b13005c41943c98da61b242a084d30657119c4a942e5882a11e421988070ffe1d3c3ef84671081022637686f709a61bca011c01f000a0a4c04484d10ab20d2401184e105ca0cac68b8b3b193202e42c483c906320d2c0408199197a0a9c2dc81288b53084c4dd45898d260d2c1d543c9800a16242f7807b0c0d0eae00285ee865702240118559003e0a4c195813503f20eac2c4833d0791162604283410a810eae18c834b07910d762108ae686570b9400f83df04ce042407b83490112008c270855909a20a4c5b5832d0a26066c5cd8d15065602e420482ab06ba06fc02981bd0c0e17f41d586ed0b521bca1d5c6190fe21f4c3fc83ab07ee162230cc20f076226ec06e84210b4e1b343c0857b1529181e3ef86e90fba1d141088421137517f63a786d90e861d2c2eec3b119410d76172801f07be099c14980891736102415580231a2a041c0848a8f01ee13841a4855909a2103420a85130bba11845b3830706b917765b5832b0336153c25983430bba17de2be841f02e2005427b86ed0de61ba42d4c6ef0b521b9a27bca030fe21f7c27b87d28afb02e42be87d314021b9a2bec57d0dda1bcc37486ef0b530ea4650457d94021fc43ef84f78ff20eac65042e58112008c27083490ab2007c0028415069613dc1728343060a0bb410b8693067a27840408461167614fc2bcc0050af90b9627b834b069202242ac801f0526001420a857905ca32f40c2830708ba1494293833d022a020459d42e58af213dc1a580230692022400f834305c915f6292852702290b962ac8293000a1054230833d05ca0f242be819901022cec11b81150a4a14fa2bec171082a11844e082a70afa0de42a7457f802e2812228c74d08a21cda2bec41508c215fc22984310afa16d435b457989ee0d2c04480230692156400f829316d61034002833d06860bd41e481f9019227c4349816f010206f459d8a8f06ba02c420a846103a602cc1b184c70afe114c2188877175221ba218c09908621bf227bc34b000a0d0c02b44b7896e04721aec37b1781008e2d48525004610641b0808909d6130c171c2e3016d026604c804109ed026635980450e0d008e2d4852508320d8404484eb0986149c10d83490ab2007c1498b6b0a26099c155809903362cec19580f719ea17c401181bf05c633dc02985f70af214f4650835d0efa0e9c3bd45798af2) (q (ReplayFast.packedGroup 6 0x2864151814300a2016401180a70a7a165c2d88757017f1d6c0e58758814f010415482a3027e041c4cd4041803e0ed4207834306920cb450c837d0832001420a8513014e0e841cf82db05b205c405f80810b160a3c04a80f707a211e40788b37046a041c11b845d00ae086c0c1809903ce132c020824508a6215c43d88790b6a28dc43b42458fa61c1c25b87d483cf026410d800500ae105422e8171043e06b42da862708a614ec00b86c2835b17f43a2411d8dea047436a40f1803e0e7c54d83d102e2008c20c8005082a14cc08a8a7d025e0aac05580af045102fe20c8415027a2e6c6728a86814f007c1da840f1432008c20c8005082a163404a8081027a2e6c672848515da13a429a84c307a20b8a04ac28f0331008e00f8b6f019e07f42728485051607e410c861e803f008c20780f1035a0eec00f40478472096412a80b0803f007c14980470832029c011840f012a02fc09884eb1932134405c83a5178212cc264852518ee058e3fc87e907b61fc41f7835102c506b600f8293008e10640538023081e025405f813109d6326426880b9074a1bb41dd8bc10dd612cc26485250dde0fbc1a883db02c70e1c1b4862b0c6104c614983c509c2319a078c01f014e008c2078095017e106427689b901920ef40b140bf94de2c1a04ac01f008e345c20c841517ee14d401182b9081d014e3d1877308e21eca023c023081e007c0788485052606b409a80470ace0f0405f4047803e03c41ef8023081e04c400f80f1090a029c0d68135064602541ef8109008e03dc011851300a6150c090818480a711641498263055606f421981f900a6103c2a7817f10220f0c18841ad803e03c42428293008e008c20780a7173635141948d530ab207ea078c0f10046103c0d680a7012a0ddc4d380b0837f1054124847a835b02cc078c02301bd025604a8023081e0eec59940bf814e10644dc855b03f213aa04ac023081e0f0c00f84850526029c0238023012a2e6c06a81fb0ab20ca204ac023081e0eec1e0801f090a0a4c053812f0556067c0838109008e03dc20c8513026a01d403d81f909d6159c23984a1012a084c07880bf0eca1eec0a3c24504da23fa078c7a70eb21e7c3b987ad0f561afc3d2824504de0fbc1ed833914b1025620c84eb06da1b82023c023081e029c00f80f10272011c1e283bd012a051c15581b90ace058e27d8bc0828f008c2078047077a0f1400f80b3025f099c1ef40958046103c02383bd078a007c24280b280a300140df81b50101011e00f80f10272029c09a81f901ee008c20783a50a2601440a38163090a06b4155809515da079c023870b0fea1f643b2812f0f9906b620c84150a8a35f20b1c0510832007c0788139014e04d40fc84eb0046103c2b381b9055615141dd84c8828f014420c801f01e204e4053813503f213ac0a3856703720aac132825d0995051e0288419003e03c409c80a7026a07e4275805d059e2a3c0028415065616241248479086617bc65e81850102142c01c8093126e23744a6895302c62122028c419003e03c409c80a7026a07e427582cf151e1054028832b028e269c0d6824908f232f4285893719ba2372124c419082a11640e082370a6106b620c84eb06561e9c3c981eb09f9051e00f80f10272029c09a81f900a20cac2428023081e0e9428981470fe21e9c38587f50fb21d94104827907fa093c2a986a30d5219fc52084f5033e06b420f8249094a1fba0a3c0f1003e014424280a70272051c1248d250046103c1e180b08493106420a82370556151c2984147803e0144242841901e204e4053813503f213ac1678a8f01ee008c2078513008e0c3c1898095196205b4173824908d9011e20c84eb06560e94002805b028e0fb404c807305d21dac38880470fa50ba6002805b07da0e9410482e90ec21bf43aa875d0ede0ff413a8471065e0fac4eb42e985d20f0c05f86d485d3093c02387c90eee1f5c1fe827508e206844d941478f461ecc38187590f4204be1fe832f0b65014620c801f01e204e4053813503f213ac07b8023000a10542898567025e0f7c0dc82ab04820ba412e814708fa117c03980550626026427b80510f5d13de0f683ed83d621620a3c2e9003e03c409c80a7083204d40fc84eb0ace06e4155825d048208dc09783df01ee2d2c25081470f4e1c2c3f987bb0efa1d9410483ed04da06842db4147951e0b3c00f80f1026a04e405381f9083213ac2b381b905d20aac12e84a1025e09041ef80f70046144c2368147092607ac028c7030f621d640288b11096a1e844b087a488db106427582cf08da230a250c41909d61ebc1b6c1ed023d0ba6078801f02721064053813503f213ac2b3812f07be008c20782e9077e02da174c0f1003e04e420c80a7026a07e42758567025e18ca0dcc005082a064c53a412f882a15e413382ab0a9e064c65940f18046103c00f80f11736039c00f80f117360a4c01180a701aa07ec2ac812f03720db420f82e888af201408e871086db008c20784a106ee1272174c01f01e22e6c06a80a7052607ec27085130046156409781b9096603dc2078419077612742648b1d1a720b9c6bb857c837305cc207412f814e008c207812f02e70eec5e0412f803e03c45cd80d5014e0a4c0fd84e109a20b3c07b80230832144c259812f099234e4293865103ce27042fb857d0866) (ReplayFast.packedGroup 6 0x92435a86bb0d9a1af4138818f048909260118273003e09240308a190ef10926011801f0e3a02c40e5861b0e3d091610582430d1a12320dfc7210d8201843ba41ad82be2082021c7170d6e1ce43a1874d0e7a1d0437d8061048603e41f5804315d103ee2068023000a01f400f8a1905da144407d87170d6e1d143a086fb00c603e444440fb882a11f4002802300fa007c0d685250ace139412385f119ea06fc07d823784e6063c3bc40fb81f60f24260884c81f711ac44480fb0dfd06fe20a847d000a01f411b41ad882a007c20c8535025f2bbc05b410f865a0614269841508ba09940c08d25037a0aa40118b57000a037403e801f0a26043c0df8a190a1604bc0d682ed046f0774114c27302c222aa0eec9510f1d06b650c800500fa210418284e302fa09cc423417d82be208a097c50b0e2e1d1439c875308022bcc036831d0d49047620680e305b60e72087c023000a149c292811681e3286400f40dd84ca317a057cb2d16a5008e00f83b5169e008a045c4df074102260f6885280a31b6463c874e808f076c63d4041803e10542a1849d135a117c1d98d668047008c00f80470082032c05840238116014420c8415004604a454f8a5c8047007c02080cb008e014404583b5081e0d2404480b9082a28641a180230a2603dc09b8135025e041c1ef80af030a153c259859701ba11f40cb81b7046a14f42d8824881bb066c08e8cf50a7a33dc65083b10dc21b7c0e586e2815f1054289846116ae060415481bd0c760c140d685ff19e5022e0288047003e010406580b102122bbc5504051808e007c02080cb082a00141da840f0686106402b805904c601442428a91016a2bbc29a4051800a007c1da840f06860164028817d0692105422e844500ae098c01c8089008e0104065832d1432008c28982930a4e149415582290116050402e808105ca119405780dd17261ffc37887dd01b61f4206ec6cf0d621b1436180db87620fc421540af8d962e4c3fb408b81ee022c67a40a7834e06cc35d408b8a7a33dc1ee83f101160c0a028c005003e0ed4207834300b2015c1318a190a1a060c02881210281022e1e786350c2d02260208415000a007c50c83b5081e0d0c1a4808900ae0164131808b0a1a060c02881b5028211f40f384848117086c00f8419082a134c0bf8a5117020a1409b839717f1022610d8047003e01040658415000a28641da840f06860d24045845d09a611845ab85471702060404082a301120502045c047003e0104065841514320ed4207834901160a9c0538479021e153c2dc80b0814f022c151821b003e105450c83b5081e0d2426f8b8103ce143c23e826b05b22a7468f8b488117086c023801f076a103c20c808b09be0a4c5c0850f05560b642a28b4906e6133a045c185003e0ed420783430692286420a8479012a043c2858869013212141338128808f001400f83b5081e0d0c50c808b06921054261845d014e016402080cb008e130c10d801f15da03c45c040a78a1a06145e18051014e0502045c01f0082032c05c83b5081e0d0c1a4832d1432008c002841503ba08dc222845d09a611841308d25134e26dc0c082a104022d4c182803900ae0504057805d010202542328b5d048a037406d85a70af6022c36786bf0d6e1b34210884481bb037432142458de61b6437886b1084227b206ec3af01ba169c33282450d6e2d543a64245802e1b3c36686c503621084248423783ba007c1da840f06862864002823700b214345e18051028108de0ee801f0082032c20a8a19076a103c1a48047846e11e4149801f0832105468e804715de2a145368532846f007c02080cb082a001450c8419046e020409d80951a4a34740238aef150508de00f8041019628640a08b3b053e0a8408781e10252131c05941dd803e01040658415000a28641da840f06860d2409b81dd002a2d4c17682db043a18040b7846100b234940db84b31a3e0e6c2688861023a280c36d86e7008a1ac208ec41508fa04743c141dd803e0ed420783430692001420a81dd1a4a08dc22e846104c22dd40c04237803e0ed4207834903ba0d0c0538a6d07be14fa0eec041026e007c06580b9076a103c1a18349096607740ef84d31a3e0aac0538185046e2d2416c8171046a091412485b10d9e1adc63a86cc84931dac39b8c750ed109163e987d118ea1d0a11ac185046908de0c28041026a007c06580b914320ed42078343069213442c6819b039205c420f8c8d023a16a411ac6db0dce16c4358411d830a1f7c3b587ff0fa61b3c022846b10d1029e0908c268083007c1da840f06860cb450c80230832001428980410546067c15382a9027e050c07b805d0372020402882e5014e07842598d1f1ad2315c16d84d101ea03c427482350212149404c8299023a115c0468595168908d60028059035a08dc11a85b10d9e1ac436585dd0d8908d63b586db046a1ae211bc7d30dce1b0c11ac017140503c626284c307be02ca053c005003e010450c82a3028606e404082e5027e0aa405380f103ce12144cd41e789be159a078c01f076a103c5a982ed05b62c0468f839c814f001400f83b5081e0d0c0208a190546050c02880590692105423081b901020b9409f82a7065a0c14053801516a60b6c1ce8a9b06e602ac2a780990a76114c42b887917da21da053c01f076a103c00283430082))))) (q (q (q (ReplayFast.packedGroup 6 0x7c002888b16a20912030c0610312103c0118119111501860c48023003e01842078a19023b105423e834d021d01860c780890086008c002840f0082091c1a0833b00b2018408e8868848f06241a5810e81f3007c50c80f8838f22840e381dd0eba227c180889683bb05e444740f9848e008c0ee8189081e046402180f9003e00145a88343021e016445081c708d61d842a080450f91091e01181dd081e03e400f8d07031204643978a190fba08a6036888a83bb010c0ee840f06960d0c101c6bb0eaa001402c85b10eed077607c8023000a066c0d4cd5f081d03e600f8a19048e008c207841508f21204002824d0d36272c6b840ed869211f206ecd1f0251022606e808901da008c07c8229040503e61da801e81bb03b4011801f0aba037415481a881bb007c07685590112037420a840f03ba03e2114c005082a103c126824b04510936190836b0489092e14189c4848f008c00f855d048e103a101c0ed0046007c2078203053e0a9c0d44247882a06a40eec49b036e09620d4c005082a092a07cc26902dd022607680430046007c20c84150a26091c0ee824d03c2111c120825f04c214cc29885591702093c1dc80ad081e03e439487170e621c7c39983ad07ca12d4102808916fa108439740f9865a00140888465082a09b4044845f03521cdc3a787410df61d4465b874701f212d447941a984ee081413981a90b4616f43b441a9835215d42fa86650bda09bc210848e84df1c3c13787c0811311cc23a8345011109ce388876b0fd21f0c40281a907ca32aa137c0f9046509b63ac87af0e7e1e7c38187a50352084413883e71955093e0688b15178109361238d2501da008c00f8005082a0a84125ca19076a2d44207807f0692300a124c35f18ad091e00f83b5143203b423280430046001420a840f16a20cb41a18d5f06921634230847908fa157453089cb0a9e07ec528824704921c943ae87a10fa61f443ea874304ee092c22786448493114c4a042478e3a1d5c35e87970f1e1e340318250846f025c216422988f60cfc240420381da010c20c84150a62153c24a8479067611820f3c4010265077600f8419082a349410a8d31139e078427282610a6103b600f8a1901d9071e0c7884a838306dc0b682a1033104760bc891a80c31c6403086b881f7103c1c6832481bb0ecc06e40ed8086008c00f8419000a1054076819b0a0a01fc14f82a1194e153c07d834d145d03b6011801f01da00140118083111503b65a8810e81130014041805b038e043c04c80888087007c5a88042811b1c7c3d1806d0ee5010e00f83b50046007c00281c108b209940468043048a09b40da8b910306286457f4043803e2864011800500fe066c08781c108b2010c28588908087001400f81c1081e149c011807f0336043c046826508b2010c01c82ed068604741508b4101d9047600f89e108662e040f384d30a1903b6176841f0552086c0c18305088a29142f889ed0b2d02360e0826508b2010c01c8023003e10640028513011a06f40b8816f042e060c00a82a10436088c10e84450a86116c50c80d100fe2e4408780ed09d2149c292840f065a17c42cb8cf5014e2e4c67b846b0bf61c6c080877481db105423e837d01da159c28540ed915622c44418baf116502360e084590086007c046823701da0a8428685430a22269c50c8023003e001403f81ad03360094124850b04520772076c01f165208dc04680f1004606b420780050086015c65e81c108b209940128249003e0474055832d000a015c2858025002a008c01c8513153608e405480ed01c60aac0fc819f048e165c29585910af61a7457987b30f3a080c3e3411d823a0092124c01f08320014292840f0686015c08e80ab06bd08de0e084590046007c0028415046e09145c88258848b340403f42378382116400f84150aba286423c408d8382099422c804300721adc3a681b3011a06d40c184450a86116c11b874308ca0cd45c9866500ba2e444e58c010506269c29c408d8e9a0ce40d980230e2e144c39c8061011a164434e85bb048a149c29287410e960fd40808c5c848b2ac45798752846f070422c80230e2e010c01c801f000a111411b87390336286403f42378e9a1adc0308b9308d628643a241c1881e0d240e041ad800a01fc0cd8841046e06b20e0c1c100860914286840f065a00e4011801f000a144c02b82630306067c15481bd036a09bc12681e702f60922126c419082a14bc40485308493093c002807d083210cc26582730532093412487d30f1a108415c424d8e5e1ffc3668797100209ec108808d049a2dda124c419099609243cd8799089a1084454424985721084367824910090ae60ed88ac85331dc43c087850d7609243bb42738832132c13981dd143208da0eec43314320772137c0050086091402b8263030606d4136c01f082a096650c847c849f1c5c35b87390ea21d0c3a6873d00c20926126844d066d091620a8c0f08b9010e02181c19652007a0dfc38d081d04be1a3840e8087010c22c81c1194a3304630825d082a10642998023000a0444097801e821f09cc39386c500c21de2021c185082a117413281810552134c00f804301f7103c58c80dd87722f02021c18509a6105422e8265030234940de82a9033e0a8c0118b57000a037403e8445065a10340878521025203ec02181ad037e) (q (ReplayFast.packedGroup 6 0x1f1c0028723008601f408c840f05622cd42b183a50f7a1e7c15082a307ea07ac080c01f047a1e7c3ba827b0086017400281330b7e16940f281510e8200740b68ca30dc90336002801f047a010c2a88101027a1e7c0fe80cd010604642078a190f76034c1e289d0819b001400f823d0e46010c02e8101027a1e7c0fe80b903ce16fc2d28289153207ec066821b042a1b943e18a070f1504f6002801f047a15440468043082a136426a87bb0f860edc126840e8203001400f823d0e4609fc200808d08ca010c02e85570d4e170c0f380b903fa07ac3cf40fb83b6075c4ee40bd949a07f2046c01f047a023420c82b1191e0f9205dc1fd0832345c14584e7043607e2056c21b077902361da840f0696007c11e8a190f6e02343ba8bb10f8e010c02e80050b1601fc360813b05ca032c1f48b530e821b943e0801708ce2b7c20f8840811b010c02e801f047a00140c4808d16162dbc3e3872309760e941dc83b70dca1f0c10980ad03fa02e40f38b870b7d02b60468043031200145b78083023203ea046c01f047a1e7c04683d703da1ef4488839707c5023600f823d0f3e07ac45c406d800a02f4372404380da010c04680ad055e0e3c19340ad8086286400f8043011a02b445c81eb0562106464783e30f5602ec0fe40bd8f7602f439140bb88320c9c0df861d09cd02b604682b100da106420782e307760d7c05683f107d502b620c82b1011a103c1dd835f003e07ac0568b0b07c61eaa056c06d05c6010c59d83db0c3a333c64e408d867a010a036c04300c70cf406f404387be007c1eb8005003e08f404687230f6e010c09e83b9015a103c031877500da02ec060c3ad114102ee1dc840f082a03b2031c0050e461edc00f819b139611d45b4829108ca1f0426f840501821f0c03186c0815b010c00f823d0f7a1edc002808d0e460ffc20c87c7017609fc0cd8a61020211943cf83610d42264c1f6835f141e02b4055854b0f161c141ac825886c307b42ab40638e82018c296413d803e08f420c836107c9023600f823d05621ef402183e3083204f406583608087007c11e8415011a0b8c021848107be1edc662890c808710540cd8043173d0b8e00f8b3b0453034c58580d0820310540cd8a6113962ff423c40bb803e08f43db84150eea120466288ae811b007c11e8005011a1b94002801f047a04f439187b7017608a43ba40bb800a007c11e813d0e460b8c3cf80bb117102361f6813d07de0fc404682e303d61c7c08088e6811b0fc420c83c706c204f400f841503d60f84118851d110e023458584810f0e063c47643f1803e22d411888c487df0fb409e83ef10fa0ac43ed872d00c61b2c1f8806d0efd0fc620a819b07e22bf420243f19396298400f823d17fa33d450781e087df007c1eb83ed027a007c20c841506c21f6c377872d01761eac5cb8b0b18021ff424084a30efd0fb600f83d9047a0f7c1f243eb803e08f41f3c3d907cb1ef41f1c8e71a8e0f8600f891287bf007c47383dd8462244a1edcceb03d60d4c40543bd877a13ec1e28bc0879f004c4f742b1803e0f5a157cc6901a5012e0e9804a855b0ab447a82b1055e25921e4c53708b90ebe11881ce875b063c44543a7803e26621cdc183176e0612157c2af07360e861a182d285e30d0c178439f920a2392173c2e71a650abe15788fc85e7007c179439b855a23d2158c2b1120d0e3e1c7840e871b10fc57d849316ad0e1e5cd808886df12bc4bf4321801a0c82062c36301890dae4468b6d11d10da62b1819709010d3647d83478462238a1a2c011001a206a1a0c15f190107760ee884a82cf06dc0b740e1876219fc2d28b8302ce0382197c60b0c2a0b1c1648ad915ae0fdc1978b9507c60e9c5fa406f831e2ffc2ea806e867f0e2c6954337803e2e32095c12b1aa90cd600982ad13150c86638868a8627032c09f43118e761ce4004430b856a2752165c03501050ae61da839c847f133c23183631749002e1808179001619b2035c2a3057101a621f823e80cf0abc033898f018e2c6c2ce806b0add019e15780670c2a0b2c036806917d1019e2bb804900ce055a181cb9d05d30f4c08b42e3972e300215cc1c318a509be0f6826e850b0a1403e429983b609b213bc01f056a12a455d4273873234b2137c00d17c509b60b28269801a053207fc2af01fd029618580a484b30f8469d424f855e321a0f3c27f03cd092e2538c1a848f0a2c64c411d855e2a0207cc4f9094e13241308c2481e306140de8a6880430d2c0108c4281bb0e04529408989da2d94274406182f21a2a021c28f05120342011c20704261eba00fc01f076a16ac01140418f921c9403186c28047103c07880f9003e01845ae8023174e27c2011c043000a03c4030824700ba105423c855d085a0d0c02c8b5d00460474530801f00820b645a480dd08610106078806116ba091c02e8023023a272c20a84790aba07ec044801f083226bc020839f01a2092c07880610686091c02e841508f2157421680430132001411ac05910c101060788061003e02245ae8343049e010c002824700ba105423c855d085a0164011811d139607ec530804101f2279407a823501ba026440c886708a2100c00b882701761ad206ec0dd0111093e17a836f1691092e05480ab0999091e123806180c2010c011801f081e0d0c0028d5f03362d4410142478046) (ReplayFast.packedGroup 6 0x2e242328bbf055607840cf80b3096627e40848051144e11140b1821109e631dc34186f10cca10842454063878626c2011c02303fa106450c861d09ce0a340fc833d062d008e50c84190046187427540239432007400f8005004626f45c783c10656158c14383028047008c03189bd03d601ee03a816105de236a031c33d00c6103c177802302c22462031c02301760cf450c801f00c6103c1dd8b8f0f4a01d41a98b9d0f6601ec3cf80e107a61eaa070c51d06a2253a03dc01d020e02ca03ac15f1055008e19e840f1432038439f80e502020cac46187b301761ebc1d483c3019a1b841a980230286017403a807b0d7e1dcc0d2827d0232005417780fb0f12073410e85e51ae225543d6897915c104660d281710b26107c3d6846906722b9a080c33d003e103c066856281c302ec50c801f01c22e7408f832b09b203943a940e181760cf450c801f0c3a103c1e1835311860cac26b85630e9e033615082a3019902ee19e8a19003e10643d380bb0fea304c207861d0efa319415082a302a21d24066c16d05de05ba05dca190aa202ec30e832a81772864066874901760cf408080df01c1040600e801f000a04546578a5b0f26095c0a28764819b02ec20c8a190aa213b406680e5065603841e1829481cb086c61140e18fda10642a884ed0f4e007c07087bb0a3a07ac47040e188321544276801d020e0232066c33d003a007c002811514b601cc153816d02de0bbc20740bb9432154419e861d081e0cac1e183bb016610642a884ed003a042404640ad80ee219a046c3db1185021620c84ed17360f6a03bc41508c2114c5d04073803e0a84152823a803b0f7c00e406d8e9a1d4c233874480870eec072401d8086007c11e8419000a0234066801d00ee157c03682c3081e01cc3e084730106345c1c8813118c901ce00f823d019a106400e808d008601b4161840f189a1ee41d2879f0eea09d4268805d000a1054241847d05621ef40f581510e8201cc360807503861c8c1fa8133020216fc10d821d0cfe1f0c25c878a80e7007c11e801d0f3e0234021806d0832033403b82c3081e313415881eb0f7a1ee42af84d1000a021419c8c53053a0e443dd406d803e08f400e879f011a010c0c980cd00ee157c20c80ad18ca086c155824101c211d43e080bb00da01cc360805d08ca04643a0820503d215d208cc16f02da107c20540e1803e08f4021808d00ee02b423b87b70f760fdc23a87c10662119402e831c8177007c0468077015a033420c801d0abe31940218005078206a2056c08d00ee11dc0218005015a2d4403f40ad803e08f400e879f019a01dc26f87c30412023423b87b708ea1f0419881890abe1344021805d000a345c0368073062602e436086e5140a0ec40f480fb157d01de00f823d003a1e7c06684d1011a11940218419000a10543e384ed09d202b413c821b0eea064c0ca82ab048201dc039831300f61b0437287b708f226541298741040e1aa40d78a4080ef007c11e87c7015a1dd400e8419019a13a427683b70f3e09e4268808d08ca010c02e80050e46091420080770aae1edc35385c303d6343200ec0cd09a20234232804300ba007c11e8005003a0a5c14d81190f8602ec5858b6f0f8e1c8c05684010eea155c0ca86a30d4e170c0f380b903f217cc10c874101c21b9208cc0cd003e08f427081190f8d02ee00e80cd011a007c11e841909de139c05d8c1308e61dd40d387c081770334046841909de139c2af801d0086007c11e8005027a02ec0fc8083042e11d43a081b10f8104f600f823d019a023420c84ef09ce0074021800503ea04f403680d31abe037a09ec19f082a1dd423e81a30e8210bc0b7406d811a010c00f823d08ea01cc3e081b30d81007606684d1011a119400f823d000a04f43e384e10f8600741238d170dca07d4036847708ea1edc3e0833115ce107c21081670e8101b60468043003e08f4161840f171e0f9a00ec01f047a033409e87c709c21f0c58587bb0752010c046855f00da07e4069801d0586335a00ec0cd09a202342328043003e08f4002847708ea1edc03f87c1003a0cc43a08c9b08422b92036c005003e08f439180cd027a1f1c27087c316161eec268808d08ca010c02e82010432085c372806d0e8204fc13d877508ee11d43db87c106620d7209fc3fb026616fc2d28a12827b0334268808d08ca010c02e801f047a10640028551015a1dd40ca81190f86139c5b78723080209fc2ab86a30d4e1a7433f85c303ce02e40fc8201043208542fa86e50f1607645a24119811a154408c840f0692109208cc21b077a0332056c551019a0234021841503120b0c240840f015a033420c8a1909cd03360468043003e08f420a80cd173a1f1c08c87750586120413e840f00ea0e9436081a5027a1e7c5b78a6f0f76080410d82150f86274407d878a827b007c11e80cd173a1f1c04684150232120402182b10f7a0fcc3ba80750d820694161840f074a09f423d846503da07940a885570e821a8c3548253038a19fc52087c309ea13cc20f81d902de08743c54119819a0a3c08c80b9027d046600f823d019a010c03d87b700e61b04199805d000a04641d58a6f15ba1b9410d87410f8606bc2bf4119819a010c03d8073000a162c6a8801f019a2e74021807b011a10541a48478819b007c11e80cd0f8e2da400f823d019a))) (q (ReplayFast.packedGroup 6 0x14c00b840d003e1ce404086dd106a142c05585610116205c0878085103d0296011806d083e010c0e0834b00a61e0400b8021003a03dc00f8005014a1aec04081430aca1c6c087850b13fe1e1a05dc005073501b6021834902e2014c0218021003a0014051806d10820c4435b874d0336017403f8139197a1cdc12883430e8501b60b880530042007c0028d6d06222ec403640ab802e008400281490a15014e0218021000a0624029834b010102a616c804280f7005c021840d01ea339c111830480cb25d40aa40538312008420a802308fa010c02980210312005c5cd850b1219014e1a580210312043c06040238692010a00bc0430692010c1a5807b00a6008c021832d0042007400f8adb0336142c05480ab083e0bb405d8891021e005c09b86c50d6e1aec36986b10d9a166c0d183fd04fa083c32f89910d3a09042aa823b045a1b0200bc0170e721b7441e4017804201943748745002e20d205dc07b0042007456d80430046066c029850b015202ac17689e1014a18040de82a50c6d02ae0cd8021000a02ac0b888410d6e1d144498310815700140218343065a00544f880a50c0206f4078816f088a0a940398217030217c42cb80390366040424640a9804201ec00e8adb0336014c2858043003e10541a189db08c221a404c8a2700ee246a052c04305420a8c0b682ed02dd014e00f85650526014a03dc0430042007400f841508f211f4148805300f604d40d58a61172202864ed8461011b153403b890a81071b6c35c80170e6d01ee1a1804280a7008c00f82288047038c021834900860d0c029808d033601ec010801d000a105404181170226008c09080ab014231844e0810f08c2071c101408380a602340cd808306fa01ec010801f07a627941cb85610a16028c0878823113634a445940a38696010a046c07b07f2010a029c08300f6008400e801f000a105423c847d0522158c1cb83d300a5020e03d80430042007400f8419000a105416780d70432357c1a4808308f211f440b8c01014a008c17a811712fe0f4a041c04306920d2c0028d5f0432007c20c80831a1e33241518b1f03f5020e010819b021e007c04181ad02fa10cc40b850a810700840878043065a007407b800506221d343a287170e9211ac1fb831d0b82317203dc0b90086008400e801f026a032409b80cb01c6020c15380230692028c5ce807b0336142c0cd89230656332404640a38086008400e801f0832105426884ed0aca06ac23e89c9172207c41a184610a9a01dc20a8461003a07c4051809910cd028e20a8461003a07c4021832d015202ac08480e10b6a03940a280be81070084065801d026e032409a8043003e106420a8197010613b407685648107007409a80c901c6343c09b8197003e2e74041808d811a248c0f6883502be1cfa046c02100860d2428540838042007400f8415026e0da203dc021003e105423e8479173a2a62029ccdb022d010e06f80428047007c0114043881e0f040214051964e2e6c273404380a2007400f84190836010c0848d3f099202d45e082150542034468583db09d6230c2b1832a8087014c00e841b00a2007c20c8005022e010c5ce8293081e01ec0a1839113f210240b9407b803e010c00e8053000a045c2078b9d083201ec1da84ea80f7007420d81230042007c0218053000a045c149856503720aac20782151361010e00e8053000a045c20c807b0086020c27384e90146103c10a8b2a808700740298005022e01ec51d840f1aa2028c59380428107014c02881fd081e020c19581fd003e230c0f587b10f3e1ecc28a8924810710641d9824880f7106c02882a102f60bfa029c01d083604840918021003e10640028415020e043411d8cdb05460a1c1408083090213a4068805280a3007400f80050236014403a807b081e158c0468111017602c450f80b2817710641dc84eb043203240fc408d881e046c00f841904ce152c04683bf01521332046c40f003e099c2a583770236014403d840f003e158c133854b144e0e942b28419099a0ed42688021003a106420a84eb042a07e415580b9192a034c24b847d080a02ea03dcd0b0832046c03d84e90656244203dc07b00a2046c0518d3f0119028e20c81fb03f2033c273408d803e10641528215099a152a03dc0510236103c1da841909ce02f406b832b0786023203ac01f198d0146028840e80a7028c0878053114a07bc43e40538042014c4484051803e0a7c2a58377023e037c00f829f0a9612cc08d801d178e008400e8419076a0334069807505960a2414884ed07b60cac03d805080eb034c01082a30146288c03a8291051a043c1ed887c80eb034c20c84e703fa0f6c195807500a1047e06f82a3003a04e4207811f077603345e38a22823f0a4c147801d081e0a2c08d813701be0a8c15083b502da1064274832b0a0e230c676815f106d04661db84fb1519008630e80208203283404840e58d7a1d5c022878c81c31d2c3a3829d0e91018e649811680470a8c153823a80430cf42078a19004602e400e801f08320e941e183bb16123254069813700c6085c61e802109a2139c5c480bb803a02cc5e081090966038463b86ed0de21bbc37580bb0d6103863f887e90ffe1fe436780bb86720a72031c023003a28641e180d3026e2c241dd83a50172007c20c8063042a07ec26884e717f6) (q (ReplayFast.packedGroup 6 0x92613b890e848f23f422082b5028a0bcc016824198b617a411fc91104732eb4487423782c2242204cc4ad013108d60b08a92845b04fc484404b809603d2114c1ed18662a4c4b98a7f09ba056c5784223967e03d20c7c1ed03b6059a095c31b031e261c2c781e30255087e0f681668437184c53b4213887a15d2108c01302be346c16341e7870a079a025c04b0261083e2ec8a928413076c04f4207886e2f52102c02d027d06ae0d58154828707b40a14203802623da100c00d02be06ac55b41fb8026004442e41e783e604b20eec3730939039e0f780bc802f0de40be807913820d0c17c80e7002e145a0ecc37f0c49072e249845e838f00340524041896201020e2c1d314f5070e22082bd0a8608e4290825508be08fc26584830c0a13bc21141c192d606fe06785e88373009c00440c9856603220d9c95512ae1564221815502a6078c0c4899714e212020d8c2990b9e03b207cc2b3019227d41bc80f908aa311a0d4c399182a06a45b580e718d20bea0d7c15f04d106b60af80468357033c2ec41a9873230541398b72834f0ab41b541a5855a33620cfc2ad0641001600289e683030ab463e417d800a19d20bdc005057d05ce156896c82e3001452f416d855a174a0b3c2ad1385059615684be82c70ab457c4151800a27620a4c0050ba1051600289a882870ab44bd413f855a302a096c2ad025904f615689fc826f0ab45f34133855a10e2098c2ad12bd04a60028b84823f00144ad411b800a2aea08bc2ad154d044e1568a3482230014545410f800a2a22086c0050c2104260028666820f00144f14101855a15b207ac2ad0ad103c6156856e81db0ab432940e5855a25c2070c2ad0c91037e156864c81b70ab420840d7855a192a067c2ad1315000e1568002819b001432e40cb800a191a064c0050b89030600289c6817f001452340bd855a25a205dc2ad12ed02b6002841c8157356c4fd40a995b22a9430283190c7e29e45ae40a786c62b5a052c2ad1461028e2ef898c8143001415b89a906e6283c2948c46813f0ab463f4099800a0acc4d04097981a01a2004c00500110256009826d02ca074c00d4043872a010a048c34f093a0af41b1822b12f9023e0b08070811b057c0f680708117001461b4085855a194c3248ab30b9e18f41b18bdf1901020e15686531566173c1b18c8103a63092040ca6b173101ee1c081eb147101e600282b301c600241bc89c10cae005e05a825f002d01861568c8300c101de1768d5c80eb038c59c407395aa19642784071855a28b2036c005158d01360028c1d01c600244fd828b004a34c40fd807101620aa40268a2280a70ab4569404389563502020c3951a81008e0068be480430e64581827300f2307200fc005133900762248154802f013c094400580860d0c010801d003e001401180530082005c222806d037202ec02c80770a9a0984513854904b6045463583d280db010400b84450042008c20a805308fa11e4148801f000a29845c8854d00b201da020c02100461054029847d08f20a4403682370085005e03a80810396007c20a802300e60084029847d036a02ec22e8419003a001423c8291172201fc5ab80570212010c03682db002e05fc10d807b18ca35a41af8a1f00ba1194020879717261af2040c02100461054029847d00e606d405d8b5708f20a440bf807b1722017423280410f5a2e4c35f407b80da005c02182190be627c203ac02100461054029847d08f20a4403981b50176117403a8b9100ba119402087c117261b02039c023000a1054020805908c2219a029c023008201b40218021003e001420a80530336025c03f828f012a32f4153805908c215340564053803a00140518b75014601cc02080530d76010c196806d002a008c3c080a7012216643348021003e10540c2844508ba2d54132850b03020a8c2b24073800a08d4020c04300460d0c040803900da014c0218021082a01cc3bb8b570082027c04b807a808300e40c28021003a007c0028099144e1f54020807f020e042428c87b480832d8c0298777002e00845da804103b9020601c8053002e008400f841505fa02040c2845d16ae099423e818105462e5c2b287730a1607ac45f408185fa01cc20a8461121501ee0cd8afd032d01ce01c806d002e010c00e801f000a11140c280770a9a289c12d829f0132044404b814280db010c1a4806d08ca010c1968021003a007c002841508fa11e45b484d100e605c44e481b7083e01ec02e816d054a086c1a1834b1abe020401c89db00ae03c40848445010602142448b930cc61ac459e86ce810b010c19680210de21f743ff80db0fed020e3e88b930d85020602184150686007c0c08b57011901ce021834b0086005c206808101ea01ec039821f043235b439f874103961cf2040c06d01020074010841508fa010c23c8291003e29845c88343014102060408021000a010c036826b003e105423e847916d20a4400e83431ada2dfc219821b05562edc1c681850a9201dc2da812301310206021806d04d60174010841508fa1194196874d0d6e06cc040808f0b3219a42468445068602ec20340818d6e1d34021841506861d0c12880830176111424c8b5680db010c010801d003e001420a802306960d0c036819b00fe04e404a8cbd054e0282036c0050042010c0368023014a0d2c182807b0152) (ReplayFast.packedGroup 6 0xd40908c0480af23d40378003009600d448380f710c2048404981f100ae05d417e814b01c622e41c081eb15821a241b18ace81ef000c02580350012105c09f80f703a6076c487854302c62d6c2658623122213bc339837f03da136a07bc0350012104c07b8137028d04fe01c890b060205e409f4147921e0d9c0a385e9039a093c0f18d56826f144c2a1849d06c6051c34785cd0bd207944c28177026d058e2a1849d16b60d8c625891080df000c02580350141012e025806f0006058c258897f0006012c0378163056e047c0fd41638022080c159811f10c5012e0258d5902c5012e47a816311ce000c15b811f009605160158860809721840a2804b1215051606785e9056e11040a2891103ba08e20b1c06f120d052e0498bd6827f0c540c2875e82270adc004406f80de0044009813f000501be03788e70006044c0a582b3066e05c40b182408297052c0b1c02b0199052e1aa8c5b0bd2012433886290295044e16a88fc81fb052447e409185fa0f22037c8f5012201bc07e815d01ff12a4417815f17b224442ac84f9049613a41be81e314ad03f617780fc812301bc07f88f502ba02444178c8902be2564041891081ff23d4473806f0006058c07f810380560d3c430890f12ba024c08f81db06ce105c089822b02062bdc29b83d50a65044e0ed802712d61a042f481750c122e9402c40ff91ce01bc0b180ff069e061c1158103057a22e4486890b1912044c4ac864f0bce24441b18c2503a62af403b4187917202446448959017a24440f1807681230d3c24e809106c630b20b1c04918b6301c31486710bd2052e1a78205191101be001824d11ea052c03788fc8297052c0aec90f035a20ba0a5c4a911fa0ad4036808b086a242c030882e827f23d4066c0bf10c101be0a48860809705e4180804a8007000c03788e7019a0424095c01110c1043642f82d71031033611b80028197249c065886c813f032c0fd409783720292005c0cf041d000e445806f11ce002c00180cd012e24441b78906812f027c6198097120d027e0f685d90bae058c2f38a4f039a074c6ac8871013e24e2066c0cd056624440a28435182e0c6c0d240cd843607b428985d90bd22a4c0ab8a7f12e6056c0c681d7046617b461c4003801601bc4738003005223f40658860813f0de45664003800604ac0ed809f182e0334487409f88ca08b416b81e680cf033c2ec84d1152604340b0815f05ae20ea001c0cf0bb2000c09581db01da0acc21a814500ce0bcc4a340679526057c0d4400b911623d403788e70016019c4848161013e074c566893106c6051c2e685d915562b0c5628a93156e05d40c488b9122224340f88d1301c60bda04fc90902c200e404f8aa9019617242e385cf122223f407081b317e20cba033c00b00de239c0338111120d019e03788e7001604fc0e98acd06c6051c2e68066828f182456b406783a624c406588fd028e1a2c41780e300cd051e0ed890f03a62b341bb8175025f195409781f0827f032c47e813f0b9217342e589570b0625544c185e70c82084453f81cd105e24440f181eb095a22e425e8077121d04fe2898985190205d40ae815b0caa0bf465a8137839a051c0e74131959a29cc328412b819e17a42898131030207340e7815d02b6051a04fcd231211002e0058860812f0e9c486400b80de239c0b185e90bb21734014851311ea04ac483800b105e025c4848161027e2b0c691866d01b606340c581d703aa084a005c02901ea16040b185d9000618540af800b0402027c108890b121a076c12488fc82572a3c68f890f049e076c1cb821f1221025e014813711fa025c033c8b903d6019a04bc1630b9a00a4001860b0256052c02581590602061c04b412b8052000c305817502f2025e48580970256243209bc0030c160ad45dc8ad506c6243c24e82f3026e242a033c38100cd028600f88fc80df222c03780a1005a20bc1d38201121908b6100813f107508a62588c9683cf24bc09f892c821b24cc11a892c814301bc25880a10026091a050c02d00de03dc0808251014208b4486810d0452079a086c4b1071608fc2078b3b067a0d2454e847e814300b407885e7021a079c050824e83cf22e40f3891084a312c447e8d410712322a127c8b91466243a126c2e111f9091e4bf88f4847f33341628c1d1aaa0cfc1be81e318e507661ca8c1c821b12c41c580fc80df222c483810d03b208dc03782b3021a08fc19b8910847f003441782eb121205845ec406f801a0004486882f063601bc09588b883b30434006801303b108de00988f483b323f441782d711e906a641f88fc821b241c44581a9021a07640168101045a2434114c2370365076628981d91221043608681a8829f078c6a1410d847e00b4080858317ba185455a85d90a26242c1278c17121a07644888229095a0434487814f11e908a62ac84a9019a23d4108882f09f22c5c2748d4b05da0b320eccab50cf217a42ec802d06fe07641e58228847f2f743148ab50cde17a407b820588820244487823f095a043425e88f48123024415e8543122208ac34a8b5a8353241c4458247049a23f4016890902c2081448681a90302076c0b8890e835300b462d85d912120814486816101ee23d406188b9152606a4488424d91fa0b5401680f512c623d41268ad5121d093648582b5005a0bcc09bc137182d)))) (q (q (ReplayFast.packedGroup 6 0x3b44848613011618f42bb8161084e2b1400b88b7117e2f84163408f80e635b40398c2f0566023c083809f0145023e61780ed0aee023a046c43f019227d41838909122205845ec82d311f9022e01480a911f900461738079120e029c61780e501c226042e3808d015601cc6b6808b002205340ed890e814f0b9c15980a7121e242443081db02c200440dc818081570acc47e81b9015304ac08e40a780f210fc665830d179e12541ba408f921a2adc445408d999604241b180a711cd022e43580a9103101e6485890714560234070863d0b8e022c15980ab12120584213866d090e023c47e886101ba22e40608078811f28ac484816101c218f421489f50686171c06b82f9074a028c000814d011e23f406c81e9013102ae51580e10b8e0acc48481610cda244c487886102e60304473408d85d6022c4838a2b01ae255c05580f9011a29dc488408d905a023448140ab945603842e3882f121e02a60ed81ae814f2d0c48940619ada038403085c7014e35844fa40a7814e004433689410299029e40c81b110d5022e51580730116028e0e3882e80c320cc48b806110c9028609d8d54813f051447340298052222a00bc2b3002d026610680fa812f2ef40554087813607c2036c90f00da2442042c9110252243a014c02910c101b6612890880cf076c1d7405d90fe030c44b404d8b5a179c026401b83a6006a02bc3c305f101364c0804a807b16143048019007a021a025c231079a28a40e8814f020901261c184dc80872b341df89308083077c5824039861a27d201ac0930049008607583911929005e0838016801300d416e802113ca0c7c0044035807200d4010839500122dcc1dd83c3192a18e201cc021072a0b3c00482df063d00861c9802080570aa40cc402194ce00ac45c8021074e00e44848bed121d00e6004832306fa119402e82b50956046c5158039116a230c02588c4807307ac01c88ef124a04cc48e403983d602ec03880db00a6035c2cf8955018e055c13881a30091008645c890d0056000c01088ef124a10ec01c402180060084489806d11cd00e60f580568057043c004402188ca30ba004c0351116002401083930086027c15a8041005203044304009801222e2010c009058a239c0168021005608c401c8043072601340e08946809b06fc4b94041921e063c4884039819e17a44b9896b1a422b2c469402b801222e402089128043004c00688c7004220e200fc0031225002600f82b503d6027c004802702ce074c0ed890f06e6283c0a880b6803f239c00f8393046200b411b80cf00ce2ae200fc02b003e0e4c033802d019e17a40968a4f06fa35041d384ab1291007e009801f125500be25780ac8057222c01781fb000600e4486839302da00ac1b64039928a21cc1c98143129500be01c8003005e013415a8c2f012d01361628013001a231c41c80cb00430084026402f8072000c11b8085114e22840f5843b00a602f40528071046208bc017815b187102160018913121a07ac0b6406d8462039a035c02d1115019e0f7891080af08c405e404d872a0ad40ec89fb15962b74026404b846202ea024c2430416015a00fc229003d00fe0db806a8077004c1a24005856e001200dc00f003500d61d0896480570e545b5832913c9000e01f802b00060adc00880131ab20122015c06d000600fc15b8107000600fc15b8085013222e4162804b11ce00ec08f8861105e00ac071803501ea347447a8963014d00ee00a88e7000600fc15b8085013222e408f82c500962184015803b0412019a04cc8fd007e12c404c838b081e000c16d82d1056e047c01d8860813322e4042c161000602e408b8ac50bae179c01f808511ce00ac0418860810b0f44507824e81070adc08f4049823e217201fc9070092000c01f8011019901260368049058a00fc0258003006b05840be8027006a045c0c088b903b6019e00b890e809300fc159800300920044006811f0219012600180fd007e01240258861105e05f4013819f00ce05e448880991215012616b88fc807f08dc01f804b000601244848ac50bb221840a48613179223f2024c03f0096000c45c88f512122184024814905ea012c48481610006052447e8bd9122212b4018834f0126020c4738103010a02844858c89036602a42e4844a8143070c15e8283050901260b08861029223f402480f517960cba039c2df191500fe036816100e607ac56281170bc623d42ec803f17a501ce036803b00e601b40b0800311722f6448880a10056239c09a8c1d1aaa0df463740a1814a15c40808a15036611bc486407380da01cc01dc16111ea20bc050803b03fe2aac01e8602807700fc01d858715b1028647a856b0412067c17e830112163214487407380da05840018073117223d447e8323182a0df4488862103da0d8c0e28ad080e701b401c88b911ea2434103890b11fa05841a780030a2602840718035004224440f6807315a230a448781d303860a7c62c408b804e05f2041c1350062004c08f8093147e01f418c8189014501b602589088043008400f40578bc20642025c00300ae043c025405780ae000c025803502f9015e11b8057105e23d4001890702be01b447e815d17b203fc48880831912150c24e8b5b06c6074c5d1406d82be144c15a8149008e05744308c2900da022c21a8061121503de15a810680df) (q (ReplayFast.packedGroup 6 0x2c20b82b503ea03a401b84eb0722005c693401f823234aa00cc00b013600640de8a428033026c15380190006002c016802502d2007a016c2b701d60e441e98033055d009604d800700b20acc15a82f0803f0acc15a8007039201641a482f1093e0c3a00cc00300160acc15a80070826065c153809b036a06dc0dd802500b203ac178834316fe013c1874017843a24c2005c00b05420a9400c801f000600dc023802d042a08640228017056e24c41ec40178006001c031823b11ce005c01d4047800a002c00c8037082e011c275830b01e62d4c0ac81eb00e1011e0058215043226c40058219042e009404e840e808b105c028402d805a00de15982b5044a089c28185011a4d00b615b8417056a13ac1ce83b9076602ba00fc2b7082e0ad4016801f057213aa016c225044e00d200cc2b7056a0e8c0fe8019005a006415b81fd1176001415b82b5074600dc0f68003017a014c46780e5045608c40e989810262239a00cc8c3056e07f415a83a303d600643d4403786fe07b43d4402d856e0ad40f988990f51002e15b800b03fa0ad41d1836d0f520ad400c802d006e0dfc4654037856e22ea016c2b7056a226200cc2b711aa24ec15a83811265002e0058007000600640168037005a00ca00cc00b000e00640fc81211a910066001800b056e105c15a8007070e0064031802d856e0f4a00cc2b7082e0ad41c380030016001c17482870111002e0058019000600b200cc2b7082e0ad40038093101e01f400c8d17011100b615b83d911ce00b411e803b808a00ec3df4045800a0adc159834d0462004c1aa8914805b0adc159802d00ba30c201dc005056e0acc6038928801700ec005819b008a065c5c88086808b0adc20b82b50512157c0468b6509d900ee15b82b3056a002c001803b007e0114023813907a62622023c09302fe07c2022c2830c0e08ea01dc2b7000e064c0ca83d3055600de0928cbb011500be47382b705660f6411e87bf066a24a2005c8e7056e0acc0054023800a301a00fc219042e00d200cc00705120a2c03e4015800a036a007c0050149003603c8912801722e447a80c3120d0016008800d001623d4002815f0bb6000c017807b0046241c0ed82b700c9003600f800b000a057c017843b121a23f415a8009120e01840f580230a3605540ed85d7010a19dc024400b9172003c0068861000a057c0058015002200ec04f805718220114111400f80160014006809f033d00360028057001e002c47380031226003447e80090292241c035804d01e100360018913000a057c00588e7005e00dc48383d9164601e411e8bd904621efc032400b800a057c00581750d1617244aa81530312160c4ab800d1856078c2e68003185e07b448880cf0032222c0ce8c1511f90066002815f02a6003402f8018801700140178011001a000c47a815f006e241c03488fd056a03dc0238065001603040144069800a057c47a8c2f005e00541628bd9008e01d417a82c100d101d648888f5000a0b14617802f002a243c17a8069184a0bf40e982ba806f00140af800911fa01d41b18b13122207b41378037147101d6002800911fa057c57a83cf006f076c1be8acb121d00be0018a2a803b129c27c8c2509d60bb458c4005800610d402b8077001220bc47e8013000a242400e802f122100760b08b211172004c55481ed03a601d400e4005801223f45158c2f086a00140bd890f1222076c03f81ed15a222e448981591732020401b8c3f05420a9411080d10476204c5ce851b102901fe1c28a331756179203bc90700ae20bc03b807311f901de04189111226004c5158c2f00ee0df41c088b901c6034c4fd828b03c607d403f89090926024404c815902d22b440d582ab03a62c140588123013d02666178a2b0926004c5bf890f15aa076c0b2409180260d8c1b3806d1782074c6a78b7e80ff004c0b08d630b42007203bc01300ee24240b089ef189e0b241b2860d0c2a171c31e85771a462aac2148ac303d2068404c4077945630bc249807706ce01fa03bcc2f1456124c488890f16fe056451c81e303d601dc45c408392260dfc5d585e50c4625cc28f835680ff10d42b98091158100c60498031026a091202bc01111e900fe01f80e3006a015c037c967067a0c9202bc1b700ad00fe049803f05de01fc03781f1010634dc4b34083836a015a03fc2ef00fe259c407829f0546103c0c1833b147901fe02b81b5147a0bb41874057812600c40cc829f051e060c03f8bc5147900fe049803f00de03040f88057178a259a02bc0a3197900fe04180930062047c20b803f00fa203c68b8056807f00c40518199036a00fc51e803501de0bc2051c41705420a24148808d165e13b427d830a811f038c01a401b82be006c1a0408d85122eea045c03117b501e61e688e680cb0214617402f856e00ba030c1eb00c9015e1458088809f152c22f4033824200cc4f4865080730f4c51d40379a6a2e6200bc87d005a22d2008c003002e02fc6668011002e0dc400482b305ce00dc4b2830700ae041c68e4037999a0b9c01c4017809e3334008837112ca0c1c665800902fa00dc173801705f202cc1da810b06b5013e00882e7199a013c01c830912c9013e666801105ce0dc400b80b3007205f40278964807328ac03040178012015a008c2e700f2004401c8907011a023c61780db01c2) (ReplayFast.packedGroup 4 0x7e00280e4803b001406f4019800a148a00bc0050179003600280ba801700140764007823e005c00582b3056a0064006803f00de001c349808e800f028400e800702fe025a00ec2a1005500360018019002e002c15b83d3003a239c11e801f07ba00343df401f856e241a00ec0210061006600b800b056e0ad407180351692006200bc005002e035c48882b7056a23f406c8906803327ec56e8c1c802f002c1598417056a005c14f82a1054607dc00c81e113f635541c8829309d213e40b78d2a8033002c00b81f70032005c15082a3003a05bc00582b3082e0ad4012801f0999009600b82a1054605bc00581f70566105c15a8c4d1a550076005801703ee007400b800b03ee006615b82b3082e038c05a8c4d06f5005e0058019002e009400b80190006002c01782ab04ba00b2017c00b03ea03a410e8b5301a900b607182b70566105c0038413054a010409382611782015402d809d06f60c3c27f839103962c7a012c0e3160a0aac0fa803702d5005e001800b002e009415982b50826038c4988bc703e2195450f809d061e299422f4025801634b400288e700d6000c15a837d01ae036c4ab802f05920e7a00bc0190016005c69683910282038c15982b51a4e03440fa816e802f006400182b7000e005c155826304ae0f4c08a40178566))) (q (ReplayFast.packedGroup 3 0x23e40f1855116bd001e001801b003e260400585eb0b5e004c015800d09a200944738021005a001c44a8009009621f2016c0031226007c4c0800b0b9e00545a1836306ce20bc04a834103a601b2015c8f50036009406188e68037001447b80050026002c00d8831000e00940d3401b8016173c00d8014801b000c4898911001a08c4015402783c600b2004c06b11cd001600480570026001401381128013002447e402d8456005a015c02511cd0006000803c804b0094015812e804b0444001804307a6000c012402b822200ac12b865100060f4a015c11100060f4c01940258ca209540194005800a0472010c0050279) (q (ReplayFast.packedGroup 2 0x1c430800302be008c0008014800720bc00580070006002400f807311fa027c014800511720e0430781eb0189001600281350072009c6aa4009800e0022005c005120d0026095800e800f004400d800d0006001c47d801f004a260447183cd14520df44718003003a18bc00585eb11f60d1c03380170032) (ReplayFast.packedGroup 0 0x1111ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23102 : (runProg 6 (evenMask 217) (s23102,get4 s23102 0) p23102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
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
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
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
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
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
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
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
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h82 h83 h85 h89 h100 h101 h110 h111 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6461 u21 21) u37 37) u85 85) u101 101)
  have u80 := (R (R (R (R Z6462 u21 21) u37 37) u85 85) u101 101)
  have u64 := (R (R (R (R Z6463 u21 21) u37 37) u85 85) u101 101)
  have u128 := (R (R (R (R Z6464 u21 21) u37 37) u85 85) u101 101)
  have u18 := (R (R (R (R (R Z7504 u21 21) u37 37) u82 82) u85 85) u101 101)
  have u19 := (R (R (R (R (R Z7570 u21 21) u37 37) u83 83) u85 85) u101 101)
  have u25 := (R (R (R (R (R Z7635 u21 21) u37 37) u85 85) u89 89) u101 101)
  have u17 := (R u49 (R u18 (R u1 Z840 1) 18) 49)
  have good : Claims4 f s23102 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4714,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1413,(R u48 Z2411 48),Z3620⟩,⟨⟨(R Z349 u67 67),Z7062,(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1599 96),(R Z2839 u115 115),Z3861⟩,⟨⟨Z634,(R (R Z7655 u21 21) u85 85),Z634,Z634⟩,Z1943,Z3087,Z4138⟩,⟨(R (R Z1142 u82 82) u85 85),Z2204,Z3351,Z4406⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z6736 u21 21) u85 85),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u96 Z1452 96),Z2646,Z3697⟩,⟨⟨(R Z400 u80 80),(R (R Z7148 u37 37) u101 101),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1644 96),(R Z2887 u128 128),Z3882⟩,⟨⟨(R u74 Z702 74),(R (R Z7682 u21 21) u85 85),(R u74 Z702 74),(R u74 Z702 74)⟩,Z2013,(R Z3130 u57 57),Z4210⟩,⟨(R u32 Z1203 32),(R Z2240 u111 111),Z3430,Z4478⟩⟩,⟨⟨⟨Z261,Z6870,Z261,Z261⟩,Z1519,(R u113 Z2712 113),Z3761⟩,⟨⟨Z531,(R (R Z7340 u21 21) u85 85),Z531,Z531⟩,(R u100 Z1749 100),Z2984,Z4006⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z7809 u37 37) u101 101),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u112 Z2065 112),(R Z3184 u64 64),Z4270⟩,⟨(R u96 Z1242 96),(R u112 (R u100 Z2285 100) 112),Z3464,Z4538⟩⟩,⟨⟨⟨Z308,(R (R (R (R Z6974 u21 21) u37 37) u85 85) u101 101),Z308,Z308⟩,(R u96 Z1558 96),(R Z2783 u114 114),Z3827⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z7397,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,(R u100 Z1854 100),Z3032,Z4074⟩,⟨(R u19 (R u18 Z993 18) 19),(R Z2135 u73 73),(R (R Z3258 u111 111) u128 128),Z4338⟩,⟨(R (R Z1355 u82 82) u89 89),(R u48 Z2352 48),Z3540,Z4642⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4730,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,(R u32 Z1420 32),(R u48 Z2461 48),Z3639⟩,⟨⟨(R Z374 u16 16),(R (R Z7074 u37 37) u101 101),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u96 Z1603 96),(R Z2861 u64 64),Z3866⟩,⟨⟨Z648,(R (R (R (R Z7661 u21 21) u37 37) u85 85) u101 101),Z648,Z648⟩,Z1963,Z3094,Z4158⟩,⟨Z1148,Z2217,Z3361,Z4422⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6775,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1463,(R (R (R Z2652 u36 36) u50 50) u51 51),Z3706⟩,⟨⟨(R u74 Z497 74),Z7158,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1652 96),(R u113 Z2924 113),Z3886⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z7741 u37 37) u101 101),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,(R (R Z2027 u101 101) u111 111),Z3139,Z4226⟩,⟨(R u32 Z1212 32),(R u48 Z2248 48),Z3437,Z4492⟩⟩,⟨⟨⟨Z270,Z6879,Z270,Z270⟩,(R u32 Z1523 32),Z2743,Z3765⟩,⟨⟨Z544,Z7360,Z544,Z544⟩,(R (R (R Z1789 u3 3) u36 36) u51 51),(R Z2993 u114 114),Z4026⟩,⟨⟨(R u18 Z897 18),(R (R Z7816 u37 37) u101 101),(R u18 Z897 18),(R u18 Z897 18)⟩,(R u112 (R u100 Z2073 100) 112),(R (R Z3205 u110 110) u128 128),Z4290⟩,⟨Z1250,Z2302,Z3489,Z4590⟩⟩,⟨⟨⟨Z315,(R (R Z6978 u21 21) u85 85),Z315,Z315⟩,Z1570,Z2796,Z3831⟩,⟨⟨Z599,(R (R Z7427 u21 21) u85 85),Z599,Z599⟩,(R u100 Z1859 100),(R Z3047 u115 115),Z4090⟩,⟨Z1034,(R Z2159 u10 10),Z3317,Z4354⟩,⟨(R u25 (R u19 Z1371 19) 25),(R u48 Z2362 48),Z3560,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5176,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,(R u32 Z1431 32),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3645⟩,⟨⟨(R Z379 u16 16),(R (R Z7114 u21 21) u85 85),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u96 Z1607 96),(R Z2866 u64 64),Z3874⟩,⟨⟨(R Z665 u73 73),(R (R (R (R Z7665 u21 21) u37 37) u85 85) u101 101),(R Z665 u73 73),(R Z665 u73 73)⟩,(R (R Z1972 u101 101) u110 110),(R Z3104 u128 128),Z4178⟩,⟨(R Z1172 u21 21),Z2225,Z3392,Z4442⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6822 u21 21) u85 85),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u25 Z1485 25),(R u100 Z2674 100),Z3718⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z7167,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2936 113),Z3974⟩,⟨⟨(R Z748 u16 16),(R (R Z7773 u37 37) u101 101),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u48 Z2038 48),Z3153,Z4242⟩,⟨(R u32 Z1219 32),(R u48 Z2261 48),Z3451,Z4506⟩⟩,⟨⟨⟨Z287,Z6897,Z287,Z287⟩,(R u32 Z1534 32),Z2750,Z3773⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z7370 u37 37) u101 101),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u100 Z1845 100),Z2999,Z4042⟩,⟨⟨(R u19 Z941 19),Z7837,(R u19 Z941 19),(R u19 Z941 19)⟩,Z2084,Z3211,Z4306⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z2340,Z3498,Z4606⟩⟩,⟨⟨⟨Z328,(R (R Z7009 u37 37) u101 101),Z328,Z328⟩,(R u32 Z1575 32),Z2807,Z3849⟩,⟨⟨(R u74 Z607 74),(R (R Z7464 u37 37) u101 101),(R u74 Z607 74),(R u74 Z607 74)⟩,(R u100 Z1865 100),Z3054,Z4106⟩,⟨(R (R Z1038 u82 82) u83 83),(R u74 Z2171 74),Z3325,Z4370⟩,⟨(R u19 Z1377 19),(R u48 Z2403 48),Z3596,Z4682⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z6719 u21 21) u85 85),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,(R u96 Z1445 96),(R u113 Z2519 113),Z3675⟩,⟨⟨Z389,Z7133,Z389,Z389⟩,(R u32 Z1633 32),Z2872,Z3878⟩,⟨⟨Z671,(R (R Z7676 u21 21) u85 85),Z671,Z671⟩,Z1977,Z3115,Z4194⟩,⟨(R (R Z1196 u83 83) u85 85),Z2235,Z3397,Z4458⟩⟩,⟨⟨⟨Z247,(R (R Z6840 u37 37) u101 101),Z247,Z247⟩,(R (R Z1513 u85 85) u89 89),(R u49 Z2686 49),Z3756⟩,⟨⟨Z512,(R (R (R (R Z7335 u21 21) u37 37) u85 85) u101 101),Z512,Z512⟩,Z1712,Z2962,Z3990⟩,⟨⟨Z764,(R (R Z7800 u37 37) u101 101),Z764,Z764⟩,(R u48 Z2050 48),(R Z3179 u64 64),Z4258⟩,⟨(R u96 Z1235 96),(R u112 Z2275 112),Z3458,Z4526⟩⟩,⟨⟨⟨(R Z296 u66 66),Z6930,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1548 96),Z2775,Z3799⟩,⟨⟨Z565,Z7381,Z565,Z565⟩,(R u100 Z1850 100),Z3018,Z4058⟩,⟨Z989,Z2110,Z3248,Z4322⟩,⟨(R u25 Z1314 25),(R (R Z2347 u101 101) u111 111),Z3505,Z4626⟩⟩,⟨⟨⟨Z341,Z7028,Z341,Z341⟩,(R u32 Z1579 32),(R Z2834 u115 115),Z3856⟩,⟨⟨Z621,(R (R Z7649 u21 21) u85 85),Z621,Z621⟩,(R u100 Z1869 100),Z3080,Z4122⟩,⟨(R u18 Z1114 18),(R u74 Z2182 74),Z3333,Z4390⟩,⟨(R (R Z1407 u83 83) u89 89),(R u48 Z2407 48),Z3616,Z4698⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z4718,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,(R u32 Z1414 32),(R u48 Z2456 48),Z3632⟩,⟨⟨(R Z352 u67 67),Z7064,(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1600 96),Z2840,Z3862⟩,⟨⟨Z638,(R (R Z7658 u21 21) u85 85),Z638,Z638⟩,(R Z1948 u37 37),Z3088,Z4142⟩,⟨(R (R Z1143 u82 82) u85 85),Z2205,Z3352,Z4410⟩⟩,⟨⟨⟨(R u100 Z187 100),Z6744,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u96 Z1456 96),(R (R (R Z2649 u36 36) u50 50) u51 51),Z3699⟩,⟨⟨(R Z403 u80 80),(R (R Z7149 u37 37) u101 101),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1645 96),(R Z2891 u128 128),Z3883⟩,⟨⟨(R u74 Z703 74),(R (R Z7683 u21 21) u85 85),(R u74 Z703 74),(R u74 Z703 74)⟩,Z2022,(R Z3131 u57 57),Z4212⟩,⟨(R u32 Z1206 32),(R Z2241 u111 111),Z3432,Z4482⟩⟩,⟨⟨⟨Z262,Z6871,Z262,Z262⟩,(R u32 Z1520 32),(R u113 Z2718 113),Z3762⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z7341 u21 21) u85 85),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R (R Z1763 u66 66) u114 114),Z2985,Z4014⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z7813 u37 37) u101 101),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u112 (R u100 Z2067 100) 112),Z3189,Z4278⟩,⟨(R u96 Z1244 96),(R u112 (R u100 Z2286 100) 112),Z3465,Z4542⟩⟩,⟨⟨⟨Z309,(R (R Z6975 u21 21) u85 85),Z309,Z309⟩,(R u96 Z1559 96),(R Z2785 u114 114),Z3828⟩,⟨⟨(R u74 Z593 74),(R (R Z7424 u21 21) u85 85),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u100 Z1856 100),Z3035,Z4078⟩,⟨(R u19 Z999 19),Z2136,(R (R Z3260 u111 111) u128 128),Z4342⟩,⟨Z1360,(R u48 Z2359 48),Z3553,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4996,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1424 32),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3641⟩,⟨⟨(R Z375 u16 16),(R (R (R (R Z7110 u21 21) u37 37) u85 85) u101 101),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u96 Z1604 96),(R Z2862 u64 64),Z3868⟩,⟨⟨Z653,(R (R (R (R Z7662 u21 21) u37 37) u85 85) u101 101),Z653,Z653⟩,Z1966,(R Z3099 u128 128),Z4166⟩,⟨(R u19 Z1154 19),Z2219,Z3372,Z4426⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6777,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1466,(R u100 Z2671 100),Z3708⟩,⟨⟨(R u74 Z498 74),Z7159,(R u74 Z498 74),(R u74 Z498 74)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u113 Z2927 113),Z3915⟩,⟨⟨Z724,(R (R Z7747 u37 37) u101 101),Z724,Z724⟩,(R (R Z2029 u101 101) u111 111),Z3141,Z4230⟩,⟨(R u32 Z1215 32),(R u48 Z2249 48),Z3439,Z4494⟩⟩,⟨⟨⟨Z272,(R (R Z6889 u21 21) u85 85),Z272,Z272⟩,(R u32 Z1530 32),Z2744,Z3767⟩,⟨⟨Z545,(R (R Z7362 u37 37) u101 101),Z545,Z545⟩,(R (R Z1791 u3 3) u51 51),(R Z2994 u114 114),Z4030⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u50 50),(R (R Z7817 u37 37) u101 101),(R (R u18 (R Z906 u17 17) 18) u50 50),(R (R u18 (R Z906 u17 17) 18) u50 50)⟩,(R u112 (R u100 Z2074 100) 112),(R (R Z3207 u110 110) u128 128),Z4294⟩,⟨(R u25 Z1255 25),Z2308,Z3493,Z4594⟩⟩,⟨⟨⟨Z316,(R (R Z6979 u21 21) u85 85),Z316,Z316⟩,Z1572,Z2797,Z3832⟩,⟨⟨Z600,(R (R Z7429 u21 21) u85 85),Z600,Z600⟩,(R u100 Z1860 100),(R Z3049 u115 115),Z4094⟩,⟨Z1035,(R Z2162 u10 10),Z3318,Z4358⟩,⟨(R u25 (R u19 Z1374 19) 25),(R u48 Z2363 48),Z3561,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z5587,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,(R u32 Z1432 32),(R u113 Z2516 113),Z3649⟩,⟨⟨Z380,(R (R Z7115 u21 21) u85 85),Z380,Z380⟩,(R u96 Z1608 96),Z2867,Z3875⟩,⟨⟨(R Z666 u73 73),(R (R (R (R Z7666 u21 21) u37 37) u85 85) u101 101),(R Z666 u73 73),(R Z666 u73 73)⟩,(R (R Z1974 u101 101) u110 110),Z3105,Z4182⟩,⟨Z1184,Z2229,Z3393,Z4446⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6823 u21 21) u85 85),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1490 u21 21),(R (R Z2676 u114 114) u115 115),Z3719⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z7168,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u113 (R u65 Z1695 65) 113),Z2946,Z3978⟩,⟨⟨(R Z749 u16 16),(R (R Z7774 u37 37) u101 101),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u48 Z2039 48),Z3156,Z4246⟩,⟨(R u32 Z1221 32),(R u112 Z2269 112),Z3452,Z4510⟩⟩,⟨⟨⟨Z293,Z6899,Z293,Z293⟩,(R u32 Z1535 32),Z2754,Z3774⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z7374 u37 37) u101 101),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u100 Z1846 100),Z3005,Z4046⟩,⟨⟨(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),Z7838,(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51)⟩,(R (R Z2107 u9 9) u57 57),(R Z3234 u64 64),Z4310⟩,⟨Z1307,(R (R (R Z2342 u101 101) u110 110) u111 111),Z3500,Z4610⟩⟩,⟨⟨⟨Z334,(R (R Z7015 u37 37) u101 101),Z334,Z334⟩,(R u32 Z1576 32),Z2821,Z3852⟩,⟨⟨Z611,Z7480,Z611,Z611⟩,(R u100 Z1866 100),(R Z3075 u64 64),Z4110⟩,⟨(R (R Z1039 u82 82) u83 83),(R u74 Z2172 74),Z3326,Z4374⟩,⟨(R u19 Z1380 19),(R u48 Z2404 48),Z3613,Z4686⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u3 3) u36 36),Z6721,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,(R u96 Z1446 96),(R u113 Z2520 113),Z3679⟩,⟨⟨Z391,Z7141,Z391,Z391⟩,(R u32 Z1636 32),Z2876,Z3879⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R (R Z7678 u21 21) u85 85),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,Z1996,Z3120,Z4198⟩,⟨(R (R Z1197 u83 83) u85 85),(R Z2236 u111 111),Z3424,Z4462⟩⟩,⟨⟨⟨Z250,(R (R Z6857 u37 37) u101 101),Z250,Z250⟩,(R (R Z1514 u85 85) u89 89),(R u49 Z2692 49),Z3758⟩,⟨⟨Z518,(R (R Z7336 u21 21) u85 85),Z518,Z518⟩,(R (R Z1735 u36 36) u50 50),Z2965,Z3994⟩,⟨⟨Z767,(R (R Z7801 u37 37) u101 101),Z767,Z767⟩,(R u112 Z2058 112),(R Z3180 u64 64),Z4260⟩,⟨(R u96 Z1236 96),(R u112 (R u100 Z2279 100) 112),Z3460,Z4530⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z6934 u21 21) u85 85),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1549 96),Z2780,Z3806⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z7386,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,(R u100 Z1851 100),(R (R Z3023 u51 51) u57 57),Z4062⟩,⟨(R u19 (R u18 Z990 18) 19),(R Z2131 u73 73),Z3250,Z4326⟩,⟨(R u25 (R u18 Z1316 18) 25),(R u48 Z2349 48),Z3506,Z4630⟩⟩,⟨⟨⟨Z346,Z7029,Z346,Z346⟩,(R u32 Z1580 32),(R Z2835 u115 115),Z3858⟩,⟨⟨Z622,(R (R Z7651 u21 21) u85 85),Z622,Z622⟩,(R u100 Z1870 100),Z3081,Z4126⟩,⟨(R Z1119 u21 21),(R Z2183 u110 110),Z3335,Z4394⟩,⟨(R (R Z1408 u83 83) u89 89),(R u48 Z2408 48),Z3617,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4722,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1418 32),(R u48 Z2457 48),Z3633⟩,⟨⟨Z353,Z7066,Z353,Z353⟩,(R u96 Z1601 96),Z2841,Z3863⟩,⟨⟨(R Z644 u9 9),(R (R Z7659 u21 21) u85 85),(R Z644 u9 9),(R Z644 u9 9)⟩,Z1950,Z3092,Z4146⟩,⟨(R (R Z1144 u82 82) u85 85),Z2209,Z3357,Z4414⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z6771 u37 37) u101 101),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1457 96),(R (R Z2650 u50 50) u51 51),Z3703⟩,⟨⟨(R Z404 u80 80),(R (R Z7150 u37 37) u101 101),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1648 96),(R Z2892 u128 128),Z3884⟩,⟨⟨Z705,(R (R Z7687 u21 21) u85 85),Z705,Z705⟩,(R (R Z2024 u101 101) u111 111),Z3134,Z4218⟩,⟨(R u32 Z1209 32),Z2242,Z3434,Z4486⟩⟩,⟨⟨⟨Z263,Z6872,Z263,Z263⟩,(R u32 Z1521 32),Z2734,Z3763⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7342 u21 21) u85 85),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1765,Z2988,Z4018⟩,⟨⟨(R u18 Z894 18),(R (R Z7814 u37 37) u101 101),(R u18 Z894 18),(R u18 Z894 18)⟩,(R u112 Z2070 112),Z3191,Z4282⟩,⟨(R u96 Z1245 96),(R u112 Z2287 112),Z3467,Z4546⟩⟩,⟨⟨⟨Z310,(R (R Z6976 u21 21) u85 85),Z310,Z310⟩,(R u96 Z1560 96),Z2787,Z3829⟩,⟨⟨(R u74 Z594 74),(R (R Z7425 u21 21) u85 85),(R u74 Z594 74),(R u74 Z594 74)⟩,(R u100 Z1857 100),Z3044,Z4080⟩,⟨(R u18 Z1005 18),Z2138,(R (R Z3261 u111 111) u128 128),Z4346⟩,⟨(R u25 (R u19 Z1362 19) 25),(R u48 Z2360 48),Z3555,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5158,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,(R u32 Z1426 32),(R u112 Z2481 112),Z3642⟩,⟨⟨(R Z377 u16 16),(R (R Z7111 u21 21) u85 85),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u96 Z1605 96),(R Z2864 u64 64),Z3869⟩,⟨⟨Z654,(R (R (R (R Z7663 u21 21) u37 37) u85 85) u101 101),Z654,Z654⟩,Z1969,(R Z3101 u128 128),Z4170⟩,⟨(R u19 Z1165 19),Z2223,Z3378,Z4434⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z6820 u21 21) u85 85),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u25 Z1473 25),Z2672,Z3710⟩,⟨⟨(R u74 Z501 74),Z7160,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2930 113),Z3923⟩,⟨⟨Z735,(R (R Z7770 u37 37) u101 101),Z735,Z735⟩,Z2030,Z3147,Z4234⟩,⟨(R u32 Z1216 32),(R u48 Z2254 48),Z3446,Z4498⟩⟩,⟨⟨⟨Z275,Z6895,Z275,Z275⟩,(R u32 Z1532 32),Z2748,Z3769⟩,⟨⟨Z548,Z7364,Z548,Z548⟩,(R u100 Z1796 100),(R Z2996 u114 114),Z4034⟩,⟨⟨(R (R u18 (R Z907 u17 17) 18) u50 50),Z7828,(R (R u18 (R Z907 u17 17) 18) u50 50),(R (R u18 (R Z907 u17 17) 18) u50 50)⟩,(R u112 Z2076 112),(R (R Z3208 u110 110) u128 128),Z4298⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z2314,Z3495,Z4598⟩⟩,⟨⟨⟨Z320,(R (R Z6993 u37 37) u101 101),Z320,Z320⟩,(R u32 Z1573 32),Z2802,Z3847⟩,⟨⟨(R u74 Z605 74),(R (R Z7430 u21 21) u85 85),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u100 Z1863 100),(R Z3051 u115 115),Z4098⟩,⟨(R (R Z1036 u82 82) u83 83),(R u74 Z2166 74),Z3319,Z4362⟩,⟨(R u25 (R u19 Z1375 19) 25),(R u48 Z2364 48),Z3589,Z4674⟩⟩⟩,⟨⟨⟨⟨Z141,Z5597,Z141,Z141⟩,(R u96 Z1440 96),(R u113 Z2517 113),Z3651⟩,⟨⟨Z382,(R (R Z7117 u21 21) u85 85),Z382,Z382⟩,(R u32 Z1627 32),Z2869,Z3876⟩,⟨⟨(R Z669 u73 73),(R (R Z7672 u21 21) u85 85),(R Z669 u73 73),(R Z669 u73 73)⟩,(R (R Z1975 u101 101) u110 110),Z3109,Z4186⟩,⟨Z1194,Z2230,Z3394,Z4450⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6825 u21 21) u85 85),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1502,Z2681,Z3733⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R Z7295 u21 21) u85 85),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u113 (R u65 Z1701 65) 113),Z2958,Z3982⟩,⟨⟨Z761,Z7776,Z761,Z761⟩,(R u48 Z2044 48),Z3157,Z4250⟩,⟨(R u96 Z1229 96),(R u112 (R u100 Z2273 100) 112),Z3455,Z4518⟩⟩,⟨⟨⟨(R Z294 u66 66),Z6925,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u96 Z1546 96),Z2768,Z3793⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z7375 u37 37) u101 101),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R u100 Z1847 100),Z3006,Z4050⟩,⟨(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),(R (R Z2108 u9 9) u57 57),(R Z3235 u64 64),Z4314⟩,⟨(R u25 (R u18 Z1309 18) 25),(R (R (R Z2343 u101 101) u110 110) u111 111),Z3501,Z4614⟩⟩,⟨⟨⟨Z335,Z7017,Z335,Z335⟩,(R u32 Z1577 32),Z2822,Z3854⟩,⟨⟨(R Z616 u80 80),(R (R (R (R Z7644 u21 21) u37 37) u85 85) u101 101),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u100 Z1867 100),(R Z3077 u64 64),Z4114⟩,⟨Z1095,(R u74 Z2177 74),Z3327,Z4378⟩,⟨Z1396,(R u48 Z2405 48),Z3614,Z4690⟩⟩⟩,⟨⟨⟨⟨Z184,Z6726,Z184,Z184⟩,(R u96 Z1450 96),(R (R (R u113 Z2521 113) u114 114) u115 115),Z3680⟩,⟨⟨Z392,(R (R Z7145 u37 37) u101 101),Z392,Z392⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),Z2878,Z3880⟩,⟨⟨(R Z695 u16 16),(R (R Z7680 u21 21) u85 85),(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z2001 u37 37),Z3121,Z4202⟩,⟨(R (R Z1200 u83 83) u85 85),(R Z2237 u111 111),Z3427,Z4466⟩⟩,⟨⟨⟨Z251,(R (R Z6859 u37 37) u101 101),Z251,Z251⟩,(R (R Z1517 u85 85) u89 89),(R (R Z2705 u21 21) u37 37),Z3759⟩,⟨⟨Z519,(R (R Z7337 u21 21) u85 85),Z519,Z519⟩,(R (R Z1736 u36 36) u50 50),(R (R Z2970 u50 50) u57 57),Z3998⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z7804 u37 37) u101 101),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R u112 (R u100 Z2061 100) 112),(R Z3181 u64 64),Z4262⟩,⟨(R u96 Z1238 96),(R u112 Z2280 112),Z3462,Z4534⟩⟩,⟨⟨⟨Z300,(R (R Z6972 u21 21) u85 85),Z300,Z300⟩,(R u96 Z1556 96),(R Z2781 u114 114),Z3823⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z7393,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,(R u100 Z1852 100),(R (R Z3025 u51 51) u57 57),Z4066⟩,⟨(R u19 (R u18 Z991 18) 19),(R Z2133 u73 73),Z3252,Z4334⟩,⟨(R u74 Z1349 74),(R u48 Z2350 48),Z3527,Z4634⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z7056 u21 21) u85 85),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u32 Z1581 32),(R Z2836 u115 115),Z3859⟩,⟨⟨Z632,(R (R (R (R Z7652 u21 21) u37 37) u85 85) u101 101),Z632,Z632⟩,Z1924,Z3082,Z4130⟩,⟨Z1137,Z2189,Z3337,Z4398⟩,⟨(R (R Z1410 u83 83) u89 89),(R u48 Z2409 48),Z3618,Z4706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4726,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u32 Z1419 32),(R u48 Z2458 48),Z3637⟩,⟨⟨Z354,(R (R Z7070 u21 21) u85 85),Z354,Z354⟩,(R u96 Z1602 96),Z2853,Z3864⟩,⟨⟨Z647,(R (R (R (R Z7660 u21 21) u37 37) u85 85) u101 101),Z647,Z647⟩,Z1962,Z3093,Z4154⟩,⟨(R (R Z1146 u82 82) u85 85),Z2212,Z3359,Z4418⟩⟩,⟨⟨⟨Z194,Z6773,Z194,Z194⟩,(R u96 Z1458 96),(R (R (R Z2651 u36 36) u50 50) u51 51),Z3704⟩,⟨⟨(R Z405 u80 80),(R (R Z7151 u37 37) u101 101),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1649 96),(R u113 Z2921 113),Z3885⟩,⟨⟨(R u74 Z714 74),(R (R Z7733 u37 37) u101 101),(R u74 Z714 74),(R u74 Z714 74)⟩,(R (R Z2025 u101 101) u111 111),Z3135,Z4222⟩,⟨(R u32 Z1210 32),(R u48 Z2243 48),Z3436,Z4490⟩⟩,⟨⟨⟨Z267,Z6878,Z267,Z267⟩,(R u32 Z1522 32),Z2742,Z3764⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7354 u37 37) u101 101),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R (R Z1788 u3 3) u36 36) u51 51),Z2991,Z4022⟩,⟨⟨(R u18 Z895 18),(R (R Z7815 u37 37) u101 101),(R u18 Z895 18),(R u18 Z895 18)⟩,(R u112 Z2071 112),Z3193,Z4286⟩,⟨(R u96 Z1247 96),Z2295,Z3488,Z4550⟩⟩,⟨⟨⟨Z314,(R (R Z6977 u21 21) u85 85),Z314,Z314⟩,(R u96 Z1561 96),Z2795,Z3830⟩,⟨⟨(R u74 Z595 74),(R (R (R (R Z7426 u21 21) u37 37) u85 85) u101 101),(R u74 Z595 74),(R u74 Z595 74)⟩,(R u100 Z1858 100),(R Z3046 u115 115),Z4086⟩,⟨Z1008,Z2144,(R (R Z3262 u111 111) u128 128),Z4350⟩,⟨(R u19 Z1368 19),(R u48 Z2361 48),Z3559,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5163,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1430 32),(R (R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112) u128 128),Z3644⟩,⟨⟨(R Z378 u16 16),(R (R Z7113 u21 21) u85 85),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u96 Z1606 96),(R Z2865 u64 64),Z3872⟩,⟨⟨Z660,(R (R (R (R Z7664 u21 21) u37 37) u85 85) u101 101),Z660,Z660⟩,(R (R Z1971 u101 101) u110 110),(R Z3103 u128 128),Z4174⟩,⟨(R u19 Z1167 19),Z2224,Z3385,Z4438⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),(R (R (R (R Z6821 u21 21) u37 37) u85 85) u101 101),(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,(R u25 Z1479 25),(R u100 Z2673 100),Z3716⟩,⟨⟨(R u74 Z504 74),Z7163,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2933 113),Z3951⟩,⟨⟨(R Z747 u16 16),(R (R Z7772 u37 37) u101 101),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u48 Z2032 48),Z3152,Z4238⟩,⟨(R u32 Z1218 32),(R u48 Z2255 48),Z3449,Z4502⟩⟩,⟨⟨⟨Z282,Z6896,Z282,Z282⟩,(R u32 Z1533 32),Z2749,Z3771⟩,⟨⟨Z557,Z7369,Z557,Z557⟩,(R (R Z1817 u67 67) u115 115),(R Z2997 u114 114),Z4038⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u50 50),Z7832,(R (R u18 (R Z908 u17 17) 18) u50 50),(R (R u18 (R Z908 u17 17) 18) u50 50)⟩,Z2083,(R (R Z3210 u110 110) u128 128),Z4302⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R Z2319 u37 37),Z3496,Z4602⟩⟩,⟨⟨⟨(R Z326 u3 3),Z6996,(R Z326 u3 3),(R Z326 u3 3)⟩,(R u32 Z1574 32),Z2803,Z3848⟩,⟨⟨(R u74 Z606 74),(R (R Z7432 u21 21) u85 85),(R u74 Z606 74),(R u74 Z606 74)⟩,(R u100 Z1864 100),Z3052,Z4102⟩,⟨(R (R Z1037 u82 82) u83 83),Z2170,Z3323,Z4366⟩,⟨(R u25 Z1376 25),(R u48 Z2402 48),Z3595,Z4678⟩⟩⟩,⟨⟨⟨⟨Z158,Z5800,Z158,Z158⟩,(R u96 Z1444 96),(R u113 Z2518 113),Z3671⟩,⟨⟨Z386,(R (R Z7129 u37 37) u101 101),Z386,Z386⟩,(R u32 Z1629 32),Z2870,Z3877⟩,⟨⟨(R Z670 u73 73),(R (R Z7673 u21 21) u85 85),(R Z670 u73 73),(R Z670 u73 73)⟩,(R Z1976 u110 110),Z3114,Z4190⟩,⟨(R (R Z1195 u83 83) u85 85),Z2231,Z3395,Z4454⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),(R (R Z6827 u21 21) u85 85),(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,Z1508,(R u49 Z2682 49),Z3735⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R Z7334 u21 21) u85 85),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u113 (R u65 Z1705 65) 113),Z2959,Z3986⟩,⟨⟨Z762,Z7792,Z762,Z762⟩,(R u48 Z2045 48),Z3158,Z4254⟩,⟨(R u96 Z1232 96),(R u112 Z2274 112),Z3456,Z4522⟩⟩,⟨⟨⟨(R Z295 u66 66),Z6927,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1547 96),Z2774,Z3794⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z7377,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R u100 Z1848 100),Z3009,Z4054⟩,⟨(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),(R (R Z2109 u9 9) u57 57),(R Z3236 u64 64),Z4318⟩,⟨(R u25 (R u18 Z1312 18) 25),(R (R (R Z2345 u101 101) u110 110) u111 111),Z3503,Z4618⟩⟩,⟨⟨⟨Z336,Z7022,Z336,Z336⟩,(R u32 Z1578 32),Z2833,Z3855⟩,⟨⟨Z618,(R (R Z7645 u21 21) u85 85),Z618,Z618⟩,(R u100 Z1868 100),(R Z3078 u64 64),Z4118⟩,⟨(R u18 Z1107 18),(R u74 Z2178 74),Z3328,Z4386⟩,⟨Z1405,(R u48 Z2406 48),Z3615,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z6732,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u96 Z1451 96),Z2628,Z3684⟩,⟨⟨Z398,(R (R Z7147 u37 37) u101 101),Z398,Z398⟩,(R u96 Z1643 96),Z2879,Z3881⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R (R Z7681 u21 21) u85 85),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,Z2010,Z3125,Z4206⟩,⟨Z1201,(R Z2238 u111 111),Z3428,Z4470⟩⟩,⟨⟨⟨Z257,(R (R Z6860 u37 37) u101 101),Z257,Z257⟩,(R (R Z1518 u85 85) u89 89),(R u113 Z2708 113),Z3760⟩,⟨⟨Z522,(R (R Z7339 u21 21) u85 85),Z522,Z522⟩,(R Z1737 u50 50),(R (R Z2971 u50 50) u57 57),Z4002⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z7806 u37 37) u101 101),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u112 Z2064 112),(R Z3182 u64 64),Z4266⟩,⟨(R u96 Z1241 96),(R u112 Z2281 112),Z3463,Z4536⟩⟩,⟨⟨⟨Z303,(R (R Z6973 u21 21) u85 85),Z303,Z303⟩,(R u96 Z1557 96),(R Z2782 u114 114),Z3826⟩,⟨⟨(R Z590 u16 16),Z7395,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u100 Z1853 100),Z3031,Z4070⟩,⟨(R u19 (R u18 Z992 18) 19),(R Z2134 u73 73),Z3255,Z4336⟩,⟨(R u74 Z1352 74),(R u48 Z2351 48),Z3534,Z4638⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R Z7060 u37 37) u101 101),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u32 Z1582 32),(R Z2838 u115 115),Z3860⟩,⟨⟨Z633,(R (R Z7653 u21 21) u85 85),Z633,Z633⟩,Z1937,Z3086,Z4134⟩,⟨Z1141,Z2203,Z3339,Z4402⟩,⟨(R (R Z1412 u83 83) u89 89),(R u48 Z2410 48),Z3619,Z4710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23102 ok23102)
