import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s27771 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 6420241643651337650206) (lf 1138821) (lf 1138821)) (node (lf 942133) (lf 1157516374705487908) (lf 942133) (lf 942133)) (node (lf 119311307530437) (lf 8781388847497343172622) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854496202495295672) (lf 1071965570347876394) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 43432789811215) (lf 8043708252224643252268) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091053) (lf 1157555961688080488) (lf 16980091053) (lf 16980091053)) (node (lf 122610245001371) (lf 108862657576996) (lf 122610245001371) (lf 122610245001371)) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 8855364999165921312826) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1646665) (lf 1107960283043020808) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 882795697253416996) (lf 2105565) (lf 2105565)) (lf 3506497)) (node (node (lf 128104447385737) (lf 1157503178955145228) (lf 128104447385737) (lf 128104447385737)) (node (lf 990906280989720716) (lf 7305658327697637818380) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114718415) (lf 8560172045895129923620) (lf 17114718415) (lf 17114718415)) (lf 3506545))) (node (node (node (lf 92918464454789) (lf 9150368779262130241576) (lf 92918464454789) (lf 92918464454789)) (node (lf 1098981675520925860) (lf 1157555957258895398) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12618104422856315822150) (lf 1107963581577904142) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 67627146502203) (lf 1126035154961088554) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 927837190414786698) (lf 8855274920576303972398) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 17114325175) (lf 8781280757807751200776) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 135251071254566) (lf 8389369933) (lf 8389369933)) (lf 3457297)) (node (node (lf 1319071) (lf 9150512912042392404040) (lf 1319071) (lf 1319071)) (node (lf 114912455614601) (lf 9003083039456151584776) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958055) (lf 108861986488362) (lf 1958055) (lf 1958055)) (lf 3162443)) (node (node (lf 3020251149) (lf 738678859104550926) (lf 3020251149) (lf 3020251149)) (node (lf 114912858300559) (lf 8781532961585907662860) (lf 114912858300559) (lf 114912858300559)) (node (lf 1007731) (lf 1044950573277577252) (lf 1007731) (lf 1007731)) (lf 3244411))) (node (node (node (lf 13624254603) (lf 9298239969427482083368) (lf 13624254603) (lf 13624254603)) (node (lf 8120639513) (lf 1157533969039278148) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 8781559984283183562766) (lf 5973401673) (lf 5973401673)) (node (lf 139104664395965) (lf 1071972173323550790) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7674638256168252833928) (lf 9150548926545760272430) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2105529) (lf 14093975560) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 134153572876356) (lf 6376087583) (lf 6376087583)) (lf 3473695)) (node (node (lf 1368103) (lf 9372026966613175435342) (lf 1368103) (lf 1368103)) (node (lf 1486246157188956235) (lf 10335911948) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1117024664621220008) (lf 1107994370320023622) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3539291)) (node (node (lf 34637770743823) (lf 1157555955648282638) (lf 34637770743823) (lf 34637770743823)) (node (lf 1712209) (lf 9076897039547911536652) (lf 1712209) (lf 1712209)) (node (lf 138554908508340) (lf 7305793449980110340134) (lf 138554908508340) (lf 138554908508340)) (lf 7379409277394614468624))) (node (node (node (lf 86321394720901) (lf 7896017206044386557996) (lf 86321394720901) (lf 86321394720901)) (node (lf 137451705688218) (lf 1157560357452955718) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711885001) (lf 9224480000436622770190) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099733975230) (lf 9224480033421971603530) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 972878685320454280) (lf 9150422830154240180278) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 954875284611965060) (lf 7231862342004387381256) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 17114587295) (lf 15570976872) (lf 17114587295) (lf 17114587295)) (lf 3522857)) (node (node (lf 57727112241161) (lf 9127862280) (lf 57727112241161) (lf 57727112241161)) (node (lf 5167996941) (lf 882790198755753996) (lf 5167996941) (lf 5167996941)) (node (lf 1639378441600843852) (lf 747687700915863588) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3211625)) (node (node (lf 7583703087) (lf 17248878696) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 747682210068611086) (lf 16174948557) (lf 16174948557)) (node (lf 16577650871) (lf 1071972171176067110) (lf 16577650871) (lf 16577650871)) (lf 6641602569237720039448)))) (node (node (node (node (lf 13221568645) (lf 7379481342685233922078) (lf 13221568645) (lf 13221568645)) (node (lf 1378164162030911540) (lf 1157536165915082788) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 134704470319301) (lf 7231871352502177021966) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827377979483) (lf 1098989367538040874) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1216014783430656015) (lf 9372026947921477763116) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4228341791) (lf 1157560360137310318) (lf 4228341791) (lf 4228341791)) (node (lf 138003407790235) (lf 130852890460196) (lf 138003407790235) (lf 138003407790235)) (lf 3383707)) (node (node (lf 10551960982613844549646) (lf 9298140900131284402234) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 57729259986953) (lf 8560172030501967134728) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777825) (lf 1107975678622351396) (lf 1777825) (lf 1777825)) (lf 3195205)) (node (node (lf 8560118009301034107016) (lf 738667307118895116) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 52232104534087) (lf 8781397853597086302220) (lf 52232104534087) (lf 52232104534087)) (node (lf 1144046262788145326) (lf 7453376408669798318116) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3309941))) (node (node (node (lf 110512261111941) (lf 8855256902879259574312) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416639143) (lf 141300398063658) (lf 12416639143) (lf 12416639143)) (node (lf 14564384967) (lf 945863683417341966) (lf 14564384967) (lf 14564384967)) (node (lf 140204713140443) (lf 9002902928456405270596) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 9346855575561) (lf 7600959373956556062766) (lf 9346855575561) (lf 9346855575561)) (node (lf 96718788214909369626001440) (lf 7231763262812585050120) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 13556596778) (lf 14832853197) (lf 14832853197)) (lf 3424537)) (node (node (lf 1351717) (lf 9372026963314640552008) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 693632417335984140) (lf 128107668906181) (lf 128107668906181)) (node (lf 1108016365787725990) (lf 135250265948202) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3342667)) (node (node (lf 846773498580074636) (lf 141296773971982) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 113813078204559) (lf 9002902897670079692812) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 9076843009546522525732) (lf 66528305913909) (lf 66528305913909)) (lf 3375485))) (node (node (node (lf 909811796654784651) (lf 6641611587432091074604) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 12416622745) (lf 115461875310660) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 1044950571801182222) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609204125884) (lf 9003056051943247773766) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14429905055) (lf 9150666020136072118318) (lf 14429905055) (lf 14429905055)) (node (lf 9445588753034933305504) (lf 135249057988616) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 14094483526) (lf 8523604047) (lf 8523604047)) (lf 3195173)) (node (node (lf 161631833489447) (lf 9372081013107238862932) (lf 161631833489447) (lf 161631833489447)) (node (lf 120410282221707) (lf 107761535320076) (lf 120410282221707) (lf 120410282221707)) (node (lf 876587) (lf 130855977828462) (lf 876587) (lf 876587)) (lf 3440993)) (node (node (lf 91277957943850287122137102) (lf 1157562552718147598) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465169) (lf 91268994875406) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511223) (lf 8781532975879558823974) (lf 69827109511223) (lf 69827109511223)) (lf 8043555114444149587984))) (node (node (node (lf 112711552868493) (lf 9297969755648862617644) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107771) (lf 1044946175029739594) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 13154598980) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 1108016364310675566) (lf 1056895) (lf 1056895))) (node (node (lf 120409073868939) (lf 9371864823832450269238) (lf 120409073868939) (lf 120409073868939)) (node (lf 1630279) (lf 9224110701968642834440) (lf 1630279) (lf 1630279)) (node (lf 761945) (lf 16778936442) (lf 761945) (lf 761945)) (lf 3309867)) (node (node (lf 89462576903014139050622984) (lf 88519813185544) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912724082885) (lf 1071941383105658892) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 945847192219074596) (lf 1957999) (lf 1957999)) (lf 3178861)) (node (node (lf 7583703057) (lf 141298385502246) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 115459056844814) (lf 16174948497) (lf 16174948497)) (node (lf 66528440295513) (lf 9003083055948826001446) (lf 66528440295513) (lf 66528440295513)) (lf 9372080980121890029592)))) (node (node (node (node (lf 882795696314450053) (lf 9372080983420424912926) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11363716799950966136868) (lf 1157560355171254308) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 990910679573217476) (lf 8781397854696597929998) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 68727732002875) (lf 134154512400426) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 96217938927759) (lf 7600878309163263246382) (lf 96217938927759) (lf 96217938927759)) (node (lf 8523341879) (lf 1157562559697469558) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029609626) (lf 11140415526) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244301)) (node (node (lf 12819095695) (lf 9372026955618059157562) (lf 12819095695) (lf 12819095695)) (node (lf 57730333745161) (lf 8781541966586139164680) (lf 57730333745161) (lf 57730333745161)) (node (lf 942187) (lf 891803996019802150) (lf 942187) (lf 942187)) (lf 3162439)) (node (node (lf 1342130966965354539) (lf 1157536164304470028) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 61028197556239) (lf 882782497342308364) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153054011731804368) (lf 9002902910864219226148) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3375481))) (node (node (node (lf 110512261243017) (lf 9150422822457658785832) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825655849) (lf 14094180394) (lf 3825655849) (lf 3825655849)) (node (lf 14967038163) (lf 9076680867865308987406) (lf 14967038163) (lf 14967038163)) (node (lf 1144052860663316666) (lf 1071972173189333060) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 97316511015053) (lf 8855355985369596788782) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564833) (lf 8559928836122088685576) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 16375513130) (lf 16980353237) (lf 16980353237)) (lf 3391773)) (node (node (lf 160532187676709) (lf 8855365009061525962828) (lf 160532187676709) (lf 160532187676709)) (node (lf 7969930299079227113608) (lf 7231763265011608305676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 1044942876025094212) (lf 62129453998121) (lf 62129453998121)) (lf 3391829)) (node (node (lf 103365704188044) (lf 909815644944941070) (lf 103365704188044) (lf 103365704188044)) (node (lf 122609439662223) (lf 9224281840953506480140) (lf 122609439662223) (lf 122609439662223)) (node (lf 13724918087124272185396) (lf 9224471005331995918372) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3359103))) (node (node (node (lf 42334217707533) (lf 9297942734051098345516) (lf 42334217707533) (lf 42334217707533)) (node (lf 1531963) (lf 1157560357318737988) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 1126015365093998606) (lf 8120901657) (lf 8120901657)) (node (lf 69826975227999) (lf 1044950575827714122) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14362787998) (lf 9372080992216517935150) (lf 14362787998) (lf 14362787998)) (node (lf 178125984563269) (lf 84671522488328) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070927) (lf 135253218738246) (lf 14967070927) (lf 14967070927)) (lf 3326245)) (node (node (lf 12282306727) (lf 9372081016405773746266) (lf 12282306727) (lf 12282306727)) (node (lf 119860459298954) (lf 127552744914956) (lf 119860459298954) (lf 119860459298954)) (node (lf 8255266891) (lf 1108013062017695848) (lf 8255266891) (lf 8255266891)) (lf 3539297)) (node (node (lf 131403384938639) (lf 17248321572) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965257) (lf 111060204470286) (lf 7583965257) (lf 7583965257)) (node (lf 65428660084791) (lf 8781541983078813581350) (lf 65428660084791) (lf 65428660084791)) (lf 7600842263873569800208))) (node (node (node (lf 6346382602072256233604) (lf 7379535393577343860780) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12685107381) (lf 1157562556744679498) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 15570518120) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105599) (lf 1126035160866701430) (lf 2105599) (lf 2105599))) (node (node (lf 981886983818403978) (lf 9372080996614564446262) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 179225630408775) (lf 945847190340026376) (lf 179225630408775) (lf 179225630408775)) (node (lf 106390194915959185433296928) (lf 134156391448686) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326259)) (node (node (lf 101716168335525) (lf 1157533965012746248) (lf 101716168335525) (lf 101716168335525)) (node (lf 121509793849485) (lf 6125057699778824273932) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574767) (lf 9224119724561060380708) (lf 69826572574767) (lf 69826572574767)) (lf 3285391)) (node (node (lf 16174686381) (lf 141300801421386) (lf 16174686381) (lf 16174686381)) (node (lf 14631469267) (lf 1125984578768420878) (lf 14631469267) (lf 14631469267)) (node (lf 113643749955258445145505848) (lf 909834881834975274) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9371720694350722990108)))) (node (node (node (node (lf 40134926016521) (lf 7379481348182792060968) (lf 40134926016521) (lf 40134926016521)) (node (lf 1098981675520925860) (lf 1157536166049300518) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1761367) (lf 909805195020812302) (lf 1761367) (lf 1761367)) (node (lf 69827243630683) (lf 1099009158747635754) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 113810124955787) (lf 7379535394676855488558) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819325087) (lf 7231754255613330292744) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 14094221350) (lf 8389369947) (lf 8389369947)) (lf 3244303)) (node (node (lf 270367) (lf 8855355999663247949896) (lf 270367) (lf 270367)) (node (lf 114912455614661) (lf 1044950571398529032) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908935) (lf 1098969578879221798) (lf 1908935) (lf 1908935)) (lf 3342663)) (node (node (lf 3288703019) (lf 1157555955514064908) (lf 3288703019) (lf 3288703019)) (node (lf 100949364644900102929465358) (lf 1125976880844193804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255348851) (lf 8560199067492894195748) (lf 8255348851) (lf 8255348851)) (lf 3473785))) (node (node (node (lf 900812294652502148) (lf 9371846801737359360040) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825639449) (lf 141303216980010) (lf 3825639449) (lf 3825639449)) (node (lf 14967038151) (lf 8781541969884674048014) (lf 14967038151) (lf 14967038151)) (node (lf 8389615733) (lf 945866985710370886) (lf 8389615733) (lf 8389615733))) (node (node (lf 6493974569610265067656) (lf 9150512897748741242926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1548449) (lf 9127149576) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 111063828348996) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 98967590600869) (lf 9372062994310682837068) (lf 98967590600869) (lf 98967590600869)) (node (lf 8560262142083443753096) (lf 8559928838321111941132) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621357445551554600) (lf 115462009733190) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3539287)) (node (node (lf 61026184060971) (lf 115458251431950) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781587041621250719886) (lf 1108000966450266124) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 138555110105300) (lf 909818389160345638) (lf 138555110105300) (lf 138555110105300)) (lf 3473791))) (node (node (node (lf 1207006484530167821) (lf 7379508371979579588652) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 104466222637210) (lf 1044943976006484038) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384921) (lf 9003083042754686468110) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711701987074490430) (lf 9076843030437243453514) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10330573028833030774792) (lf 9372026952319524274228) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 112713432342661) (lf 1071941382837223432) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587351) (lf 130855440597066) (lf 17114587351) (lf 17114587351)) (lf 3260711)) (node (node (lf 31338833174565) (lf 9372081032898448162936) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688581) (lf 137448349712396) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389533773) (lf 1126030759062093934) (lf 8389533773) (lf 8389533773)) (lf 3260771)) (node (node (lf 1071953480082833550) (lf 13557309514) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448521) (lf 134149948997646) (lf 14027448521) (lf 14027448521)) (node (lf 13798705064518622036022) (lf 8781559997477323096102) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 9371864802941729341456))) (node (node (node (lf 7527046286980775231620) (lf 8855337969871575646252) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685058221) (lf 141303217799278) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 16778477690) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 9224480053213180903534) (lf 3252619) (lf 3252619))) (node (node (lf 10478164998020239958028) (lf 9298059835337991585850) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13893181639) (lf 909801896485928968) (lf 13893181639) (lf 13893181639)) (node (lf 2105567) (lf 137455329034356) (lf 2105567) (lf 2105567)) (lf 3375425)) (node (node (lf 128104447402121) (lf 1157552656710696968) (lf 128104447402121) (lf 128104447402121)) (node (lf 8117504253868195217548) (lf 8560027917512914272268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584177088541573166) (lf 1071946878649974820) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3408241)) (node (node (lf 450613) (lf 141303619993716) (lf 450613) (lf 450613)) (node (lf 64327672045637) (lf 7305649321597894688782) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775456473) (lf 1126007667169984554) (lf 136905775456473) (lf 136905775456473)) (lf 9297996768450533867548))))) (node (node (node (node (node (lf 1130628) (lf 6641602572536254922782) (lf 1130628) (lf 1130628)) (node (lf 483383) (lf 141298250367012) (lf 483383) (lf 483383)) (node (lf 134704738771155) (lf 9002749776382260445198) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056315) (lf 1126008766681628714) (lf 2056315) (lf 2056315))) (node (node (lf 43433863553039) (lf 8855364991469339918380) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091037) (lf 1157559260223012968) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 111061680865316) (lf 138003407855819) (lf 138003407855819)) (lf 3482023)) (node (node (lf 990895282853224588) (lf 9298086856935755857978) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 48933166964805) (lf 7305793433487435923464) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810593) (lf 891802896508174372) (lf 1810593) (lf 1810593)) (lf 3522881)) (node (node (lf 6789194545579406164104) (lf 10805673996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 7453232280287582666764) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 8781532974780047196196) (lf 17114718383) (lf 17114718383)) (lf 3539313))) (node (node (node (lf 110510650499205) (lf 9371729708147047514152) (lf 110510650499205) (lf 110510650499205)) (node (lf 1499191) (lf 1157559255793827878) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1125977980355821582) (lf 119311441748167) (lf 119311441748167)) (node (lf 114248139091603013227069498) (lf 945864786552864836) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 927837191354318991) (lf 9150422825756193669166) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 17114325151) (lf 78074452492296) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 137450094542886) (lf 6241755165) (lf 6241755165)) (lf 3490065)) (node (node (lf 1319069) (lf 9371873840927309676616) (lf 1319069) (lf 1319069)) (node (lf 119310502125705) (lf 9076897037348888281096) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023623) (lf 14094123050) (lf 2023623) (lf 2023623)) (lf 3195211)) (node (node (lf 3020201997) (lf 1157515273717448718) (lf 3020201997) (lf 3020201997)) (node (lf 114912858267791) (lf 945864782794768396) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 1071972171041849380) (lf 2007157) (lf 2007157)) (lf 3277179))) (node (node (node (lf 10403045515) (lf 9372026945722454507560) (lf 10403045515) (lf 10403045515)) (node (lf 12416639157) (lf 1157536168062566468) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 9002920913168100835342) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975708) (lf 1098993771087822918) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12282224793) (lf 9371909855430677545006) (lf 12282224793) (lf 12282224793)) (node (lf 1450145) (lf 127552476479496) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 135253084520516) (lf 6376054863) (lf 6376054863)) (lf 3490079)) (node (node (lf 30239724216359) (lf 9372062995410194464846) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486246157188972619) (lf 90169349013516) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 909419) (lf 1126008768829538374) (lf 909419) (lf 909419)) (lf 3318163)) (node (node (lf 61027123585067) (lf 1098966829294845966) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436465229) (lf 9224479999337111142412) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 7453367402570055188518) (lf 2023543) (lf 2023543)) (lf 6641602564839673528336))) (node (node (node (lf 112709673787525) (lf 8043591158634331406380) (lf 112709673787525) (lf 112709673787525)) (node (lf 1548349) (lf 1157562556476244038) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 11007115300) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099197104318) (lf 1071984268756762728) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 102815008776331) (lf 8855337975369133785142) (lf 102815008776331) (lf 102815008776331)) (node (lf 112163609419908) (lf 7453223270889304653832) (lf 112163609419908) (lf 112163609419908)) (node (lf 778333) (lf 15973630062) (lf 778333) (lf 778333)) (lf 3162411)) (node (node (lf 57727649128485) (lf 17248092168) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241755205) (lf 891797398010511372) (lf 6241755205) (lf 6241755205)) (node (lf 1639378441600843820) (lf 7231871364596804927524) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3228009)) (node (node (lf 3288702993) (lf 17248927854) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 84671925141518) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371592886) (lf 1098993768940339238) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9371765728147973521432)))) (node (node (node (node (lf 11074117765) (lf 8855220868584682405918) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 1157552658589745188) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 7453232281387094294542) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827377979451) (lf 1126010965704917034) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1216014783430770703) (lf 9372080991117006307372) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8523341883) (lf 1157562559160598638) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675210) (lf 134151425392676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293449)) (node (node (lf 10671579279) (lf 9371927876426256826426) (lf 10671579279) (lf 10671579279)) (node (lf 57729796874309) (lf 8781532959386884407304) (lf 57729796874309) (lf 57729796874309)) (node (lf 2105553) (lf 1125990077131866148) (lf 2105553) (lf 2105553)) (lf 3227973)) (node (node (lf 32438747504683) (lf 738678858970333196) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556295) (lf 9002758782482003574796) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 945864784405381156) (lf 1974385) (lf 1974385)) (lf 3211639))) (node (node (node (lf 92919001391241) (lf 9150404808059149271080) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819292327) (lf 108862456250410) (lf 12819292327) (lf 12819292327)) (node (lf 16577667287) (lf 8560172033800502018062) (lf 16577667287) (lf 16577667287)) (node (lf 139654890217690) (lf 9076707919149887209540) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 82209907429036952849072136) (lf 8855337970971087274030) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564861) (lf 7305550239107557474312) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 1720362) (lf 16980353243) (lf 16980353243)) (lf 3490073)) (node (node (lf 29140078370853) (lf 9298276015816687157320) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502109321) (lf 6051171644292049518604) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 137449289236522) (lf 1908841) (lf 1908841)) (lf 3539277)) (node (node (lf 103365905588388) (lf 882794047180668942) (lf 103365905588388) (lf 103365905588388)) (node (lf 131406606491851) (lf 9076689873965052117004) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727329169461) (lf 9224416962136467374116) (lf 68727329169461) (lf 68727329169461)) (lf 3391869))) (node (node (node (lf 1155085) (lf 7527055302971760164908) (lf 1155085) (lf 1155085)) (node (lf 16711622837) (lf 1044942876494856260) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 1071972169565454350) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 9003083073541012045894) (lf 2089087) (lf 2089087))) (node (node (lf 12215107736) (lf 9298239972726016966702) (lf 12215107736) (lf 12215107736)) (node (lf 1613893) (lf 137448081276936) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 127556637229126) (lf 6375989279) (lf 6375989279)) (lf 3227941)) (node (node (lf 161631833538599) (lf 9372026971011221946454) (lf 161631833538599) (lf 161631833538599)) (node (lf 119860593524939) (lf 108861046964236) (lf 119860593524939) (lf 119860593524939)) (node (lf 8255299691) (lf 135254024339574) (lf 8255299691) (lf 8255299691)) (lf 3473761)) (node (node (lf 97318524477583) (lf 1319066) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448841) (lf 9529802766) (lf 5436448841) (lf 5436448841)) (node (lf 66528440148023) (lf 9076680881059448520742) (lf 66528440148023) (lf 66528440148023)) (lf 8855211853688846254096))) (node (node (node (lf 112710479093893) (lf 9371756731943835041836) (lf 112710479093893) (lf 112710479093893)) (node (lf 8389107765) (lf 1157552661139882058) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195851) (lf 13288816710) (lf 67626341195851) (lf 67626341195851)) (node (lf 1056893) (lf 1126030762820190318) (lf 1056893) (lf 1056893))) (node (node (lf 837756402579759242) (lf 9150666024534118629430) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 47834058006599) (lf 7231871349203642138632) (lf 47834058006599) (lf 47834058006599)) (node (lf 761937) (lf 130857453863016) (lf 761937) (lf 761937)) (lf 3326251)) (node (node (lf 89464347826477860678582280) (lf 882794046778015752) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912724082829) (lf 1098962980869931020) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574827) (lf 8560036937906308562980) (lf 69826572574827) (lf 69826572574827)) (lf 3244397)) (node (node (lf 11879702673) (lf 17248239658) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 1044919785475604494) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440295481) (lf 9224443984833743274022) (lf 66528440295481) (lf 66528440295481)) (lf 6862900449926877265948)))) (node (node (node (node (lf 1122313) (lf 6641602578033813061672) (lf 1122313) (lf 1122313)) (node (lf 134702591025317) (lf 91270269976614) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716114) (lf 9002758783581515202574) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727731871803) (lf 135254024044586) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 113810124972175) (lf 7896026214343152943150) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228243487) (lf 76974940848136) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 107763280150566) (lf 1810525) (lf 1810525)) (lf 3293453)) (node (node (lf 14966579343) (lf 9372062984415078187066) (lf 14966579343) (lf 14966579343)) (node (lf 99135164195684672269221896) (lf 9002902895471056437256) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 23757471850) (lf 115459862249510) (lf 23757471850) (lf 23757471850)) (lf 3211591)) (node (node (lf 1342130966965370923) (lf 115458116427788) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 52232104501263) (lf 891789696731267084) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153054011731607728) (lf 9076689887159191650340) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3408249))) (node (node (node (lf 756688309946753156) (lf 9297996775047603634216) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3825655833) (lf 17248698410) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 9224254820455253835790) (lf 135804116164807) (lf 135804116164807)) (node (lf 138555311210682) (lf 1108000970208362564) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 114908697059469) (lf 9371864819434403758126) (lf 114908697059469) (lf 114908697059469)) (node (lf 2105535) (lf 10335879176) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 16509747242) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 99517413531813) (lf 9298086866831360507980) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560226109437932765320) (lf 7305550241306580729868) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 1071964473789366340) (lf 66527500509225) (lf 66527500509225)) (lf 3424597)) (node (node (lf 846773498580074636) (lf 909805198712061966) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131406606491791) (lf 1044950571666964492) (lf 131406606491791) (lf 131406606491791)) (node (lf 13724936101522781667380) (lf 9224480012531250675748) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 3383707))) (node (node (node (lf 42334217805837) (lf 9371729710346070769708) (lf 42334217805837) (lf 42334217805837)) (node (lf 8254873643) (lf 1157562556342026308) (lf 8254873643) (lf 8254873643)) (node (lf 14564384981) (lf 8781695092272004923406) (lf 14564384981) (lf 14564384981)) (node (lf 69826975227967) (lf 1071972173591986250) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1253401) (lf 9371765743541136310324) (lf 1253401) (lf 1253401)) (node (lf 178126521434181) (lf 882790198487318536) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587355) (lf 137452242026566) (lf 17114587355) (lf 17114587355)) (lf 3162407)) (node (node (lf 12282355879) (lf 9298276037806919712880) (lf 12282355879) (lf 12282355879)) (node (lf 119860593516682) (lf 130851279847436) (lf 119860593516682) (lf 119860593516682)) (node (lf 8255266859) (lf 1126027460527210600) (lf 8255266859) (lf 8255266859)) (lf 3162467)) (node (node (lf 131404458745999) (lf 1318954) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436416017) (lf 14094024718) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 9002902911963730853926) (lf 69826975031351) (lf 69826975031351)) (lf 8855220860888101011472))) (node (node (node (lf 7526974222789667537028) (lf 7527109346167288709164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685107373) (lf 141302815146088) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139091) (lf 15973171310) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105597) (lf 9003083092232709718120) (lf 2105597) (lf 2105597))) (node (node (lf 981886983952621706) (lf 7527172404258653405242) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 179226167279687) (lf 8560036922513145774088) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827037) (lf 135255903092846) (lf 1827037) (lf 1827037)) (lf 3391797)) (node (node (lf 92919941079177) (lf 909815644542287880) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 7231862344203410636812) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856700463) (lf 882795691481841700) (lf 62129856700463) (lf 62129856700463)) (lf 3309935)) (node (node (lf 11879653521) (lf 17248698522) (lf 11879653521) (lf 11879653521)) (node (lf 14631485651) (lf 6125057700878335901710) (lf 14631485651) (lf 14631485651)) (node (lf 113643749955257345633878072) (lf 115461874810922) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 7600842270470639566876)))) (node (node (node (node (lf 40134926082057) (lf 7600842277067709333544) (lf 40134926082057) (lf 40134926082057)) (node (lf 134153036562613) (lf 115459862306854) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426915254343) (lf 115458250719246) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827243630651) (lf 1108016358136594474) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 113811198697611) (lf 7527109347266800336942) (lf 113811198697611) (lf 113811198697611)) (node (lf 17114325179) (lf 7305541231908302716936) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 127554489745446) (lf 6241869853) (lf 6241869853)) (lf 3293455)) (node (node (lf 270365) (lf 9298077857433082495048) (lf 270365) (lf 270365)) (node (lf 119310502125765) (lf 1071972169162801160) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908903) (lf 1107976778133979174) (lf 1908903) (lf 1908903)) (lf 3424585)) (node (node (lf 24741897609229) (lf 1157562552583929868) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 7305793435686459179020) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 958579) (lf 8781559996377811468324) (lf 958579) (lf 958579)) (lf 3506553))) (node (node (node (lf 900812294652559497) (lf 9371864816135868874792) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639541) (lf 141303753916458) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 9002902898769591320590) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 8560199086184591867974) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7674566190327676371080) (lf 9298086850338686091310) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 2105533) (lf 107761266884616) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 14094467140) (lf 6376087639) (lf 6376087639)) (lf 3359007)) (node (node (lf 94569275629700) (lf 9372081008709192351820) (lf 94569275629700) (lf 94569275629700)) (node (lf 1663051) (lf 8781289767206029213708) (lf 1663051) (lf 1663051)) (node (lf 1621361843598065704) (lf 1044943975536721990) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3359067)) (node (node (lf 34637770743847) (lf 141301338193934) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125297806) (lf 1126015364959780876) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138555110105268) (lf 115459861332006) (lf 138555110105268) (lf 138555110105268)) (lf 3506559))) (node (node (node (lf 95117487743115) (lf 7527082324569524437036) (lf 95117487743115) (lf 95117487743115)) (node (lf 137451705696443) (lf 1157552660871446598) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368585) (lf 9224443971639603740686) (lf 14564368585) (lf 14564368585)) (node (lf 140204578824415) (lf 9003083075740035301450) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10330573028833030774792) (lf 9372080995515052818484) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 117111478853765) (lf 1107970179856252936) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038111) (lf 134153975529546) (lf 14967038111) (lf 14967038111)) (lf 3309863)) (node (node (lf 22542605918217) (lf 630578723279699976) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996997) (lf 738675010679635980) (lf 5167996997) (lf 5167996997)) (node (lf 8389533741) (lf 1108019659087462516) (lf 8389533741) (lf 8389533741)) (lf 3309923)) (node (node (lf 1071961176731410574) (lf 17248632906) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948559) (lf 135249460641806) (lf 16174948559) (lf 16174948559)) (node (lf 13798732086116386258998) (lf 9076707902657212792870) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 9372026932528314974224))) (node (node (node (lf 7527046286980976582788) (lf 7600977387255553949740) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12685058205) (lf 135254024134774) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 91270471270436) (lf 138003676356819) (lf 138003676356819)) (node (lf 3318163) (lf 9224480056511715786868) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020239958028) (lf 8043699252721969889338) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14430052551) (lf 115457848066056) (lf 14430052551) (lf 14430052551)) (node (lf 1826977) (lf 137455463252086) (lf 1826977) (lf 1826977)) (lf 3408193)) (node (node (lf 97318121808009) (lf 1157555955245629448) (lf 97318121808009) (lf 97318121808009)) (node (lf 936861435992506508) (lf 8781388846397831544844) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503521126143666798638) (lf 1125990074983727140) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3441009)) (node (node (lf 7717969973) (lf 141303754211446) (lf 7717969973) (lf 7717969973)) (node (lf 1531274456747122756) (lf 7453223274187839537166) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 136905641107641) (lf 909835981346619434) (lf 136905641107641) (lf 136905641107641)) (lf 9371864809538799108124))))) (node (node (node (node (node (lf 9463472261) (lf 7600833264370896437278) (lf 9463472261) (lf 9463472261)) (node (lf 942135) (lf 882795691481792545) (lf 942135) (lf 942135)) (node (lf 121510330785989) (lf 9076536752677232869390) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827377979507) (lf 115462277513258) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 43433863667727) (lf 9371873825534146887724) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341815) (lf 1157560359734657128) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 14094204964) (lf 120410684874907) (lf 120410684874907)) (lf 3514795)) (node (node (lf 1302559) (lf 9371873833230728282170) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 7453367386077380771848) (lf 57729259987013) (lf 57729259987013)) (node (lf 1777873) (lf 115459728031780) (lf 1777873) (lf 1777873)) (lf 3547567)) (node (node (lf 8560118009301034123428) (lf 9396297740) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535523139655) (lf 945847190608461836) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 9076680879959936892964) (lf 16040714415) (lf 16040714415)) (lf 3178869))) (node (node (node (lf 92919001325701) (lf 6863008542915004121128) (lf 92919001325701) (lf 92919001325701)) (node (lf 3825655847) (lf 1157560355305472038) (lf 3825655847) (lf 3825655847)) (node (lf 135804250415315) (lf 7305793436785970806798) (lf 135804250415315) (lf 135804250415315)) (node (lf 114248065300118170422165562) (lf 8560181070686570725444) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 927837191354310794) (lf 9297996778346138517550) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 466993) (lf 6124958618387998687240) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 13153894442) (lf 8389369885) (lf 8389369885)) (lf 3522833)) (node (node (lf 1319065) (lf 9150566955237920948296) (lf 1319065) (lf 1319065)) (node (lf 128107132035269) (lf 9224479997138087886856) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023591) (lf 127553684439082) (lf 2023591) (lf 2023591)) (lf 3244363)) (node (node (lf 97318390243469) (lf 1157516373229092878) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 8560181039900245147660) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727597867093) (lf 1126015366570393636) (lf 68727597867093) (lf 68727597867093)) (lf 3309947))) (node (node (node (lf 13624270987) (lf 9372062974519473537064) (lf 13624270987) (lf 13624270987)) (node (lf 12416639129) (lf 115461874810913) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 9076707889463073259534) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606975676) (lf 1108000970342580294) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429708441) (lf 8855419035764380090414) (lf 14429708441) (lf 14429708441)) (node (lf 2105521) (lf 130851011411976) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 137452107808836) (lf 8523604055) (lf 8523604055)) (lf 3522847)) (node (node (lf 1324087980348211239) (lf 9372081009808703979598) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 120410416455883) (lf 91268860657676) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007723) (lf 1126010967852793930) (lf 1007723) (lf 1007723)) (lf 3375457)) (node (node (lf 61026049810447) (lf 1107974028549603342) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436465225) (lf 10335928334) (lf 5436465225) (lf 5436465225)) (node (lf 66528440377431) (lf 945863685027954726) (lf 66528440377431) (lf 66528440377431)) (lf 6862963493724590800912))) (node (node (node (lf 95118293082253) (lf 8855247897879028072492) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094124085) (lf 115462278225994) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 11141333030) (lf 16711884953) (lf 16711884953)) (node (lf 9445881518900173848766) (lf 1108013065775792232) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 120407194820747) (lf 9150485880549023481910) (lf 120407194820747) (lf 120407194820747)) (node (lf 116561655931012) (lf 945846090828382216) (lf 116561655931012) (lf 116561655931012)) (node (lf 778329) (lf 16376283252) (lf 778329) (lf 778329)) (lf 3195179)) (node (node (lf 57727112224777) (lf 141297580048392) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167947789) (lf 115459056828428) (lf 5167947789) (lf 5167947789)) (node (lf 1639371844128178220) (lf 7305658340891777351716) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3309929)) (node (node (lf 3288670225) (lf 17248977012) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 882790198889971726) (lf 16174948553) (lf 16174948553)) (node (lf 2039929) (lf 1108000968195096614) (lf 2039929) (lf 2039929)) (lf 9371864807339775852568)))) (node (node (node (node (lf 13221601413) (lf 7600959365160463040542) (lf 13221601413) (lf 13221601413)) (node (lf 4094074917) (lf 1071946882073083940) (lf 4094074917) (lf 4094074917)) (node (lf 134705007206597) (lf 945847190742679566) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732068411) (lf 127557442535466) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 96216999387275) (lf 7600869301964008489006) (lf 96216999387275) (lf 96216999387275)) (node (lf 4228309039) (lf 1157560360539963508) (lf 4228309039) (lf 4228309039)) (node (lf 8191345281055680184474) (lf 135250937036836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326217)) (node (node (lf 14966579355) (lf 9150666026733141884986) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745221) (lf 9002893888271801679880) (lf 57730333745221) (lf 57730333745221)) (node (lf 1712289) (lf 91269800214566) (lf 1712289) (lf 1712289)) (lf 3293509)) (node (node (lf 1342104577880981547) (lf 1157515273583230988) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 43435743043599) (lf 9076545758776975998988) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211049) (lf 8560181053094384680996) (lf 7584211049) (lf 7584211049)) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 7379535391378320605224) (lf 110511187435657) (lf 110511187435657)) (node (lf 16577388711) (lf 141300532297770) (lf 16577388711) (lf 16577388711)) (node (lf 122609976631495) (lf 8781532962685419290638) (lf 122609976631495) (lf 122609976631495)) (node (lf 139654890217658) (lf 9224281871739832057924) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 82209907429036952849055752) (lf 9150485876150976970798) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564857) (lf 7453124191697502322696) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 15570108458) (lf 14832853149) (lf 14832853149)) (lf 3522841)) (node (node (lf 160531650773029) (lf 9372062992111659581512) (lf 160531650773029) (lf 160531650773029)) (node (lf 128106595131529) (lf 6124958620587021942796) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 891820488694218820) (lf 66528037642313) (lf 66528037642313)) (lf 3359055)) (node (node (lf 96768634421388) (lf 1157533965415399438) (lf 96768634421388) (lf 96768634421388)) (node (lf 122609439694991) (lf 8560199054298754662412) (lf 122609439694991) (lf 122609439694991)) (node (lf 13724936103172250681428) (lf 9076870031144286797860) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3416479))) (node (node (node (lf 24740957921293) (lf 7600842279266732589100) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416524441) (lf 1157552660737228868) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 1098993767329726478) (lf 8120901705) (lf 8120901705)) (node (lf 69827243729007) (lf 9076897071433748742214) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 14362591384) (lf 9372026949020989390894) (lf 14362591384) (lf 14362591384)) (node (lf 46734412161093) (lf 738675010411200520) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 130855172161606) (lf 8523603999) (lf 8523603999)) (lf 3260709)) (node (node (lf 100617059377319) (lf 9372081014206750490710) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982156300426) (lf 111060070252556) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449960523) (lf 137453047595130) (lf 7449960523) (lf 7449960523)) (lf 3490145)) (node (node (lf 131403519221903) (lf 1261697) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965261) (lf 107761669537806) (lf 7583965261) (lf 7583965261)) (node (lf 69826975260759) (lf 945864784539598886) (lf 69826975260759) (lf 69826975260759)) (lf 9297933711458680799248))) (node (node (node (lf 112711552835717) (lf 7600878308063751618604) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094009373) (lf 1157555959674814538) (lf 4094009373) (lf 4094009373)) (node (lf 1558312547588472923) (lf 13557252170) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 1056889) (lf 1108019662845558900) (lf 1056889) (lf 1056889))) (node (node (lf 981871590655615114) (lf 9372026953419035902006) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1468220762757857351) (lf 7305658325498614562824) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056861) (lf 135255500439656) (lf 1056861) (lf 1056861)) (lf 3359023)) (node (node (lf 89464347826477860678565896) (lf 1157532865501102088) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 121509793849541) (lf 1107970180124688396) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929871) (lf 8781397866791225835556) (lf 62129856929871) (lf 62129856929871)) (lf 3211631)) (node (node (lf 11879686313) (lf 141300398768196) (lf 11879686313) (lf 11879686313)) (node (lf 119861130461395) (lf 1071941383239876622) (lf 119861130461395) (lf 119861130461395)) (node (lf 66528306077785) (lf 9076897053841562697766) (lf 66528306077785) (lf 66528306077785)) (lf 6420241642551826022428)))) (node (node (node (node (lf 22541666230281) (lf 8855211866882985787432) (lf 22541666230281) (lf 22541666230281)) (node (lf 134702859460773) (lf 141298384584742) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098997070630109380) (lf 882783596853936142) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827243696219) (lf 137453047332906) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 113811198713999) (lf 8855256906177794457646) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819325111) (lf 6051162634893771505672) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 108862791794726) (lf 6241869909) (lf 6241869909)) (lf 3326221)) (node (node (lf 14966841503) (lf 9372080998813587701818) (lf 14966841503) (lf 14966841503)) (node (lf 99135754527527676485877768) (lf 8560199052099731406856) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1958121) (lf 1044926383350677542) (lf 1958121) (lf 1958121)) (lf 3227975)) (node (node (lf 1417261) (lf 1157552656979132428) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 909804095509184524) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153054011328954544) (lf 9224263839749136498724) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3424633))) (node (node (node (lf 900803498022609028) (lf 9371783751342576058408) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8120639543) (lf 127554154201130) (lf 8120639543) (lf 8120639543)) (node (lf 14430134471) (lf 945864782928986126) (lf 14430134471) (lf 14430134471)) (node (lf 139654822838458) (lf 8781695121958818873412) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 97316511015049) (lf 8043708253324154880046) (lf 97316511015049) (lf 97316511015049)) (node (lf 1548473) (lf 90169080578056) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 16778215466) (lf 16980353229) (lf 16980353229)) (lf 3473693)) (node (node (lf 99517145063557) (lf 9371873843126332932172) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262138234951729288) (lf 7453124193896525578252) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621361844068098120) (lf 1107993270808395844) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3539285)) (node (node (lf 1433647) (lf 1157536164438687758) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 1071972169431236620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028053) (lf 882796790993469478) (lf 139104933028053) (lf 139104933028053)) (lf 3408255))) (node (node (node (lf 1207006483456327693) (lf 6715425585324827770924) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 138001394393243) (lf 909835987185123398) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384969) (lf 9076842997451894620174) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634616894) (lf 8781695125257353756746) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1261056276323049480) (lf 9371864822732938641460) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 178126521466949) (lf 891797397742075912) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070879) (lf 14094516298) (lf 14967070879) (lf 14967070879)) (lf 3211559)) (node (node (lf 100067236446375) (lf 9372063014101892137072) (lf 100067236446375) (lf 100067236446375)) (node (lf 1679437) (lf 134149814779916) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 1099009161297821806) (lf 7181262891) (lf 7181262891)) (lf 3195235)) (node (node (lf 855780697969049742) (lf 2105386) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 127552879132686) (lf 7583965201) (lf 7583965201)) (node (lf 13798732086666477846614) (lf 9076689888258703278118) (lf 13798732086666477846614) (lf 13798732086666477846614)) (lf 9371765723749927010320))) (node (node (node (lf 7527046280383705464964) (lf 7527172396562072010796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685107357) (lf 130855977467937) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 16375824500) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105593) (lf 9224444021117626990696) (lf 2105593) (lf 2105593))) (node (node (lf 1279055281669775372) (lf 8855337977568157040698) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 179226167328839) (lf 8781397851398063046664) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827033) (lf 137454926381166) (lf 1827033) (lf 1827033)) (lf 3424565)) (node (node (lf 128104447402149) (lf 1157536164036034568) (lf 128104447402149) (lf 128104447402149)) (node (lf 121509793800333) (lf 7305649320498383061004) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438094895) (lf 891802890870800420) (lf 69826438094895) (lf 69826438094895)) (lf 3342703)) (node (node (lf 16174686377) (lf 141302814687336) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 738668407033200654) (lf 1744981) (lf 1744981)) (node (lf 136905775554793) (lf 1071964470836232234) (lf 136905775554793) (lf 136905775554793)) (lf 9371765730346996776988)))) (node (node (node (node (lf 1188989886728962057) (lf 7895990182247599030312) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 134152768102564) (lf 141301338390566) (lf 134152768102564) (lf 134152768102564)) (node (lf 65427317907527) (lf 1071934784022069262) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827243499579) (lf 1126030756914511914) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 783713206245908618) (lf 7600896323561772761134) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12819292335) (lf 945832896688652296) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 130853024677926) (lf 8389369941) (lf 8389369941)) (lf 3408145)) (node (node (lf 270361) (lf 9371864833728054919240) (lf 270361) (lf 270361)) (node (lf 128106595147973) (lf 1126015364691345416) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023663) (lf 1125991176643493926) (lf 2023663) (lf 2023663)) (lf 3457353)) (node (node (lf 3020251173) (lf 10805690382) (lf 3020251173) (lf 3020251173)) (node (lf 114912858300615) (lf 945863683283124236) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255365235) (lf 9076707901557701165092) (lf 8255365235) (lf 8255365235)) (lf 3187075))) (node (node (node (lf 9597722763) (lf 8855364989270316662824) (lf 9597722763) (lf 9597722763)) (node (lf 3825541145) (lf 141304022384682) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 945866981952274446) (lf 1777753) (lf 1777753)) (node (lf 139105067245757) (lf 9224281872839343685702) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7674638256168252850316) (lf 9371873826633658515502) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515697) (lf 108860778528776) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 127556503011396) (lf 6376087631) (lf 6376087631)) (lf 3408159)) (node (node (lf 98967322140804) (lf 9150666037728258162766) (lf 98967322140804) (lf 98967322140804)) (node (lf 50033081294923) (lf 9002650696090946486284) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081641) (lf 1071965573300994118) (lf 16712081641) (lf 16712081641)) (lf 3391835)) (node (node (lf 25841409253391) (lf 1044923633766301710) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125265038) (lf 8781695091172493295628) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135043461982617780) (lf 1044926379994726438) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3539327))) (node (node (node (lf 112709673787531) (lf 7600869300864496861228) (lf 112709673787531) (lf 112709673787531)) (node (lf 1126004373065261210) (lf 1157555959406379078) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885013) (lf 9076897040647423164430) (lf 16711885013) (lf 16711885013)) (node (lf 140204578824383) (lf 9076870052035007725642) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12416393353) (lf 7600896327959819272246) (lf 12416393353) (lf 12416393353)) (node (lf 117111747289221) (lf 1125984578365767688) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587343) (lf 135253487173706) (lf 17114587343) (lf 17114587343)) (lf 3326247)) (node (node (lf 57727112241189) (lf 1157503178686709768) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 747682209934393356) (lf 42336231399437) (lf 42336231399437)) (node (lf 7583932461) (lf 1126034057596977268) (lf 7583932461) (lf 7583932461)) (lf 3342691)) (node (node (lf 8781505959783715618958) (lf 1720481) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448465) (lf 137448483930126) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672215) (lf 9224281855247157641254) (lf 140204444672215) (lf 140204444672215)) (lf 9372080975723843518480))) (node (node (node (lf 1171471) (lf 8043699245025388494892) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 141303754670198) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066907) (lf 11006197796) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 121506572230797) (lf 9298077849736501100602) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430101703) (lf 1071931485487185928) (lf 14430101703) (lf 14430101703)) (node (lf 1810649) (lf 747687708432056356) (lf 1810649) (lf 1810649)) (lf 3440961)) (node (node (lf 101716168319113) (lf 1157559253780561928) (lf 101716168319113) (lf 101716168319113)) (node (lf 990906280989769868) (lf 9002749775282748817420) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503584176538449985582) (lf 7305793448880598712356) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3457393)) (node (node (lf 483381) (lf 141304022646906) (lf 483381) (lf 483381)) (node (lf 1531287651155116117) (lf 945846091231035406) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 9445854497302812229816) (lf 115462009045034) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9372026939125384740892))))) (node (node (node (node (node (lf 11074084997) (lf 8043555122140730982430) (lf 11074084997) (lf 11074084997)) (node (lf 942139) (lf 882795695575695396) (lf 942139) (lf 942139)) (node (lf 134705007206611) (lf 9224110705267177717774) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827377979499) (lf 1071967769371164714) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1216014782356914191) (lf 8855419034664868462636) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 4228341807) (lf 1157562558757945448) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855771) (lf 127554355527716) (lf 138003407855771) (lf 138003407855771)) (lf 3547567)) (node (node (lf 1288081174635479071) (lf 8855419042361449857082) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 40136939708425) (lf 945863683014688776) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105561) (lf 1071946881603321892) (lf 2105561) (lf 2105561)) (lf 3178821)) (node (node (lf 8560118009301034123400) (lf 141297580081164) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 61028331806795) (lf 8560036924712169029644) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773255855) (lf 9224254832549881741348) (lf 140203773255855) (lf 140203773255855)) (lf 3277173))) (node (node (node (lf 110511187370117) (lf 7379517376979811090472) (lf 110511187370117) (lf 110511187370117)) (node (lf 7986405415) (lf 1157562554328760358) (lf 7986405415) (lf 7986405415)) (node (lf 14564384979) (lf 7453367389375915655182) (lf 14564384979) (lf 14564384979)) (node (lf 114248139087094465260372026) (lf 8781541999571487998020) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 1187857) (lf 9371783754641110941742) (lf 1187857) (lf 1187857)) (node (lf 1056825) (lf 639585916695986184) (lf 1056825) (lf 1056825)) (node (lf 14832853205) (lf 13288128554) (lf 14832853205) (lf 14832853205)) (lf 3408153)) (node (node (lf 1319057) (lf 9298239987019668127816) (lf 1319057) (lf 1319057)) (node (lf 114912455598217) (lf 78074720927756) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630375) (lf 130852219371562) (lf 1630375) (lf 1630375)) (lf 3293515)) (node (node (lf 103915460010125) (lf 88520215838734) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439695047) (lf 8781541968785162420236) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727597867061) (lf 8781695104366632828964) (lf 68727597867061) (lf 68727597867061)) (lf 3342715))) (node (node (node (lf 13624369291) (lf 9372080988917983051816) (lf 13624369291) (lf 13624369291)) (node (lf 12416622761) (lf 115461875572804) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 9224281842053018107918) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609606779068) (lf 8781695123058330501190) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14429905049) (lf 9371927869829187059758) (lf 14429905049) (lf 14429905049)) (node (lf 2105505) (lf 134149546344456) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 111063962566726) (lf 6376054815) (lf 6376054815)) (lf 3178789)) (node (node (lf 161631296618535) (lf 9372026969911710318676) (lf 161631296618535) (lf 161631296618535)) (node (lf 113813212455051) (lf 9395585036) (lf 113813212455051) (lf 113813212455051)) (node (lf 876619) (lf 127557442945128) (lf 876619) (lf 876619)) (lf 3408225)) (node (node (lf 61026049777679) (lf 1157560353694859278) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965263) (lf 90169483231246) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511255) (lf 8560172046994641551398) (lf 69827109511255) (lf 69827109511255)) (lf 7600833256674315042832))) (node (node (node (lf 112710479126669) (lf 9150395803058917769260) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094124061) (lf 141301338685514) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 1261610) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105473) (lf 1126027464285306984) (lf 2105473) (lf 2105473))) (node (node (lf 120409073901723) (lf 9371846809433940754486) (lf 120409073901723) (lf 120409073901723)) (node (lf 116561924366468) (lf 9076536749378697986056) (lf 116561924366468) (lf 116561924366468)) (node (lf 1056863) (lf 16510500982) (lf 1056863) (lf 1056863)) (lf 3244331)) (node (node (lf 57728185999369) (lf 1157516372826439688) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344237589254090412032012) (lf 1044919785341386764) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639378441197944876) (lf 7453232293481722200100) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3342697)) (node (node (lf 7583703081) (lf 17248993398) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 891797398144729102) (lf 14027399313) (lf 14027399313)) (node (lf 66528440393833) (lf 8781695105466144456742) (lf 66528440393833) (lf 66528440393833)) (lf 9372026936926361485336)))) (node (node (node (node (lf 13221798021) (lf 9372026940224896368670) (lf 13221798021) (lf 13221798021)) (node (lf 7852171301) (lf 1157555957124677668) (lf 7852171301) (lf 7852171301)) (node (lf 9003002018649834406084) (lf 8560036925811680657422) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727732002907) (lf 130855977467946) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 113809185431691) (lf 6863008546213539004462) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228309023) (lf 1157562559563251828) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 137449960325156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178765)) (node (node (lf 122606218076303) (lf 9298239979323086733370) (lf 122606218076303) (lf 122606218076303)) (node (lf 57729259970569) (lf 945864782526332936) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445732885817342951584) (lf 882796796765044774) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342661)) (node (node (lf 1342130966160048171) (lf 141296639754252) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 61029271330891) (lf 9224119711366920847372) (lf 61029271330891) (lf 61029271330891)) (node (lf 111225898279995991730552880) (lf 8781541981979301953572) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3277175))) (node (node (node (lf 110512261177481) (lf 8855274917277769089064) (lf 110512261177481) (lf 110512261177481)) (node (lf 1107989974287311014) (lf 141300800765994) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068499) (lf 9002893891570336563214) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144052860663316666) (lf 1044950575425060932) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 79724190736521) (lf 7600977388355065577518) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564849) (lf 945833996200296456) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 15972810794) (lf 14832804045) (lf 14832804045)) (lf 3375389)) (node (node (lf 160532187643941) (lf 9372081006510169096264) (lf 160532187643941) (lf 160532187643941)) (node (lf 8560262142083443769540) (lf 639588115719241740) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 115461875515460) (lf 66528037642281) (lf 66528037642281)) (lf 3457359)) (node (node (lf 103365905588364) (lf 909805195020738574) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405532717199) (lf 9002920912068589207564) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936103172250681396) (lf 9224443983734231646244) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3506557))) (node (node (node (lf 42333143965709) (lf 8855220876281263800364) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622809) (lf 1157559257807093828) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 1108000966584483854) (lf 5973286937) (lf 5973286937)) (node (lf 69827243728991) (lf 9224480031222948347974) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 14362787992) (lf 9372062977818008420398) (lf 14362787992) (lf 14362787992)) (node (lf 1459212463857270853) (lf 747682209665957896) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 134153707094086) (lf 14967070935) (lf 14967070935)) (lf 3309861)) (node (node (lf 11745435815) (lf 9372026973210245202010) (lf 11745435815) (lf 11745435815)) (node (lf 113263389532298) (lf 14094008332) (lf 113263389532298) (lf 113263389532298)) (node (lf 7449960491) (lf 1071984264998666344) (lf 7449960491) (lf 7449960491)) (lf 3514795)) (node (node (lf 105015105872015) (lf 2105498) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448785) (lf 108861181181966) (lf 5436448785) (lf 5436448785)) (node (lf 69826975260727) (lf 8560181054193896308774) (lf 69826975260727) (lf 69826975260727)) (lf 7379481334988652527632))) (node (node (node (lf 112711552966797) (lf 9371765739143089799212) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107741) (lf 1157560357721391178) (lf 8389107741) (lf 8389107741)) (node (lf 12765696389844770185290) (lf 1720474) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1056881) (lf 1126034061355073652) (lf 1056881) (lf 1056881))) (node (node (lf 981886983952629915) (lf 9372062982216054931510) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1468220762757857351) (lf 7453232278088559411208) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729169) (lf 137454523727976) (lf 729169) (lf 729169)) (lf 3277107)) (node (node (lf 97318121824421) (lf 891801246032773128) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 1125984578634203148) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574799) (lf 9076545771971115532324) (lf 69826572574799) (lf 69826572574799)) (lf 3244399)) (node (node (lf 11879686289) (lf 141300532985926) (lf 11879686289) (lf 11879686289)) (node (lf 14363033811) (lf 1107970180258906126) (lf 14363033811) (lf 14363033811)) (node (lf 113643749955258445950943320) (lf 9224480013630762303526) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 6641602571436743295004)))) (node (node (node (node (lf 40133852274697) (lf 6862972514117985091624) (lf 40133852274697) (lf 40133852274697)) (node (lf 103366442524836) (lf 1157533967026012198) (lf 103366442524836) (lf 103366442524836)) (node (lf 1098999269854716100) (lf 891790796242894862) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827243696187) (lf 1071984262045827114) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 96217938911371) (lf 9150404811357684154414) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819325103) (lf 6124949611188743929864) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 111061815083046) (lf 6241869901) (lf 6241869901)) (lf 3211535)) (node (node (lf 8191210140627843104910) (lf 7600977402648716738632) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485861384) (lf 9002920909869565952008) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2023657) (lf 1071947981114949670) (lf 2023657) (lf 2023657)) (lf 3293511)) (node (node (lf 26941055131661) (lf 1071945231396356108) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465414) (lf 115458116501516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986913395) (lf 945866983428669476) (lf 7986913395) (lf 7986913395)) (lf 3449251))) (node (node (node (lf 900812294115631236) (lf 7600959370658021179432) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3825639465) (lf 141302814277674) (lf 3825639465) (lf 3825639465)) (node (lf 16577650899) (lf 8560181040999756775438) (lf 16577650899) (lf 16577650899)) (node (lf 2072701) (lf 9224480030123436720196) (lf 2072701) (lf 2072701))) (node (node (lf 114908697059465) (lf 8855364992568851546158) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548465) (lf 91268592222216) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 108864805060676) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 99517413499013) (lf 9372026965513663807564) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262142083443769480) (lf 945833996468731916) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361844068098088) (lf 1126007669317910596) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3424599)) (node (node (lf 26941189349415) (lf 115458250645518) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191291231262545068174) (lf 1098993767195508748) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664330421) (lf 891803990382428198) (lf 139104664330421) (lf 139104664330421)) (lf 3441023))) (node (node (node (lf 1207006484530069517) (lf 6862999537914772619308) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 138001528610971) (lf 1157536168196784198) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885015) (lf 9224416950041839468558) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186097745982) (lf 9003056054142271029322) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1261056277933719577) (lf 8855364995867386429492) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 117111747322053) (lf 1044919785072951304) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 127556905664586) (lf 14967038159) (lf 14967038159)) (lf 3227943)) (node (node (lf 1384489) (lf 9372081028500401651824) (lf 1384489) (lf 1384489)) (node (lf 5436448843) (lf 135249326424076) (lf 5436448843) (lf 5436448843)) (node (lf 8389533803) (lf 1108016360552579182) (lf 8389533803) (lf 8389533803)) (lf 3228003)) (node (node (lf 1071961176731410598) (lf 13288874054) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448525) (lf 130851414065166) (lf 14027448525) (lf 14027448525)) (node (lf 13798732086666477846582) (lf 8560199068592405823526) (lf 13798732086666477846582) (lf 13798732086666477846582)) (lf 7600959357463881646096))) (node (node (node (lf 7527046286980976582794) (lf 8043681230626878980140) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16980091067) (lf 130855977623662) (lf 16980091067) (lf 16980091067)) (node (lf 121510733373595) (lf 16510042230) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105585) (lf 9224480049914646020200) (lf 2105585) (lf 2105585))) (node (node (lf 1279072875734892573) (lf 9150485882748046737466) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 118211393167559) (lf 882780298319052808) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 135256305746036) (lf 1827025) (lf 1827025)) (lf 3350935)) (node (node (lf 101716168335497) (lf 1044923633363648520) (lf 101716168335497) (lf 101716168335497)) (node (lf 990906280989769924) (lf 945846091096817676) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13503584177088541573198) (lf 909817289648717860) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3375473)) (node (node (lf 16174686353) (lf 141303217340526) (lf 16174686353) (lf 16174686353)) (node (lf 64327403610181) (lf 7231862345302922264590) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775554777) (lf 1107993268392067114) (lf 136905775554777) (lf 136905775554777)) (lf 9150422815860589019164)))) (node (node (node (node (lf 84122371432581) (lf 8855220874082240544808) (lf 84122371432581) (lf 84122371432581)) (node (lf 134153036538020) (lf 1157552658723962918) (lf 134153036538020) (lf 134153036538020)) (node (lf 1540295950055702615) (lf 1098956382188945422) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 67627683373115) (lf 1126034055449444394) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 927828394321764490) (lf 8043618181331607306286) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12819292319) (lf 8559919828922833928200) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 134151559610406) (lf 6241820701) (lf 6241820701)) (lf 3440913)) (node (node (lf 270353) (lf 8855365006862502707272) (lf 270353) (lf 270353)) (node (lf 110514274869385) (lf 8781695088973470040072) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958087) (lf 107762474844202) (lf 1958087) (lf 1958087)) (lf 3539273)) (node (node (lf 4094009387) (lf 141297580097550) (lf 4094009387) (lf 4094009387)) (node (lf 131405666967755) (lf 8560172032700990390284) (lf 131405666967755) (lf 131405666967755)) (node (lf 974963) (lf 9224281854147646013476) (lf 974963) (lf 974963)) (lf 3219847))) (node (node (node (lf 10403029131) (lf 9150512894450206359592) (lf 10403029131) (lf 10403029131)) (node (lf 8120639529) (lf 891820489163980868) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 8560199055398266290190) (lf 5973401685) (lf 5973401685)) (node (lf 139105067049149) (lf 1044950575559278662) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7674638256168252850312) (lf 8855401021365870575662) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1515681) (lf 111059801817096) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 130855037943876) (lf 8523604059) (lf 8523604059)) (lf 3440927)) (node (node (lf 98967590576260) (lf 9298239990318203011150) (lf 98967590576260) (lf 98967590576260)) (node (lf 1486246156383649867) (lf 9076437672385918910476) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15638012073) (lf 1098987171065266246) (lf 15638012073) (lf 15638012073)) (lf 3473755)) (node (node (lf 61026049810471) (lf 1157552657113350158) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 9003083041655174840332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136355885252788) (lf 1071947978161602598) (lf 136355885252788) (lf 136355885252788)) (lf 7600761199080276983824))) (node (node (node (lf 112711552835723) (lf 7822230229749414133804) (lf 112711552835723) (lf 112711552835723)) (node (lf 137451571470490) (lf 1157559257941311558) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564368537) (lf 9224470993237368012814) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 9224444004624952574026) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14563877001) (lf 8855274924974350483510) (lf 14563877001) (lf 14563877001)) (node (lf 116561924391109) (lf 6125057697579801018376) (lf 116561924391109) (lf 116561924391109)) (node (lf 14966972575) (lf 137452510462026) (lf 14966972575) (lf 14966972575)) (lf 3506473)) (node (node (lf 31338833174537) (lf 10805641224) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241755211) (lf 84671790923788) (lf 6241755211) (lf 6241755211)) (node (lf 8389238829) (lf 1126035157108605046) (lf 8389238829) (lf 8389238829)) (lf 3178857)) (node (node (lf 1071961176664227982) (lf 2105554) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432137) (lf 738675010813853710) (lf 14027432137) (lf 14027432137)) (node (lf 140204310192311) (lf 1044950573411794982) (lf 140204310192311) (lf 140204310192311)) (lf 6862891440528599253016))) (node (node (node (lf 25840603766799) (lf 9371864818334892130348) (lf 25840603766799) (lf 25840603766799)) (node (lf 12684992669) (lf 141304023105658) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356811) (lf 107763145932836) (lf 138003676356811) (lf 138003676356811)) (lf 3416479)) (node (node (lf 990895282853224602) (lf 8043708259921224646714) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 117661570236615) (lf 1098953083654062088) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810641) (lf 90170288586788) (lf 1810641) (lf 1810641)) (lf 3473729)) (node (node (lf 128105521160357) (lf 1157560353292206088) (lf 128105521160357) (lf 128105521160357)) (node (lf 990904631520952460) (lf 7231871351402665394188) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114734831) (lf 945863684893736996) (lf 17114734831) (lf 17114734831)) (lf 3482023)) (node (node (lf 7718002741) (lf 747687708901818404) (lf 7718002741) (lf 7718002741)) (node (lf 12544308438262711230532) (lf 8560027918612425900046) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445854497302006923448) (lf 1044943972181000234) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 9372080982320913285148))))))
set_option maxRecDepth 524288 in
private def p27771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bd45118a828deb19d433985ba80cb19c4339893b0cee24dc0328f8911a90196338806500621f9401787d90cea24e4339893b0b4e3dca032cf8d001619c433a89390ce624ec28082c7057601942d388d502663e3c28582c7058a01ec03c803d017d01967c6800b009604a433a8671127219cc49d850b058e0b1447787d9017e00f403287fb00f21294137813311aa08ec08d86f480cb3e343388673127619dc49b80651f0d23be7c6800b0a020b1c15d80a711de04cc03d80751f2300fc07f48ef8ce2141c16382c111aa3dcc4774f8f9eaa03fa7b9c6750ce224e4228823b0ce624ec135811f02520844379867f1ee53e3616282bb035e3e2e3388677126e19cc7c3893a9f1304cc7c3c55b10fd288e16082b30a36145c5118a8d1f0b08bc7c1c22700dd3dd63168a869daf144c76b833e9ed70b447b5812c92db1ac43d686a691e31a0c3be48ef81c21f92476c2c5057623b409b8005036523b616282bb000623a4099803700b606ba474c2c5057606aa473c97112da0c144bc48d38be60c5c3cc871d8efe1c72437c2c505821fd60c281870fc7001c00147d58d0e1b82037c06f11a62792037c6710cee23b433988f10cea23bc7ba88e70a5a1564474855b10de168c2268507058e0b047c2804b00d201bc02f87d50fea3e0c12087e29f0b19c433b88ed0ce623c42ad886f1f030b1415d81ae8fc71f8c30880e09eeb19c433b88ed0ce623c47ba86710cee23b433988f10a1614042ad886f1f020ddc1c0804100da000a7c1c6730ce223c413784a5023e19d447786670be61e4c33f86b101f13e06339867111e20b6433b88ed0ab621bc16282bb1efa06ba7bfc04700051a06056869f0d021aa406c4f7d80be000a7bdc2f31ef30b4c7bbcebd0e213dd62ac88e89ee71a9c06b47ab8f5a1eaa469c6730ce219d447788f105820aec2d185a711a53dc674681909edf0b5438786d102613db678e81489ed71b3c386c7430e193da62b481da9ecf1a1c35649e793ce179c4f04f658c2627f27b1c5a713c93d8616887078a261c1c7afc79d0ea5234e10d88d29ebb16742894f5b94c60e2c5454f59808603ca7abc10b01d93d5601f80029da30d747684f538a16141c006800506713d4603081029e9f19cc338862b090e273a784c6dd1e120bca26ec04300050a6633884dd0a1d038e14c80e3022d3d3624d84bb14253d2e3368443097613c27a4c4430cda08d414685cb0dfb0aa42f88f310df9284e50980fa9e8f0acc27c81169e8b13c448487b10e893d0e22d84129e6f0f642688f3d1e6e143c1a2845b05cd165633b83e50b293d0616b84af06f13cfe33b85949e7b129c25482e69d17144c745818e9e7716342bd4f3787b23cdc2874f39834e0b22406c34506f92026406808301022022406c80d00fe22a20c1c1830a36062279bc31b076d01c601f80709e6b110c5094f338d0e1d42798c6810f29284e27886b10f5a1d1a07aca1301e91d36342874d09e11ec63d987b09e5f11842ff4f2d855e0aac0d74f2b931a262c1644f2983da09e409981a88deb03ec10886b30f2e1bd2509c6b705521a1438049d59426285416449d393a627541644f27867e3b3e76781908d2f1a5c3cf87228f4b1d0c3d24ee78a263b9c0a34f259d061c8a74dc08b0dae1a663c686989b4f147c28c8da692170cf41b346598cd2132432c49098cd21962418c7ad0d611bfe337858f05521df43bf86fe905f1e343d0477789e21cec3d987448e5b1ddc3d9872c905b1b8c3b4c79d0ed118860df81c71351186e33b86730ce2234446685591165184628585010006002400283808c1f19cc338860f0c22186c31089508c3319dc33a8831105a14b4417460f8ce619c430c890b0c1e245230cc6190c0e242238bc7430e2d19e633c8e9a9e4706f40c94f219df60bc278fc147025e3c7676f86d29e3700f4771467d8cfa1baa78cc6eb05a219f43874f178aaa3c561a18f139d9e064a788cec505e13c3e0a58f0d8cfa1b72785c6dd05ea3c2633e87189e0f1e7c34b4f05886a0342781c15702c205744bf8a111e03001c09d4eff871a3bda77ec7170e861b6a77dc3050612294477c897e91d719dc33a85310a6623aa77cc00900053bde2a38eb39d66144a77ac78d0e491b4633e86d09de709643164ef1801a0dbc1734eef82623bb676f86e29d03153c7404eeb837e063a774c5131dcf1b543cf87549dcb071c0a54ee3801a000a770c4090b713b7e3ce86c69dbb19d433982c10576085c2dd468f8f3a1a3a76dc5471db319ec1a04ed79d121c92377c7710ddd3b5601e80a09da7174c4674eb38eb63b341a14eb18cee19cc7598eb09da30d0475fcebf05a13b3e3748ecd8e861c9a504ca0902ba29aa33dc7270a2619ec3ad4ecb815e0cda764c38b06863b1e17a8ec59d3a1c8a761c35b1d830d0416a8ebf8e423af63ce87069d7700f475cc0af01413ade0ab81469d6b088c0a54eb38cee19cc2ae855f11953ac64288559109d3abe1c5857a9d5b06745074eab800a3aa601e80029d4f0d6c16a4ea5833a04c2751c5970a253a8628982f51d3f1d5474ec79f0e253a6e37381909d33144c74581929d2f1e343734e959d0e064a749c6791d231d5c2894e8f886a0fca740ce811d1b144c745c6e71d131e343ab4e8782963a163728e838f3e1b52740c1bf032539fe0df814a9cfb0f440f385310b1d) (q (ReplayFast.packedGroup 6 0x211c01887e890ff3b844ef48538236168c421c667106b17cc3cd874f0d560362407c3d10a5a113446946318cea19cc10585ba8b7b19cc33880970aba24ea09bc6730ce20aec1598349008e096448a86310d4d039609b80e50b7a038a3f3c435019916f63f386750ce60b0415d800305ba003c10b85bc8ffb025c33986710ab601343ff47f180120c7c17147e78a161f6e2808380826f039416282bb026e06a23d7c11d0482114406b8a4d0be51cc63d786b78e9e1ada37dc519067104de00181370de91bce4fb858d13e91ac616b838081cb0b1415d81af01c91a1e34386c48d4f27ac12989fc81cb1a9c02285010a160392353c211058a0acc7c0804901c60d1c28f81db0a020aec1638101012e19cc33886a70ffe156c3f846a7858e142c16280bd012e19cc33886a70ab61f744688945009a020c4c046a7812e19c444288530ae627da34ec0970cea19c4489852f106919fe339867111a2231c7b288a681f3287c1138a84812f19dc3388501058e0aec07c809702061ff22d3c31f006916964f88361130d0a3608d828c8527112408d8241051b036c4b680f681370aec16281a901c5025e04b80f90cee19c416282c105760acc0d9888901363cac11dc19d131d026e338867701f20aec1628097036622240d081a31405025e04d80970cfe1cc433986710cee255c25280f90cea2554285850104760e0416582d7128e169422483fe8477019407c82c5057606bc45942118a16140416282bb008e078e0d780e586fa038e45980648137026c28582c5058e03e433886770ce6255c252811b012e19fc35888e70cea255413786f30252039446c80e30fb602f4476809b000e03e4285850111663e3448e837c81c719dc33880a7009a038c44440e58b4e08ec10840e3800e04cc01b409b8cee19c404b867f0136251c35886710cee142c16282c701f203043ed867312ae129408d850111ce013c7c6838105ae24a433886770a160b1416380f901821f6c28382c101c2258c00b87e6813719c433b850b058a0b1c07c80c10fb61cc4358867312ae129408d867512aa14042d2844911ce0ffc02782cb07023e3204bc6710cee046c33a89550d4e025c3f384510482035a04bc0f90ce219d433b89550a160b1c16280970fb603047c4802b005a3ca204bc6710cea19dc4aa8f8b1296297c46c81e3012e08fc0728842812f19c433b8a5f11b23e2c4a586fb023619cc338867712ae09bc33387930cea255422181e305521d1c28382c705820aec07080e5012e001c43f82210b4617ca04bc2c70582141c07080a7006e000c33886750cee2554221867312ae129408d80f90cce142c27c8097101e131c14984f1119a0f3c1e48f8d1282293c04d8347063e0eda04bc6770ce213e416380c300de0a141468911119a025c07140e5858e0b0428380e1002619c433a867712aa110c3a3869d0ce6255c252811b0cce00c4012892907a613c47a580ab098e253c03e880f1e8e03940014f8b8ce219dc37d867312ae09bc08d867512aa199c06280c7101e01bc11a828f055219c433b8a5f11b219d44aa8507058e0b040708f8b03c61f6c0158f891e5315044f041e381f219dc33881e503c6210c79488889f1719dc338802d00621f6c0f288429f1300ac016883894bf19c433a867712aa19cc4ab85a70416297a43fc027004a20e207cc6730ce219dc4ab867512aa012c07c87e7023a11441208f890a020b1c15d80ff10fe3d524f3c9e713c924e608e89389dc319d43398ee08d531e5c354487f85820aec005887f042e1bd243fc6730ce219dc4ab867512aa0b0415d887e94bf1bd44f2497d92fa297a7c4c7fd094a239c4b680d691d30b1c01e88e89ee71aec001487f84423d8c46c46bb807e273a342c11d0f361a1443f40f99f0e012c33b8671058e000c01e803f00823dcc7a387fd101e3e247c5806f018e252c26380f88d13071451040f98ce619c433b895704de129408d866705760acc07c86af0d6e1a2434286bb0f5e041c31d82890c0609744884f8b8ce619c433b895704de129408d86670a0213e414780f90d5e1adc34486850d761ebc083863b0982180c248894e9f1319c433b867312ae19d44aa82c10576168c2d3821b11b13e1e28382c7058200140704f738a020b1c15d8f90949f19dc338850b0a020b1c1628379008a011c1a380bd1e8e25043ed880f0102267a526c79b0e9e1aaa4bec97d060e293a48ec0450005239e13780fa91ab23544738a410612293241cc6770ce220e4296891c907319dc338883912511a8635487970e911a0e34186a095071a1c3a04a238f661aea49cc0db12da03ea3c5c79f0f1523a601f8f4680b7016c00148d591ce0c3c46a48b38cee19cc33888b311d2255a49bc041000524762998842907314bc41c48ef8ce619c433a89590cee255c2858507067224bc296801712f123a62ae888a916719dc33888b291ab0c1c52d48b38ab2157c444487f8d56035a2e2c5c50a2520ee19682e28fcb1a1c352406580ca23a47c54557800a000a032c67100ca20ec33a89390ce624ec33b8937058a0b0415987e50a36150418085190a2a145c0eb822f116601bc0a185571442289450b85730b3e172c17687fb9d3e144a3f2c6750ce224e433b893700ca20ec3ecc52f13c101963388675127219cc49d8677126e019448e852d0ab621fc09988d50b4e) (ReplayFast.packedGroup 6 0x19c4163850b0a0e0b1401480bf0fba00540288336802b005433886730a160b141638029017e1f7433a8959012e24bc296805b137e25e4054899480b719c4339850b058a0b1c01480bf0fba014628d80d8802b00a43398671058e13e415980151022045c0288f54802b19cc338804b0a160b141638029017e1f7433a8959012e141c16080e10fd2016c1658069125e0cdc03f80150a7e211a03fc0290ce219cc28582c5058e02fc3ee895d12e201fc040823b11a225142c2897a80d311441ea81e9023e14b400b80ad062e1a94382871e80b719c433982c70582141c07087e90a160cc4497801712c5014601086730ce2142c283800d00160cc409b897d125d00a633986710cea256404b801300a214b4297892f108e079c018802f0fd21f7408e824108a20f5434086710ce6025c33a895900a214b4497852f108e00bc3ee80290a16141c295832f00b6012c33986710cea256401080690ffe1ff4027888b127604cc16b88db129216a44f24069858e140415d81010422000a02dc0210ce619c416082bb13ca08844e8820f11b5014633986710cea2564069888901a6079c4f0832d00d219c4339805b0fba047c009809b0e9e1a8c05580ad02d61e0c38286e10efa1dfc3cc867512b2199c0288847006206043f48451026e17ca0b5c04b012e19cc33886670a1614042c7823b11662902028c04b0ce619c42858501058a0aec0b68129070206cc49d80511115026e338867300b61f7406989e100d2079c009867512b2025c33386df0f02163c2b4809b028205e4423823f02d5016e06986730ce20b1c28582c5004602f419c85bd00b6222a034c0130ce619c433a8959012e0b1c28582c509de13ac1ea83cd0fba24ec05e802f005a01a4033804b108e1fa444587ff047e09b449c41e7812e19cc33881e703d2211c01787dc81a7034c4f0423b8ce619c428584f90ad20e541de894481a719c433980d30fd219d433b854102f200ac3ee80d98a2a026e28584f9058a0acc04d40d38ce619c433a8959125e113404b83d1002619dc333811d0482036435586ad0e9e1c143cd871f0be60c5c16580d30a82060409bc0210ce619c433a89590a0e140416082bb0442105c46d85a91291034e33986710cea25643338241125e1134009811d01b21aac3a7879b0be2170c04b83d10d5a1c1438f83150ea20b1c285850709f20acc4df80d309e204dc1c9841d102225144a68117076e10ec02384850c220d4209bc6730ce2142c28384f90996131c2608945129a25444fa83b701cb121421d40d3812e19cc338892f07a2004c33a8959089a047412080d90d5a1c1438f83170596199c355874f0f3617cc01085070a020fe420b894881370ef40ee86730ce2251404b88d10ae619cc33889450cee23442c480831381009e08e80d88043039429585a30ce619c433a89590cce0b1c28082bb0f5e004c04d81030ffe046c01087e90482114441a40218ce619c415d8501058e026c08187ff023603943d78027065a0084009852b0cea2564285802d00621f7442385b9047e000c069804f127604dc7a040d3812e0f540f4850b0a020b1415d80ad0d461d3c36f816d025206cc1c080e2813703943d780270042146c009852b0ce619c433a8959012e199c16282b30096026c3f4802d00621f74423811f03d20f5411f80ad0d46000c3a7803d0dbe1e040ea816b0b1e1884468409b8ce619c433a895908a209043d78013023a168c072852b1085009e01080e50f5e146c29585a30ce619c433a8959012e19dc333850b09f20b14159892f0a820f4422685190a2a009c04d87e9006a090405785f3077a07743ca894511a21e5c2b981e10ef6163a04dc6730ce2025c28584f9058a0acc001802b008223a401e87dd076a0754408894511a201fc2b989c0804f0aec07287af0cee19d42a081810ce619c41638501058a040c3ff80270fd200ac3ee81a90ce619c4445804d04762632013c0e50f5e19dc33a8541030219cc338892f0042004c2d18959012e199c163850b0a020b140698241006a203c05e82cb000601141bc809a80431ebc00980e50a56168c33986710cea256404b86770cce0b1c28082bb000a1bd408187ff0236009c497854107a2113401280210fd21f7412081e90be61e543cb869f015a0134476888a804f19cc33882bb0a020b1c00281030ffe046c003801301ca14ac2d1867512b2025c33382c5004e008c3f487dd048211440f483d50be61e543cb869f015a01340d9888a8f5f039429585a30ce619c433a89590cce0b1c28382c101c21ebc3f4433980ba000a072c6730ce219d44ac8097058e141c28082c10576039407f8103007e0ce407087e90fb224bc2968979002e1f7403080028fb30b1c15d850101ca040c07f803f1ea6000a318c49712150ce615d8501058e039408180ff026b00fc2ab40e58ce219cc31888db0cea256404b82c70a16141c16282c110fe1f6407083390fd224bc477852d11aa1f744bc80e5017e006c01e8847031204d400147d990fe19c433987ff023619d44ac80970a16141c00987d904821144429852d0a5e24bc423832f005e03943ee804b03d20f5434048538ce619c433a89590fb21144120801310a61ffa459c365070224ea3ecc6730ce219d44ac80970fd222cc01887d9108d22ce33886730cea256404b892f0a5a2782444c23f0482))) (q (q (ReplayFast.packedGroup 6 0x2a4428a8a870aaa0aec159825d0d4e064c37286e70f3e1e3436a8757028e052c28981570b9e1a72014c9eb13e201fc28084f909220aec159825d005203a419989f7037e18441a486ad13d10dde00682e2869319cc33888ff120a182448143338cee27dc0c581bf13d2146c29386ad0de627bc1c5888281d300a403f81b505760acc12e804d13922a2c07481bf144e146c29386ad1eb615040508063066500a615d82c5035e00a40d540e9809a000a03fc9f10a02142c15d82b304ba145428e851f09d606d433b86710b120e0c03f80e906660ddc1aa8555067e1c943c68757066a0d1e7ae89fa866b2a447518a8f1dc229fa199c50109f21244339850b0a0e0ccc1978335069211141a38a6b14ae290c18288710abe23e2222c67300ca23f430488fa8693141c285832f14e22a1c5318a5306b60c1447943358a0213e4248818b066a27c44f6835b0d3e019219ac5070a160cbc5388a8714c6294c1ad830510e90cce026850b0a0e00341718ecb00e903a60da86770ce216241c1819501d20d5419940e980fe0aec16281ab001606540da86770ce216241c1851f0a3a140427c84910566097435383350c1e03a4537859d1ee103a607481910dce1e343ab85bd068f0d6c4f6433594e2298c2aa80e906b6064452986e505c61e7c180871305e10cce35389f101d31554793407f8a020aec27c84910566097433b86730a160b140d7837d00fe03a40c58333066a1824487855d11f90cd633b89070aba23ea199c1a1133503a6285850106fa13e424885a50d3e27f2026c04d0a7e273a026c2c509de01f4159833503b603a419986770a161404026803f008e26443558a6d038a0d1c1be861b03421b821a3c6df009904063388015118e184c453404d858a13bc03e82b3066a076c19986770ce6142c27c82bb04ba1aec3be804d077a0d1c29389f7088a071435386c4809b140415d82c70082040403e82c50a1602f4159825d03b619dc339877b069227dc0e285f30cfe1b843e887f3113a1dcc026899a8ef70b1c03e82c50a1602f41598f4703b619dc33980e313ee0714370877b116e156c45d477b8ade1f4c040880a8dc3213c2b7884c8d7713bc03e82c505761aec37086aa8d771dec15d82b304ba13bc03e82c5066a076c33987950cfe27dc2f988bb0d7622722f9c67f0cee17cc2b788c48f2b0cd42778333038a27da3c1c59d1d211df607489f08ef7140427c82c505761244370c041035d1b16450855b114911164f481bd1d62212a074c4ef00fa0ccc3398671058a0acc19d844509d6076c4e7803f0a7e03a437086c50dea1a8c0e28541117a22ec30488b48deb19c437a888481d313bc03e82c5139e00fc29f82b3067613ac0ed8445066619cc07486e100fe1b1437a86a30a821dcc0e2889c8ee7062c30588ba8deb142c19d850106fa19dc43d8883109a15c435046c5939e00fc285833b0a020df416284ef00fa0acc27581db06660e4436286a10d4606f442546e1939e1b7e01f8f808d8b0e441c68a210a4e297235dc60b13f91ab628584f90a42149c1da444586761114355c50b09f213ac1dd44ef888a13bc4da8047133d1a9618282d089df111427746a383422662350c36113311a7e439861d10f91a061b0899a89df0ccc34f82c5067613ac15981db13821a0419d850b0a0213bc1be8981037e06841b0884a8d3f3e0401e8681807e267a2f9c5f30c2315d42b980968be719dc33f856f114218744fe45bd93f63a8c4f98ee113f113be285850106fa13e44c089b5134a14842938361077627044d6838b09dd15064cd850b0a020df41b084ee8a7f19cc338862d01d218aa199c333066b0cd422284ea879b144c74f82f086671aec1998001066a28e416282bb035e263c285850109f228bc1be836105c60f3427782f9076913be03286770ce613bc49843cd94720f341c58a370a3228b2277c56f10f6156c49944eb8a1613e411e851f076d0cce35d8332883b22a44918571123d0cce1998a37145219dc2858501058a0b0415d82b3131e0cd4517837906ba06bc20e851f0a4e28e44ea81d70b1a22c431084458086273a20eca37145219dc339850b0a0e28b41978305123621d42ad8918879b19dc03282c5056628e42c6838b0aea28b4458852703ad0e4e40487d6866728a416282b30a2a146428d81d7147228b435d898f066628bc19ac047139d0cce33b850b0a0213e419d838b06ba0ed41bc893100ca15c4457423d8cee19c416282b30b1214840ea40db823608f406d43178a9a15ec19f826d9d9a1dca133c4d30cc908ee44b8ed3118107de1f481f7017d08861998505066908461ef84a90a1d079e337858e83c70f9c05e41038246040a0d9c1ef035d05b6004883a82d713cc27b837c826f115426b83d90a1d04ce08d826701ed0366083846d15061b1205ac44501ad026e120845109e21a8406b405180820d32010c0b502f600da00ac09b00423aa400a40218042002c02840d3950206fc50f409b858a0aec04d81af01c5026e28587db004300540108003007a011403fc50b0a020b1415d81e28043008433986710cea2564163850b0a0e0b1416082bb0012003400780c1044203843ee88db0fd227944b185a9002e252416d892e80d33c240a4405b86fa0b82028c021026e279200ac0150a3219cc338867512b2008429189e68053002c7b940158ce6) (ReplayFast.packedGroup 6 0x14944fe86a70a4e0e6415d82b304ba184c302867f14c11816295804d0cee19cc28585070c3619342b8890f1df623d419782cb0c721812309c06913ed1846460881d0a5e22fa032c06907320b1415981d70a560aec12e804d0cee19d416086a700ca228c450852f0fea205a032c06900c9163e30886770ce224042b8890487330e6428d89f48b0b1bac31386f70f4d0e661cc851713e90e6616282b300d2075c15d825d00520cec35389fd00de0ebc032c39913d1005604b80150ab201921d7c6770ce619c445388a51142182444f83450ab2226a1ccc1bf13ed01be15982c1045e19c4199860f00de2884326861112090cce33b86750ce2227445388a31142223c2e4856f151101be15982c1045e19dc333860f037e06dc113806f11be237432783c70b1e1cb41cc40698052013428384f90a3a147c03489a9075e0d4c19982bb0566097428e8a3b058a0b0429089d50a2a28dc11786a7044e184a034c0290b0a01a2199c485066610ec07386a28d571d6428946a3809a0b1c28582c5019a000c04f8f87003e03022a0c6770cea150447588e30a5e23922c2c3af05760acc12d83330a420acc28e82c1045e0aec12d85150d4e27d4309858513d1184e2908515009a19dc33a88df11c214bc43788248b0b147c28e85210a2a0134001886f069218640ae8161044e2844003897e80d3148428f851d0a2a26fc03489ac8a8319dc33a8829105614b44134069934a271c4e486770cea0b0415d82b304b608bc113825311be2384037852f0a5a171c034407f9dd20522014c02900fe26a451e85411472161428d8525146e19fc51d4585947228bc02686770cea142c27c82c50566075c2c285170a4628dc51683b5071621bc1a486130d55161651c804d1476193404b85850a3218862c68a368be728ec16282b305820aec7c289d48b0b0b1415981d70be515062a085850d89150615982bb009a096c074c10b0d76027203fc02900fe03a44da8a7114da150428d852514d619fc537454180fe29b402686770cea0b1415981d7143206fc31085170a4629ac43783490a82206440f852d1041188603f8a6d143206fc16282b303ae29c402686750ce229bc3268097119e17cc28c86a314d517ce28584f90be503a6014807f009a142c27c82c5056603a428b85250a46075c1da85a50c411c962aa86730ce222f445d860b0c123c52379c2531139184e3098571107a24f4299891e8dc320f441f852d106d1b7e33a867110722112310c2c50566075c33b89c1137e26944d686210d5b0e2c2dec58d116d03a6014807f0b7a03a435686c585760acc12d83328d77013428082bb000603ac0308102847719d4338823a8d5719dc33a88b9116e14b445446138cea19c441c894281d300a403f85bd009a142c27c82c50566075c07485190be70ed42d2423b847617cc2e485c7112517ce3388675047601bc2e588c28b4b042c05240e980fe0b1415981d70b4a155430985f30b3a03a41a382511d311a8e297886f104517ce03f82c50566075c2d286130a5203a47478a7c81d315542f987250e4e1e343a187570dd203a40c9469f8f3e1db2340c2c1056608bc07c806e8c2701fc2d280d30c1e184c33fc64d0c37163404b4613809a000c30782c50566075c2aa87830f1a1b9c39285f3068e09440c886a3033a002c50745f388d217cc1c183428c1f2a240df8a248c1b3c2c0a545a59516289c0df85a48be7013405280e7066516f616282b313921aac4e089c703b6193404b85f30c42269428d85bc8be7025c33888bd071626b428c85bd8b1a26fa03fc5150a42147403f81b50b7a29c450c8a6f0aa616742a08ee68b7b01fc2c281b509d615542de85f303261b9c3c687570aaa16842894605951a29f47708a508be7094419945a58b4a289a2dec521144e14742d2c5a515210cce02682c70a020aec08580030666027a2d2c555044e167c2abcee9029514fe3ae851280ff147c275851d0a42145433b86710b120e0c03f8a7114de295c2a9859d0a7e155c750455f8eaa144a2abc41907e6299a29fca7114de16742a98a1908d214fc2a085130b3a1d543ab879f0f1a1c4c36a87a105ea05242e986268a8329ac0268a0902c21f8c4ba453f809a0b1c28082bb04a2042c04e800306673d44075407f8cee19c42c483830a3e13ac28e851505760acc2aa807f0666096c1a344ef88320bd2222c953108214cc4934349809a142c283832f1df20cda1a3c04d066b042c07943338aaa147c28e85210a2a013423483430e461c94393886f0f3e1e343a187130eae1ba419a825103220ccc7ae8346866b1454026852110de155419a4347809a3c8453043358a2a03a40c881950666144c34e851d0a4219cc2ce8605144a3c0c4194333832a06840ce89951416002c09d40e98a26185c306801480ff013403f833f0d020d6c7718a5280ff298c54387230e4a1e7c3c687130eae0bc419a830514a500a601489eb13e227f403f850109f2124415d82b304ba0b1407485270a46075c08089f70c9a27ea074c9fd00fe140427c84910a160ed415d82b304ba0b144fb89ef071603a4379851b0a2e075c4fd864d020103a62aa86770ce615ec18b893f0eda157c3cf86e5031d01fe4f8807f0aaa14742908515009a27d44f483470eaa1d5c3cf878d0daa1b9c0a3818f02c206844b28557130d01fe2908a270a3a)) (q (ReplayFast.packedGroup 6 0x13ac199877b05660b0411782c503aa19d434e834900ca150430c85e30b92097429888f68c1319d4339892b0c1224922f1ca3d037a289a2ecc5270a360d22299c5e70bb114be33b86e10bc614cc297891e8bc719dc33a893d0a6224822b5c0150d46025c7a786750ce214a452d8a81150e29ac2b5860906861c8c3cf87130daa0bd477284190446178a36ec16102911aee11784448b8b12141a94445912219d433888bd0b9222e2199c0970ce619c4241862a85b3089c2a041dd8ee21e3a074c7710f45025e04b80e90a4e14643ac4097802a03a4293851f0d1201f415982c503ba148c28c804d0d761db404b8a850b8a0e445378353088a0b62072c2530665025e07485190a4e148c00a807d05660b1428f81dd01ca1a2435d876d012e19d43388a1f144a17143d0877c85b31db435d801501d2149c28f868900fa0acc16281dd0a461464026850b0a021e0c04b8a8500ca17141c88a6f069e000c7a982d90701171633b8675103622e429788b6812f1db435d801501d2149c28f868901ca106403e82b3058a077433a86710476088c77286dd0dee1d743ca87a1012e233c2b685c48f4319dc33a85c70ade23223cac6750ce222f42e388b88f0719d43388a1f144a289c326877d812e233c29788228edb1aec00a80e90a4e147c34480e5083201f415982c503ba148c28c86730ce20e0c17c8065143e2a1451b823b0a9e088c0a586dd0daa1bdc3cf87750dca15f4791864d04a23dd235dc0e90a3e278a072c0e90a4e0b1428c804d05821fd407244458912273a072c01501d2149c28f868900fa0acc16281dd0a32039417d844481cb005403e852705660b1428f81dd0a46146416080e50b7b2a14117823a81d3005403e850709f20b1415980e90a361484292843b03b629cc5198a79038a16f41ca8a61047605441a480648b7b0054074852114f228cc0e2851b14e60b14159807d03b613e428583bd0cee16f210bc2c10576085c33b86750ce624f449f8f6311ad08f652d8395150103a611e801500fa0acc162851d03ba145c1a48759088a08f428b87590692005428e876d01d1111653980658cea0192074c07d05660b140ee84f90a160ef433b86751442287c35d841d01d21b842b884448dc319dc33a86e0847b005403e850709f20b1416082b3087608bc11e81dd0d1208ec53e423d8566005403e86730ce20b140ea84eb047a1dec3168a7f143a28cc0de83af84a60eba3bdc6730ce20aec159825b04b21224315477382ae3b9a35dca17072a2882351c6bb0d462972037ce8d1e450196032806f104214b440c46898d121db60de81c714711a263448a148eb30134437472d946e06f450f46eb85ea1b7e74e86e480cf0b1c28582c500ce02f2362c19d03211aee1c8839514ad1ab61c6860c8d470e345364681826219fe2898f5f0d8d199e2a186aa8c9f186c38a441d8cee19c420e462180d21c5230dc78d0edd184e3ce86c7025918462a5859d0c9a0e62307ce830e1118162ce864d0c4d17ce38382d4888b14cc49e43998c4e0d1e74987a080cb19dc33a8064868b05740964025804a038219ac54b0c9a01a63c6876f0af9005600a8069066a0acc15d86710ce63bca19ac6710ce618ac2438a3280d30b1415980690a4a14740eb85230a2e19c433980150c5a18ac026850b09f20aec12c8489076a169428584f9076a19dc4d289bf138226b44da81bf0d59039e2a78e9880d301a429385210ce219cc00a862b0c5a142c28384f905760acc12c848901ce121c1da843b0d4626ea034c6710ce60054315862d00d20d1419a82c50566075c02682c1057608bc12c80e7014a0bf406943458a3e0cd633886730c5618b428384f905820aec159822f04b2039c243843b01a1054e074868080d300547a789ba802b01a400a81531351097607486770cea09743058619121a14cc47a425d8cee19d4339844482a70b1415982bb02a614940eb825b04ba27aa0a9ca39147a28ec326809702a6146c3104153947228f451d864d0be5040638b82f481d319d4338809710721b7c298892c81cb19dc33a861080df14bc29888ac80cb232440f8533115500a624283f2802b01940348029009a0b1415980150a4e148c0eb80e500de0acc160822f138226944e3864d1f05039602689c900df0ea42d2401585760acc12d806500d200a433880150a4a03a4037815304ba27044e383350c9a094c453406f805201a403282bb0566096c00a80e90a4a141c27c8101068a039416282b303b601bc4e34345805201a403282bb0566096c00a80e90202149428384f901ca0cd628584f9077a094c2c741018a4a141c27c89c101cb0d1c07240e9939203a40a9825c81d314941a3850709f2039621d80d38216034200ac02900d2019415d82b304b60b140eb83990c0a005428b80d3009a19dc33a80e501d2228c450852f10de205a074c6770ce6186c305858d11950396034806505760acc12d82c503ae0e6402681bf01d22692069c6730ce2034c12988a7114a182444f848514e50056014806900ca0aec159825b058a075c3028399058214a4117852b002a094c1d7833280df141c27c864d04760394080401585660b1403481d70576096c03280290676013430781bf0c9a269400a825300de0d1419a460584ba27221a3c485068d0e664e0825d809a03a2032c9fd0aa61a9c2d08e9900ca) (ReplayFast.packedGroup 6 0x17f412884f88ef31fec17947718eda0bd46e0476f8ec2374a3b6c35b1dad1dae38382c68bc7178c31d87ab0ef11d8610781308ebf11a41df475d82c23b9a3adce91037a3a5c0c74759974a3c6c61b4757877e11a41a04755837a063a038c123024e01c44cb46f38de6047a3a9c30905e50efe0c8856704a20efa3a8c00f032a1d2c3a7c15702751d2e1aa855d05c60c0429c4749801e0d5417382e307ea0c042ac4747861e2b522d8c5e70b611d16092812101991d0e1c68ec7067d1cf602182578216027212ac25504ad1cee109817102791cde1b08ed684af095c164473386ea0b9a397c3610e5b02a402b471b833a1c6a393c20b0b7d1c9618382f28e370594096471385021762382ceed02591c0e1ad87019d7e0cfa37cc70b0cc2159a37bc03f1dc51bd613981ae8de71d343dd46f18c6e162c2b046ed801e0b9a373c1a106c21b840c885fd0c6e094423486328dc306841b085668dab2e2c2acc5e70b5a156429a46c787060cfa361c00f027d1aee19f830106aa0b8a35cc361067d1a9e0058f5482330e3417a40d982320362351c11b142503d608d80f48d43046c7a6409b823a026a32bc66d101d0a4e24f82928b8b011c2e240db8896036a05ac11d016917c633685f08bdf19b42f740f7823603da07dc11b01f519563348654823f19a432b40ad823e02b206ac11d01a9035e08e80d68c7719ac31d469d8e0a1ae234dc74f0d851a5637b86f08d271bdc34a468d8dee1a32348c7430d251a2e3a1868a8d131dfc39746778f2e1cda33ac7970e6519ce3cb871a8ce31eb439e46658f661cea331c7710f0d19863c6876a8cbf1e3434846498f3e1d82323c79d0f0919163ce875e8a271d6c28944f18ea213c2321c74b09e1189e3a484f08c331d1c278460b8e8a13c2154c70105511826326854b0af9041e08c81068157047c055410982320422133c67104cd180633a8f2e83c7049c0f145ff801e0b92010c007004104ce24d81328183049c06040bb824e02ea05cc127017102fe09380be81ff048c07f40bd824e02f22c9c6770b25164633b85908bfb15541a045e38cde39f2070c12501c1176633986488b7b19d430045a58ce219922c7c6750bfd15ae33a85fc822f048408b45418ce2198a297c6710cc114a6338865e8a1719cc32345078ce61912280c6730c8507de09381f6877f18dc31943bd855213c4799870286f30ef46cb8e51033a0efc1bc44f988d218d2275c1430259111637c82a8877f07f434043bd844e0ee41de85130eaa1e7c36a83791a0a0efc0a5441d8216027a1dfc2510a261d6c3a187270eaa1e7c36a81bd17fa0efc2348064877f06f45fe8043036a0d041a1836107062ddc0a481611d722b921decda10773067428987570ea61e343ce86e70d8e06440fe8130875f05740a44379844e144c3aa87570f3e1e3436a86e70292052c0c88f2302c205740da8bfd15ca341402181a102162ddc057809c8693010c2d243338b3e168473842d98a263a243b741df877e13dc1dc41d983b20abc0ef42c786b60b42162c54d067d0b063d986ec85773a7436442b38cfe04b212ec7530a25062633d834308d206241f9423d8a9a3aca11dc4691d65085e31381a98f4a1c9a0c4c4191d41054e33d814f868603e623483f281cb3b141a140e3860a025e7bc82f080cf3ddc168406582163d62026ce9b029500963a1869a802b0b14160804d00ca005428c85270fe900560328097002a01f4026850b0a0213e4033851b0a42053c1de80250b8a000c2ec86a301c605cc007800b11aa0de420e89170d4229b2071c4f90a16005403e80670a420ef40328151029e013404b80250b8a1a8c29280f901ca1114001851b0a020b1416082bb1dba0624004800506f2276c10b81a901c615c437a8ead1471039651d8a89038a0972012c01500fa019c0328151009a0b1c28382c11e8e032c012800280cf03e4072852b0eb2019600a807d0a1613e416282bb0566019c28d85210a4e0ef40ed80f904b6054c2ec8065146e08f43798a8682a7019c290851b002a054c033852709f2142c00a807d0a420ef404b804d047617142ec86a30a5d08ee15d82b301f2096c033852709f2142c00a807d0a420ef4353858f13ed054e51b81c51501019e04b801500fa0b1416082b303aa019c07c80e50a3e146429184350d1216f207ccf4f012d039600a80f90d1213e4285807d077a0b1415981d5012e013433b86730ce20b0415d825b01ca171435188bd117622dc44e82d90c16145c35d8a9081cb0aec159825b002a03e434484f90a1601f41de82c503aa1a9c072889c81f30b14159801500fa075433b86710582145428e858902a6287c3968a5b01f208bc1c1860d083208ea16cc56b143d09765378a910e4a28ea072c01513ee0e544f74067858a0acc00a807d03aa025c16082bb00ce054c344806504ba0be42918a3b045e3d3c12d80e51521097616282b3002a01f40ea806702a61a24032852b0691054e16282b3002a01f40ea86770ce214742c484eb147628943bd8333037a0ebc5484067858a0acc00a807d03aa0b042e1822f00ce147c344806505f608ea033c5c305660b04117852b058a005403e81d5012e013429484eb0ef60ccc12e86a7005212141a880f301e20d24062806702a601942a082d90076178c2e48a1712ce0c24304425d802a01f429585c30a52)))) (q (q (ReplayFast.packedGroup 6 0xb1a0e4c305058d058e301819d0a42058c1358e3082c714840b1851b1cc5058e53a8a77033a0504748851304ba3a5c77a87171dbe06440c7871b050e2c6c00485271c821a04096823704ca058c22282c103921aee1c6865e8cf319e4365465f8d760bc22acc46905f70d6c32f414f829e3a4477a855906b60d0423485130e1a197a0a7c14f1b46156417d8d8b06b6144c38685150d4a3682181c30308360bca2acc76f05f6053c3c385591b0635f47488e971dea19843738b730a261c5c0c28bf7007a157c7418515000636040028ae10b9705843d145ad85e6172c29d45598ab2053c64445598ede0974323855f0c923a0c28987171d22198477a8e97029e1b9c3d085151e9e0cec0c285590b5a2cac5bc816b0f47089c0a4416b9316055c0b08a95001200e401b82e305ca117c05b84af02d6143a2d6c515001a3c6c1bb82e513422ffc1b984af07ea1004204850f05da300c32d85e70c5618dc2d6455986021e8c1798f1b08322ffc1f783f307ea10242348c030ab217f23d1c98b06020bcc20c83ef07e60fd4200840908d20bb45be85fd064a15645bc47a185f6053c640479f88620fca3c3ce910cc23bd474b814f1afe1b9c5bb814f0dee34123b7c14f18f51d5e1ad86e19d22144c77a870d0dab0d04234865e85f7053c17d835b0eda144c1c1870d0a3e368c1688301086a0bfa32fc3f10bc70fd416a42fb829e0bea2d5c40905c90bee2c58e911d2e3bd4330851f1b06283450786e716f600342d582fb06ee0b9417f837506e61004216850e85f7283c506831b06320bec17683f28b570e0c17c87a281b3130406c458b8a3e368a1a2c48707e1053e301819d029e09ae1ad8e910a26097477a86610e1a3b7c1a085670aca0b4416a8131025a125413585ab0bc506161c68eff01f20bd20acc41907e5053e33f8345029e06140ce858b1d22144c32f8e971dea198438b8191031e06d414381bd036e056436a8515102e2e846168e271d760e0c17a834301f3106407c46d5833a1c7428a86d506aa1d5a36ac16d1589162e2c5814e8d8f121c687458b8a2a3272275c76904b90de617384090edd06160c285151c6106160ce8e911d2e06440c78287036a097476f86611dea197c28a8de10e3a06f40db8b1b189605641968bb50f421b1c75d414f868a0de40c2814e82b306741b0805900ae1b84096833f0aca046c13783c902ba056437f42db8c6a18cc1f884050812176415585a509b20fca0c2c19d1d223a5c0c781bd036a0644128825d1dbe157c3c585130e2e198477a87570dce0d540c282db08d2121c1a1838309d62f9475d8b6089d7067438e8ad2864f162c31642db9d223a5c0ce819104a2157c3c586350c960fcc20c82270bb506167a7871d09d6061417180090da90616180878708b60b6c36a832705da04941618127057e0614019478787de0b9c20c800d00120bcc54d46d595463c6c54944eb8c6a192c1f9841909d5053e0a78c9c85db11cc23d850e829f06741a28e911d2e063c0da819104a2097476f855f0f16144c38b86611dea0de43ab86e7029e371c6e08b7f0e362bac36a8469067a18d4319864b0c6e158c1f984190baa14b417646d59d223bd41a18eff07063aec604414f9d22198474b8ef50eae0d54373819d0322094412e8edf0a261c5c3c3801505c60b9c0a783eb0da91e5e78d879e8f0f0034004812d170e059454b46d588aa106418086350c66196c1f884050812176415c850f064e0bcc3cb414f86023a443308e971dea1d5c1aa86e704ba191c76f855f0c92203c0a7833d07e6121c239847b07de0fd422d82db00061e1c78d86d5170d1e1e19d80490fea143c19387971dfe1e1a3fac2c30572048c09381ab00f50de619d87f506f237123fac7f506760de40ce8e911d2e063c0da819104a209743238edf0abe19243308ef51bbe286c50e87ff00121d5c1aa82e305ce0c04193832b07ea15646f1840d0a1e196c31a862d09a2162e31b85890b16158a1a2c3450a3e146421a87f4901718cc2ec82ab0b491ffe6ef871b15e11ff620283f0868b147c28c8e910abe097474b8ef50cc2192476f86470eae1fd41a2835510161fc440782ff0ffa0c043ff48179b922c2c33f871c90233b7c38e47ff87de0fd43ff4345833a37241a28e34901f10241f7480b8706053a3ffc55919d51ff6590871b1ce51fd619d83791bc11fce5c581bd16791fa6289838d02011f8e1c58ed68fbb055c3ec47db8e2e0bca3ecc58d0a711f5e076812301fa143a3e9c0250dd11f4628c8d808f6715942b0819f0c751ebe2c6855f0a263a4434f8ecd1d2e19842bc834103261584325846904a218dc31747ad8abe3a44324869f1d2e19840b347ab8cfa063a3d3c009063e0b923d2c24107791e8e19f835506c20b8c0068b7a8f430d541b0816d05c60034550471d82b604b2329c7fb0f39190e0e2818e89430024172426987ae0b8a0b3c58d04d2070c0cc819f06be059a0e1c1c30ca615e2134c58d0322063c2b18565050e06e4250826902cf0d5c1de86430bd61c7429a853702ce0c4a3cfcb870e362a5a3cec38b05e91e5e6e7871b15d91e561c582ec8f1f0cfc2b985648eaf06743ab478d833a303c3c3858d0fe20d542b24787981e1c6c55242a98d360aa23c2c38306911e0e23483428eff3cc43db477d837a052a275c4eb0bb51dee344864289f3) (q (ReplayFast.packedGroup 6 0xc6c0da807b09423a442898e971dea198438b870d03921b9c181859106ae195c0de89cf00420e0c32f835f058e099c5ce40218eda0cfc1c282f1148e2e746148355000e02bc180803d013a00dc03a8021022205f479c43858eda2c1c18482f086af38bc1c2876d071a31220e4c5130e1a398c72081c91c610c0e0da86031d22144c77a87170c5a195c0de83030f0a0d5a1afc30506122e7475d8b0686af1db419f834305ea2924522835f06ae12ec20d8758870b144c3868e2f17661b1c3b683831d750c0e289870d0e2e3a4477a8c49185226e44db835b0eda0c1416783030bfa0e241c284950eb31ddc23646578a42195a363ce2f046e2c6232fcc49039230a232bc5130e1a37140e48dde8c5b3a4474b8ef50cc21b9c2c8c5130e1a06d471f8ba31c461db41c185211b9a06f461a8ebb088a2c3a250c5911a92164418d8e911d2e3bd433086e7094201ec0078e911dea144c38b86bb17d23c6c5b244a19d223a5c77a86610dce14846e681bd0941176e75d8b0e8b2301ec007831b0b2239047488ef51eaa13745da8c4b06c217661c6833e8b2301ec7488e971dea198437385908b2b3aec5784591801e14842c881bd09ba3d5459b45919eaa2e122c0cf55176515de1838ad68a6b003c1c18581067e0d0c1aa846905ce18d4315825104ee12c40c885d9032a16dc09f431b8a3206d428f8e631d22144c74b8ef50cc21c342938de1037a312c18d8e310eda0e0c163830f16363aec3738bb48637147c2938de1037a312c74886611dea3a5c0da807b001e14d42fe833f08d20e0c37383bf06362ed229ac3611e362ed2222c30f058d0de677a834086373b5475d80b1032a04ec09f8247030d07c6007859503ea07c409d417f82fe0c46109813c85f71c8475e8ea684cf002c75440578342015a0c1c1a10e59053e3d5872880f70c440a785130e1a3a4477a807b04ce060c18d833f0bfa0e2c23482fb1af90c6e0a783110a261c5c7488ef500f6099c0c1835b0f0e35f2188c14f1d22186c77a8e9700f6060c188818f03420c6c1bbc33f0aba15ea188c14f1d22198477a807b030607141bb833f0f1e0e2c0d0831086ef0d840a781c50a261c5c7488ef500f6099c0c183771e361e1c5ba43778f0e2fe218dc38b07220c465fc8f1b16e901ee29382671d223bd403d85fd02d711a4747407b82d6053c748861b1d2e060c1ad8d63037e063c2ae857b071e0e443e8835b140a281c1b0855f0c920ba43d685e90a6a0c4403d8ae082d7053c2af8e83030615dc0b587af0a3235ac160c227029505ae0a78e911d2e15dc0c781a10c36099c0c1856906aa15742bd8579071e0e4419e866906f20c6c28c81831e362de40c182671e3626344c4898b0596053c2af864905d20cec3d6843d0bd20b0429b831902d50c6e0ec89a11656268c1bb831d06360c642c882ed11890b06222840505810de60a78e910c3615dc74b818f0aba15ec1c8818306f22fca2bbc14f1d22198477a8267030606d40df81c517e628044ff8379067e17f43c7838308d206841f88b71080a100476a80b305810de61b08f1b16e1099e0c1814f04ce0de46c545598cfa1dd21bcc38b0eda35fc74885131dea1c5c19f836116ee003432f42678306099c2938d6884cf053c0df818304ce35fc1ad87af05b714646d042678306053c0df8e8d031e06845bb855f1d06099478d8bfc84cb089c7724183829e099413382db1d223bd40ce86611d2e063c3c7835b06c207140da819104a2097476f855f0f16144c38b861b0ad2170c1bc851b0306004c2ac838b068611a41f883f30c6a18cc20c864b09b2169425887950aee17542ed82ab046a17642d186568ab330947558b9a830715a42ac838b068611a41f9863509b2169415682af0542060c0aa455996061c6c712437985b63a4477a819d0cc23a5c0c7878f06b606fc28987171b821b1c1c583f308321dc216dce911dea06743308e97031e1e3c1ad8361038a06fc0da819104a2097476f852718122dfc16d85191b8d0b6e0ce858d0e36158c57586370c59099e132814f0ab23a4477a819d0cc23a5c0c7878f06c20d540e281b50322094412e8edf0abe192428987170ad2170c1bc851b05b611a41a1838b0ae61d643c68563001218dc171826706021f740aa478d8eb21c6c5558f1b15350de60ce878f06c20d540df83790f0f0e2c1a1876f88d20fcc20c879c86f32e0400683788c5b3aec1c187830c6515660a78e911dea06743308e97031e1e3c1b08355038a06fc12e8edf0a4e14643c687f10f2d09960a78e911dea06743308e97031e1e3c1ad81c5037e064412882651b8a30a42938e2307160d0c23480651a5d09960a78e911dea06743308e97031e1e3c1b081c5037e06441288265077212841c5834308d2146c31986370ac616345d98f1b1891128661a8f1b17450ee61288c0d1b9a0e2c1a1846900ca344a132c14f1d223bd40ce86611d2e063c3c78361038a06fc2938163981a3c6c5c2414f877209940a78d8f02c612846c18e910a263a5c77a86610e2e1b9c0c28b7b1e363002250c35b1d22144c77a870d0ab217f2196c32d0941053e293814e80f72dcc7558bf680ef01ec0008076888b0fc41f7842305d90b06176850f085a0fca133c6330c5a0a8413342878c6a18ac13b85d884d709f42ec42658a42053a0b1c14f02c614846d14237860e) (ReplayFast.packedGroup 6 0x55c1bb858d0ea214dc0e1833f0682158433685eb0bd20e3c1c3849913260ef21bbcb3900862d9a0d9c021030a3a4474b86611dea063c3c7836116ca008474886611dea3a5c0c7878f01420d840218b36830b3a44050803f007a2fa2050c61b1dea3a5c1c881c500e30ddc0c7402180f601c400780a100423a442898ef50e1a0c9c65f407180e2146428d807b0142008474885131d2e3bd433087170dce06cc0c28255077d061628987170cae2e240018185007a30421dfcb691d522fb212ac1bd03e906ce26e8f55167606145d340b183423dc2038c0a100f602c474885131d2e3bd4330870d0dce01c40058007001e2a842228ba080e301ec01080a101623a4474b83bf0322065409d813f048e082c0c98ef50cc21b9c35586ef04ba191c2af86490a261c3400a82090366089c1a0846907e20fd416a84a10b1205bc639807104a916262d68dc8894318cc3168588877f094403d8021014202c47488e971dea1984373825d0c8e157c32481b3068211a431983bf032a04fc09d8247094216220d9c35b03662e847aa8d32816302c40058bbd0c033a4474b8ef50cc21b9a058ce911d2e3bd433086e7016116b61f883f5081216c46f48bbf037a3c6c62c45358832084e1fa83ee83670d541b0874905ce10245df8f551aa902c65de8f551a9d028628a802100f602840d980b10016001c1098e910a26157c74b8ef50cc21c5c3868e830c921b9c28f85210b5a14d2109c07b000e002c050851f04260d6c74885131d2e3bd4330870d0dce0b4454f83071749084e18d8b9e816306cc010807b01623a4474b819303ea09447488ef51d2e1984373855f0f16144c38680a10a3e1484109835b068211a431a86330c9618dc2b083f307e210641fa85d50a5a0b3a2c1c41907ea0fb2160c419046f121c1f940b1816206cc2af8e83058102c60d980210142147c2908dc706b63a4474b8ef50cc2064c1a086e704a211a405885830c6906ce01080a100f606cc74885130abe3a5c77a86610e2e1c3474186490dce08dc300800b000e147c2d6c5ad06b611141688305153516b654c8b9b02c20c242d681488c0308dc0de8e911dea144c38683270c01196e0ca874e8c0302847488ef51d2e1984373860117ca3aa45b042379d223bd474b86610dce144c38680a100f608dc00580070a4214d65bf8445152d08de7488ef51d2e1984373855f0f16144c38681b5014201ec11b851f0a42084c1ad876d06820e0c23485350c960fcc1f8841907ea175416785e7060a374a109c5130e2e084c0018b7f007a3022300c4dd1eaa2cc227cc2b7057a086a11bce911dea3a5c33086e7036a147c29082370c020d6c3b68341070611a41df8535032a197409f821509f213747aa8b2c8c032dfc7aa8d0e846f08dc3b6838d192908de2898717042706146e041b3804206cc0de851f014201ec74885131d2e3bd4330870d0dce084c0058007174a2e7c11b8a9e84273a4474b8ef50cc21b9c289870d0142084a2c4c27d043514d62c486f10c5513e612c84a18c5a0fc2109c213064f0d6c36a4213973e3aa461541b3836a008405081b28163144c3868dc71b9e2e1c3b6838d070602c460741f1890e3a3a0d9c51f0a42371c6e7876d071a3a442898383181e3a5c77a86610e1a1b9c5c380b19d7608dc57940a18162028425040b1814201ec0d98e910abe02c474b8ef50c92160c0c781930ea213e20d9c521193502860da807b001e157c74180b1014206540d9813a814306d4058807b1d223bd474b85350cc2157c741852103220944193865b0cba02840d9c1570f45028603d8e911d2e06f477a86610dce06d400a800f0b8604ec09e8279042607c4300865f0fe606cc050804316d5197e13c800f034a3c6c4e182c91eaa156e1248243022e032a0f8c00f03e22ce426e8b6683e3003c7aa8f1b17d502c603d8e911dea3a5c29a86610dce0974323855f0c92144c38b85210a3e003c2e186c7032a04ec09f815703e2082c2c482130162197c2f385af0ab614da363c07b1d223bd474b85350cc21b9c28987170a42147c00785c30322094419380b10c02197c20482130b8218a41f8465f9ba62e2c35d8f1b1825180612e86470abe192474886611d2e01ec3a4875f1db5084e20482130bfe0fc430086290b7102c66e78b870d763c6c607402199c6145405880210ee601ec32f85130e1a3a4474b8ef50cc21b9c0b18021031e065409d465f80f6003c058802103e902c628a80b10a42144c3868ddf1b8a0d6c28f86a51b99058e005800717662a742228b9c816301ec007802101623a4428985191d2e3bd43308717031e1b9c0ca86c702761aec0ba8162816301ec00780210cbe06540d0813b027e055c1238e910a26157c74b8ef50e2e19240c982510a3e1b1c35d80150a4214d46ef8a1b170a30343a5803d0bfa11a4319863504fa160c32e80a101620b22363c5211b99197e0108e8a8caf146c6e8462d8b6e18ca0a2c227028916be2f385ae8837063c0ca8eb7027507d63b9841a83e3003c0f881f505c616461f08f3e89431dcc03d800f083704ec0ca8e8a86370684745430386c20d6c5bf402180f60c6c010851b0a2a39046f081bd1896128471885130e1a0b1c18083071636001c0c08037015e0c0a1afce910a263bd438b86ba86af077436c4303827604f413c81b28393032c22c843a8043))) (q (q (ReplayFast.packedGroup 6 0xca44194835808220d244bc1a10f1d224e2aa833e8f0b093c3c241b388c606ca448c30f05a5223e1ee80bc91170e540e3860c9113186c36b4885889a14b42f8488383c2079a43fcc3718a60e2c61f487d848217c243ac19b0d010e162a783848d371a6c08346d98a961b62101ce830406052a439c43707e521c621983f283b715642be41d585860ac40ea852103b51e9622887a490df10241f848538a821474297484f8242048c07789ca9097005c4384181830204ea423c69d01ed211635e86fd906203da275c54509d51b9e12084510df90aa6336824108a21b9c2f8423384660aa40844779860a1de2421c45f01c121060e2854f0af520fe28a85a4881b110426184f08817102c20682608d8b152436246978722071c34b46798a2219e241ec35107ae0d4a170c00905c120ee32486c8907300047ab48378a9e144a399c00d0e6520d61b7834c8df713d427b86fb05fd1ea61eb850f07e61ea41f8483388020b92415c42707d920a62a58ee6904f3c7409647e7824204943f345bb8bea16ea275c6390b3213aa412c5fd0aaa3b3a31dc26f0c75208e21b822e90430c3c182896e8ecb0c3c2f382d30eca14ea3b3c4a7099e1d9a256c043021606c603280eb095a040a0d6c1ad056e06c20cfc54d033d0f560f483d503cd207e22a843a834b06940d3825e8ecb1c343b2481d808a0ea41a7481b8956142a40cc3dd0181205e0b8824902711ffe28585c08fa3133c3e847f586ba0b423f9c4b70205091e09f824702751f7618782d08faf001c0b983ba8c9712bc13043bb827609e409e437f87ae0eea1bdc37f09fe0dea31ac30705a105de325863482ab05dc0aa47ab8f5614ea3eac48307e51f4622a82108f730e441a1469786861a5c04547b3824e0494003817300651ebe12d80ea8f5b0c1429c82f10f571c5c3b247a988a6135c13047a189060d423ccc35b067d1e5e22b858e8bbf10dc1f742a189b20a842ef852e8f1f15240c7478d82c214ec2c481488f0f115423180ce882b03840b68415082e10dc25383f28f0b11942de477789060fc2287c4a9095e0fc2039c07900e607bc05f4015802a1f5a176c01505d9084600a8210826f005409b42c9802a3cda130c0150a1d097e00a82c8843f097c1558260843b087c15a821c8dbf1b7c178477586aa0e0c1a742d985b215f233cc67902611dce1d483528ee3121c076476787d612323afc24108a217c40f388f10f311d3e0b081468e97003c09d474984a63a6220ec04308391c162ce85128de30d7476b46e79e62189a36cc6090b3a0b6236ac19d1ee113ae27585668a6314c409646c78cc2159232fcee91dc91976023848506a1195e3e9808a8ca301041b7834e8c8f0e341c345d5800e1752316c64704b917ae113860c8bd3094c0c945db9e260cfa2ebc15d028d17560b9813a8b5b165c289414f8aaa053a2cac15d025a3c740a345899e1a1d9a0a7c14f067d0f3618283cc8b0b179c2ea4581890a3a3a2bcc54f031d15d638b82f08ae716140c945618a9e0f32299c5970a6514de0df814689431c140c840238046030224cc04301d6018404e43bf8e0e0b4a0eec5d703ba1aaa036c06d1ef90ef62aa8ed687733db4096438f871615341c3cf11067d0e160df8e8a86ef23c43dc431d83360aca033c30500cd08c67bb82f080cf019c17840bb800202f405d81f3007107d625384908387003c17141b984fe06ba0d9c031049a03820bac58d09d615920b1c5e70a6d01d603a851b02c501c67488e971dea186c0384169814a027c0b3c1eb0181058e03d807500423a4474b81670eda0e2c0b481bf031e068428c8163174505a628c8dcc82cf00847488e9700f605d46e281bf031e06845ce8163801607d203ac02100ea058c1ad876d071606cc3b6838b07060d6c289870d1d2202843308ef5036a1e3c0d08167088a149c61a85db1745058e0b181751a5d058e03a802100f604a4301816306b61db41c5816903671ebc0b341698eda0e3c1c58e911dea0d6c2fe81410abe1e2c32485130e1a19840dc85730aea158424c846d0e8219943ea87a90f66059c22285e70bae14dc118816882cf149c71f416380ea00840ba807b1c5e3a440508c290a261c5c2938e2307160e1400384dc80eb00840ba85130e1a3a4405086611dea06cc03a835b0eda0e0c0e187af1a8d01d62af86490a261c3474880a10c36198474b807b1c5e29245228dc5185216340df85790af61ebc0c7865107160d541b08167032a2e740b185e9007a01d20d9c02102ea144c3868e910142198477a831d03660d6c3b683830716070c3d78e3e83673a4430d8e2f1b8a06cc2c681bf1d5d0c7601081750a261c3474880a10cc23bd474b807b05d206cc1ad876d0706070c3d7818f0342058c2c041c386b606d40df878f181a377c0d084450b2a2e120d9c55f0c92144c3868e910142186c3308e9700f638bc5248a451b8a30a42c681bf008615ec3d7818f071e0d541b08167032a2e740b185e900eb01d429b80af02c22c1a0cfc38b067d06663498728830b11640704175830a008474880a100f6003c001819f032a068409d815702ea06645c2803d1819067e0078e910142198477a8e970322063c0df878f0a360d54171831d077106660df8ee6830b01ec0078003004206cc0c2807b1d22003c050855f0c92186c3308ef5032a06640d0819f0276) (ReplayFast.packedGroup 6 0x2a42aa80530e851ece3df87b3008e27623dfc00105c91ece15c82b107d625c236cc6d913951ebe4ee82bf02420ac409287451046032a16ec2dd07e11b663b889dc8b5710242ef44eb86c206842754053824e048c3e380530f7d15ce2ce85728727071436c41ab8aaa039202fc821072628fa00ac7af035625ac0ea851b0f66017c00a89b112e629a44bb8a550fce299202fc96b0356146c3d989a712d228d44bb898c802b0ae41618555002a049409080cd083225ac0d581d50a3600043d9850909f614343f383b7066e275c02f85ab082d017e28487b30a1a146c3f38337024a04840668419082e000402f82e4882f14242868337104202144e289bd1356167c3bc405f8a12140c20b805f0385263651587e71461063e2aa818e92ef142427d850d05d20c241db8337010925ae3d782bf02420ae416182b1024a032c066822f086e005600a81ae8f1b179c3c648218726292c184896a8eab1d54404ce850ef9017e15c82c300be06ba3d7c2c303560ae40d7800b00051dc6090812305720ac43b887ae802b13ec281803f002906ae15c82c30355190e2a78642891b06f42ca4015891a00523e7c3eb109d0cbe0198179065d1f06116843a810b049c0908084872720844bb830714b1021640483930f9e02143e04393824e04841c941d189f6049c090850d013a027c0e883b4802b142427d812105721434158884f002a09624c5c1bf0716053a4b8c259109d05ee25784128077003c0bd8971007526261828f7a930f0d7476048ab8b1e1e5c455481b8a0e206c203850a9303116422f83ee83e707cc06042f787b204dc17b832f066e002479e497f88a612c4130497d807e0104248429f853e033a4bdc2e308210cf619e84970c3219c423743778ade079c1bb811e92f30f8c1c0497589fe040a0dcc1ed037125c60f7813a92df10dc11b47ad84f6040a203c40707e115760ae80670aba1eb24b6c549032515962b2818e92cf056c78f4965801e04f24b1c4a90921182634f8608915b22b41a8495d894e114c26782608fa30b9417387d107e1256626882608c970b9417184530c95255e1b782e292ab06f40e28de092a706fc787837092a301040238b5a929f0ea4475494d8a4636a2147c04719fd08ce147823292730cec49c45858b2e16122d3c0090b4d242e023890a91d7011c475494b800a02bc01b4949808e34324a3c1ed050206ba4a2c0070279250e113877c8c9f3cec32782f090eb153c43a466b8cd219ac311494198b61534623493f8bea16e2312c5450c4924f649e8e3d0aaa380a49ec5530aa237ea49cc9390aa23562294c4d90a5115ce326857285470a8c2d2493b84ca2f8a49cc54d0a963512499c1c5032524c61ae819b1049238610588e10b7d24be2cf8de491a7234c096492d8a86397a3b4c2271cd11c9e107889e8acf082c2b345638ed2158a2f2c5e50e4d24ae2fa85be80e703f4039441b837e106a494c5a11c29249e2cf85a11cf1249614d85a4924712d41c045c18b8216e4125879692430c0417f491f8b3e168467d491b8b3e32ca298c365034614c2416c2710435159641685649233150c79d4917833a063a444c54311110bee17d8798922b153429f483b90761f623bdc5470ef50fb613082ed080e0fb239ac69d0e69244e47e813092230ec41d18260921f15341c88eb2921b1534289490b89120d42363c6c705a9241e2a3854919510c5e1c88316920b152447fc543195d209e0ae81bf104d1dee2a488fe872f1dec1cb40e5871a039408c48898b1a2222481c419023124061c180a491ff150c70347298e52067a47ec6910d9d23ee0d0819091f306844794827904e175a477c8ef04b90d1e1a3862491ef150c70b48e78602239a47ac20f196123ce2a4819091df3af435248ed8b36168473748eb89120d4a118c3070461159e31b856691d3151469548e7814e00da472c40307d9238e34c808a91c3179429d48df8a8632fa118c2310c6923762cf85a11b6516a60b285a88cc30c1c17845318a263a4412e870d0cc23b7c29882d091a7234c2b248db89e613fc1da46c78d8e1c2a444c57b1112175a46cc5430a923802298c5310ac9235e26881f486d701041b58261073a0d3a46ac54d0ca5230e18288c28c4b18e431245678262159c469c6610d950dc62a7853e86d70dac1b848d1919a00523b5c547060e1daa45fc8bd117e310245ec54d11791f8e2a1835b0fc5233e01f80f0919b13fc2828416918f0fbc46383f29197150c28948c9841e2f62463c4a7082d2316255850091870c1c55848c1837e175a45fc54f183122f62aa8c1c9177316c2a98c1c917306fc60d48b78aaa0d0a1abc3570a6522d65e88555179522ce21383ee91630c1c7bd48af89061e84456c7a906a522ae22e83ee8b5304bc2d4853a915310643bc43278a8e0c9a453c5470ead22962a3835b0be5228e18283be914315142a38c4686f30de4385489f84a61b1244ec25303211b160ce8eef0d890dc61b882609137155412a47a5823a1e92119c11d04651b9e08e86e68d2f153434b41758a8605d220ac45f082915ce2a985728043155401040718a8e01c203ac54700e91db62a3876c802b00fc00a42a9823a0aa2206c3c5081916be2cb85ae8b63165c2d840a18a8e028203dc54700f5026e336809a8f33151c3cc4631878618c243ec45110f918ee252863a9067)) (q (ReplayFast.packedGroup 6 0x12d431f84b1095603dc35986b510621aa43418031078e1fbc42f885b0fc200bc06080bf007a01e400680f118d20cc41ad8c6d07520d32017c013005e036c40940318fde216c431885f023601dc3e1804f079e00c43f08b4116b22614225861908d62d3c32e8b4c806303840098031015a079440943c7805a038219cc107050209f414187ef04c62112083c28104fa093c1e3885d04ee215c14482830fde0adc24984e9093e128c24d885f10b6218c268826108be116c3f088590482041c35f86a9004e004c00b87c30182018c19c424f850209dc13e885705120a0c3f782ab09ee141412784a30936216c431821107c60f841eb88590f86219442e852d0102042436088f107aa15a42b7886b0c521502127c3c1050209dc13e82830fde19b408d83c910ee288c305844d10b20f7c127885a879319b408d885f089222ba1e3c28104ee09f442b828905061fbc336811b04c60adc1e3886108420f2435788310f62288c332810900fa02043e180bf002611bc42f8449052618643f083c5005a2162237c28104ee09f442b82890a12176c43184d910d6047e30e811f072211ba210c27d05020f1c43082830fde127c34d845310bd0f2613e828105061fbc13180f6878f0a0413b827d10ae0a2414187ef0cda046c13182b70886041c35e8a230d0e20c421080fb081a182c025885907920f1c1e187c310ca216c0608879096a1ac2210c27d05020a0c3f7827710ae0a2408386bf0cee110c155849f0936217c431869b09ea116c42c82eb0842170c2e3886b0c5214ba34dc28104fa0a0c3f7849b10c6124c130828104ee09f442b8289099e134c430886b0b8e22b432c869b0f7522b6140827d056e22b2457c60b144621da456c5690ade164c43248878b6a15aa127c28104ee09f442b8289020e1af44188687144614141e084ff05061fbc08d8263094603ec02787c307d20f9c1ee886510b22174337840d0c162184226844f10ce1f842da824f110310dc209411789aa045a43cc4b50b220cb41c0487790ae213e1448106909b0f2c30c883101f6012c02780bd0f850cf6146833d16b5212e030884b01c213f42828103056e0302425c2bd056a25d4060483b907213723cbc4af07be0982127c465049e15aa08ec11d08a21d322eec5dd09b21e5a411c823033a068c5c9482396ea06846ba480d87ae20323cbc83f0f2d208621783f2902b10b474784d50199202660689551b75201e2008260900b059441d871a90030e2c0df8f168fcf052c742818e83e70f740f947d187b209823e7cde702ca35b23e5cc7b02c2321a3e4c15d156d1f1e09782010abd0a7e14f81168f8b094c64747bf83422d0a398c73101ed1a861078cf8867b068467f42a78ad2047a075c10b01d50a360d1819d16bd08e625e83c30679025605f8239012602544004239900a0244426401b887a141411c80130036221c3df866f017e030402586a3098e130c40380931101006e009843d0a0a047425d801b0d4213c4025869d018204cc42587c48037004c282866f10f2006c00b88150f96273446781f2847310f408e87c7097608e427882a7051908e634e8f670266009c11c88568f8f10f4431823905191efe43b80170f910b2626886fa84d3134425384010a060984164826885870334068845f05851ece08580cc8f5f066c09847a987ea10644c4465f8a96197a3b8c32505c51d161f788d707e51b6620480148d73114c21d464f8a8a151c7054015802a0fba325cf0b028d005600a87d08c4b005432545db802a25fa17bc01505ed143600a88ac8a1300544ae43ed802a0fb2281c015122113ee00a88ae86d700541b5440b802a102a0d2c0150349105e00a87a885db00541764211802a084209bc015026d0b2600a82c88533005414c4261802a098212fc01504bd0df61b4837d076f00041a7437d863205a61b482e2821f010c0878168865f042c06982f9819a0b0e12280e081470a7405142b1802a002418f843505fe0ac41728e8f0a1e0f5c2008958857f10c423e83f2857323f439642b185f20b8a12cc433046d0756004891c83a3166431241ab9d9a067a0c0c007030105462aa85da824f0d742fe41258a86193a091c5470d7104861aa81c2810b056c097405f8aaa3a5202dc19b0cf1014e4048f22802b00544ee87e713ad00564ee87e7002a016c3d78745083206ac00081d108d2014a02dc01508d2277427d81210572140c158812500b6033420c800312fa096c02f81ab00a5017e27d82b90a0612b448e849080b7277402d8015939600544ee87e709f60afc093812102461434158812501da011c0218001076e03340658419086e08bc0a880350a360754290805f082e021445f41518a12049c2868125065e0cc200ac9dd057e049c09082b1024a005406580090066033421b8151045d06ae24289ca80a7267415f82b905860ac44e981ab13b100564ee8121024a0df400a83eb0199005600a850913ba1f9c2868337057e048415c82b1024a213c12c825b00a608da1bec9dd0a1a140c4e58771007e011c000837d05cd016e24389ca80a7032c21b851b045d00564ee8121024a1b640668015133a000415c850d0a060ac4021803d123a09643e7805a802b272c03e89dd0fce13ec28686d9024a048406682bf056210dc3d9833b076e0e3420c8001024e00d415c82c3007e00544af898313a6) (ReplayFast.packedGroup 6 0xa0413e87ef023609dc42b828b0b8e131406d8f450a5a15bc42c83d910b9009e15a801b0a0a00aa00dc27d05020a0c3f782b50036127c42f802710ce1174015c5b5110e145c2de4027850209dc13e802710d60a0c3f7801b0936218c24f885f0a12128c42d84ed09c6124c13182b70556041c40184d504c2116c22f87e1005e00ac432402f8482216443085c710ae0a2c29688850dce1e440f481e10f621f0c424890901223da2015c5910a2a164a013c01b05560a0413e82830fde126c43184d30c52214a00dc283050209f43f7827710ae0ad4155802f10b202040f2802b10ca07dc013886b0036098431f84b10c8212ac2a085bd10c6219c29680bf0126217200dc28104fa009c435802f10b200ac43283d101020a0c3f7827704c60adc15584fd00f2115c23288610fc2006c314852f0bee140203cc28104fa10f4013886b005e2164015886507a202040f282830fde046c15588670a5a01e43a6860b0f361e0433280950a8214bc2b485c303ce0a942f84095850209f4301862908da218a03cc28104fa009c4358081055601e42b485410b4a18a408f4079850209f4017885900562194433852d00f2009c435808103ca0a0c3f7827704c60adc15580bd10c211643f080d50c52218c25e809481ab14bc2e18132817b0a0413e885910ce14b414187ef0236098c15584190976130c263846710c6217440186290a82161c42481e11e92030c42a4079850209f4013886b005e2164015886507a2020415585db08ba02f422f886110ce18a43f0852d0a8214bc2b485c30ebe0aa40f084c31092161c42e4027810201e4130828104fa00bc42c802b10ca0f440f282830fde098c15b80d510ce14b401340d5887a046c22b846510c21f8426286270d461aa402580d50026005c06087c283ef1454140827d005e2164015886507a202040f282830fde046c13181f710ce08fc435807904c210f422b8861098a0a4e42384f080f30794140827d005e216414187ef04ee215c13182b7096a12c4255885b10be218c2238078847f0aac2a085a50c7e17e413041f78a2a14ac140827d01020aac013886b0a2e169208fc8630976047a013c28104fa00bc42c844d0102079414187ef04ee215c13182b7004e098425a84ab10b601e44314027850209f413b8857051600bc42c844d005621941e881e505061fbc08d8263056e13f406d886108b21f8401384cd1006032442a85c9026721f4084c6fd0f25009e120811b0c4e1e9435186a903d2012c01387c30026030206dc4c50b8e1d343dd879b0caa17bc30185a30a0102fe2b4828104fa00bc42c802b10ca0f4404081e505061fbc13b885704c60adc13084b50962216c42f844700f221ac2c3884911061e0435b8132812b217c21e88570fde218c42c886507a2046c3f0801b0266218435a883108ae23c430c886707aa220c26082930f86004c04a40bd850209f40178859005621941e8808105061fbc13b8263056e176c430845f00361f82049c85f088e0f4408d84bd09e21a74099402b850209f4015886b0afe0a62015c28104fa036c433808104ee215c15b828b054e098479f85930a5615a401585db08be21843f084c50b8e24243bf887c80570adc140827d0126216c2c985691e7e14ac04082a704c209dc42b828b005e216406d8867089a079414187ef023602f44308467098a171c7a28909078a0f4c3db885d0f863cc42f8823f102600ac0f980bf007a018c00140bd850209f442f827710ae0a2c14187ef04c611643f080bd0b9221540648803099a0ce414981090026005c03e81f70f8502f6145887d0f221e4c3d888310cb204cc07d885d10c6012c4064093810202f4140827d01b6219c017885906aa024c26684c5100621842ed885f059a032442a85c905be330a049c28104fa00bc42c83cb010209dc42b828b01b6219c22681e505061fbc08d860b0f620a642b489090b8e172443088550bb60f24064880280f30f2c08d861d047212fc426885d09e201f434e868700f203ec401804f01261f0a153c28104ee09f442b828b005e216406d8867089a079414187ef02360adc25a84ab10b6164c43183cb0ad2187425f86f2817b145c05e4299856e164a08fc42b10c1035e7b380d681b714f405ec2b71e7d020613e828104ee215c14187ef09ea12e4279802f10b2046c13182b701021f0c06d8803051202f43de811f03ca13c41e283d110ba219414c84d110d6218c2c9861d054d079613e8281056e19bc336886510ce14f479f411f89ea12e4140827704fa215c15a8447089a110442f886710c2221c26784d90b86218c435861d0ca902f613182b70d3a1a1c07d8079009601f405e40db8236138426f84db10d621744308669108e1032040c27d050209dc14187ef005e216413180f707a6215c3f784f5097213cc08d86af0d3a036c3d88665023e200c040885d0532135c43588610cd2110427840b58026005c07087e0805f0a0c140827d0fde09dc131802f016a03dc42b826109721abc3d88a230cca036c08f884f1005047e25c84d509c2137c431886b10ba0a2c08f40db8d5e19945118857097201e440184d509c2218c435861d08d902d613e828108c61f8423088670482115443082830fde098c07b86b30d5202d2018c031066101e6144810880630ec437d402f85060a0413e87ef04ee0ad413182b709fa))))) (q (q (q (ReplayFast.packedGroup 6 0x13ea189c40b05ae11fc1a842eb871a0bc2170c5450b320d1a166c48506de0da41b680470802098407984db005103ce07980ed04ea1fca155c643072a1b7a154c3650c690a9e1ee8260854b066c0c742a1837e15e214cc3910a9a0d7419f4293840a080408f428582ba07de2af825d1d063b7c0fb814885070d743804281804a022204dc3050db61b4c38b868b0e1a191417882f3003a1a9429d83c309860d8c04d42778d921f1a127c5a10e9108fe2cf8239844e254a11ac4370fa908662cf859b1ab507ce04e81f30149084e10983050aed084e3a38d3a83ef07e409741e986ca17ca0f3c30f0265041e083851283cb066c44e4189871a06220f0c0431169075e2d0859b1cf504ce113878c823b10dc08e85de823f3db4097411d86b604261fa83f308d23b02083c7170e1a0bcc20c821305a502c62a480b081ff066c7b840fb856e0af410c40db8a8e0d6c47740d586b6191a064c38b0aea2432062c59b19c9030e38b870d05e21dd416840bf9b16083c72140bd838a3a6205ac549195502b62918ce6812b167c2cd8bc0812716842cf8e36812310dc21a8cd081030d8476c40798a260c243ed404f8a923812017c2ad0556040c07f813501c100ae63a8c6d168231e42758c66804f1154130401b8a221d0a00bc28104fa006c00b87c3004e217c1f488650cde0aac13182b504ee215c14187ef0056127c1e0811b05260a0413e801b002e1f0c1ee885d07ce21641f4886505061fbc013885f093e13dc15a82630556132426184bd10d6218443186290bba0a84297886710aa170c11a81091109005e013801b04fa0a0414187ef04ee215c15a82630556005c273802f10b20f7c1ec83e510b62174432804f0992130c25e81e910d6218443186290bba0a844338855046a0a1407a402f8556098c15a828304fa0a0413b88570036009c00b87ef0056217c24f80f70d663cc433a802f10ca01e442e83d710b60b341fd4079803613dc13e8281056a0aac26484c3097a132c435886110c6200c31485dd019214bc43388550b8608d4442402f84c60a0c140827d0fde009c42f849f04ee006c155885701ee1acc33a82b5002e00ac1ed83e110ba216c26484bd059a21ac43183ff0c52168c46240178fde00ac42f849f0a0a00bc07087e100f219bc4b08865002e0f9442c40798782046c149402f8fde217c24f83c1023600bc432866f052500be053885f0fde0f941f0885905c2216c03b82cd009e2d22015c85f093e14142728447089210fc42c886710c20f641f383e50bba21743e1886510d60a2c2b780f70d5e1ad43d888f112120f542e1852b0b1d009e00d8505050209f415a802710ca0f941f088590056113422788670fc216d444384150f0900ae141828104fa1fbc00d802710ca0f8442d84a307d21f0c02783db10ba01dc1f288590a0a0f0427f811b056a098c05a802b0e5600bc38f82cb062618c41b382eb10c60e2443084f107d6256c004897a805f098c13e828105061fbc00d83c1004e21941f487c307c2216c02784a30a0a0f9442c802b07b6217427f811b119a10442da88670cda13c420684bd10c20fac431402b8d3a03ea013c01b0a0a0f04141828104fa1fbc08d82b50cde009c431849b00560f8c1ef83d70f86216442e84bd005e218422082eb0c4e19cc05a8313062a0b2c29688cd0b6a219a017c28104fa009c431801b00560f5c42e84bd07be21641f187c305061fbc24d866f09ee0f0408d82ab005e219c226852d0e9a182c3c0866507aa15a42b7886b0a82180c236402f8036141427f82b50b6a2204443402b850209f414187ef004e218c24d801b0782098c42d802b097612f4260886110ba200c1ee83d90f86216402781e901f61ad434180c5015a005c3f0402b850209f442d82830fde009c431849b0cde006c1e0811b04c600bc433824f100600ac3e1804f00f203ec79a886080570aac13e828105061fbc00d84f70cde009c431802b10d6046c1f383dd10b2217422682390c06214a03cc66f0236013c07d88310c32031422887e0805f0a0413e802b10d6009c00d82b5055616d42ee850509fe0fcc209402b850209dc13e885705061fbc01388630936006c28282b50516187425f802b10ce221c2e186550f6a19c4236402b897e0a0413b827d10ae187414582830fde126c337801b0782046c127880300561eec3a6811d08861f840628860805719542e385c901022182013c01b0a0a13fc141828104fa1fbc13b8857004e219c01786030c7a18a4435828b00f2216c251802b10c20fac20940818192215203cc3c107c60f7c1eb87c310b221740f4852d09920dda017c28104fa009c433801b00f20f7c42c852d07c61f0c0f483d710ba13dc1e082830fde046c13b885704c60aac429886b051613242b7824f0dfe200c11a8241005e215203cc28104fa009c433801b09ee13fc14187ef0556216c251807907d6122c247804710a621ac04084e508a2093c3f080c51005020619d83eb05060a0413e87ef10b6128c337801b0a0a13dc1e0811b010210ec174839d10ba13242b7839681030a0413e851d04ee215c145802710ce006c28283c105061fbc08d8263056e0aac28b8525069e178417b81d710aa216442482350a5a15c40f086fe80f30a0413e8867003613dc15588610056214c435402f81861f82015c4430cde006c1e084ff0506) (q (ReplayFast.packedGroup 6 0x9b445b41db871606fc2a88801032618540ed461d837e154474c8eb30c3a0b6231ecacf17c218ee755860b16b918c61ad85d8875f0ebc56b462d86ba17ca314c20f18e9189e2e6860f0c1b06fc30646218e0a1c5c2ce839307162f84378866116ba3aac56746198aa21554695460f95b22da47558bec825704ac104460d82960e2c19ac3350dad182e1ae86e08b9b2f9c56a8eab16c501a60a5860d0dae173403444298b3e10a2304c19d131517962cf87e288bf01ec693442980f6347a195c15b044e01fa066c15b00fd026629f825d077e1b4432283f511c204ba01dc009063e1e9c3f8817b08520cac22f82ff00ba00ec0668099111d058e09786c90d9a3b7c74e86490f16198c0b144f18cfe118a276c00f0db10aee27685e509e1021639282bb0109181e18783d88bf31e741c586208bef071c09245f187e61ea41f845ef88e6101a06ac30501a9179e0e3882886f3106440742cf86f20b3a2f0c351107a248a01ac45f08b600d22eec5a10bb7094c7b845c990fe172472a838d1c8d17261ca83911c7511962678464804f133c01345c78a8a380a2dfc38b0de11356138825a80df094c2d0806e89533c2c0a4439f93020982095c12b00fd0e5e21a82ff1d1e0c6426a839707dd0d2e1a5839f095112d61d084b48b7b16f40e381c51b7116f660581bf183116d62b48809038e22e22d8c43102260b0a2d7c4f309ea104a2d4c4710ff9166616184d51d1d0be617c80d08b1f1354410424b8a16163c15a824b0ffd142e2df850b0b71164e00484dc87b316341ec45918c9a163473344938b1a06fc24945878b1a3122285c27d0a1509e627c8279035d16163618247105915fe2298396876315fc211839d0762127c1f8457f885a108c1b6837d093e0d2a2bcc1a10ae22dda0f6c1ed0de904de09b841a8aef002c49b45398b8212ac437444384c210ce202873287b31d3c2c4853887a70a1c227880a876f39a42c68e6485c70db420284430fa20b8a173c51f05cd0c4e006831286db0db41e942e78866113a0f5c2df05ce0f641db402389ba010c1a4809f03d6008a084c5df086e04221f2c3e5033d0a2646583950ae901362aa81bd0efa014c02686db05123b3445b8893092e03622a0c047089b1214286440d889a10342a081651b8d15661b285588ae3068c0ce8b968adf385431c8e108adb15142a48e148acf183c3ee449f88f2127a2b2cd3704a6347a2accf19112d15060ad840c8a73058429c444188822cbc0d18bf48a7b06f43a7416f82de05c412f45339256159c49f417b85ca05ec17142d98a9a0b62297c5470a5b1514496452b89ae027a284c6451dbe0c3c0b285a90ec9141e23c8471100e0fba280c15d037a3b9a278c49b05761d4a276c16506121eac3a9408d82960e0c04644e98b32154c12e41e39302231a046c1b5069100e61fa8f7a8067000401c8033011a07ac0f144e78aa615445ca44e58a8e3a9c1ad86f889c715242af44e1872a1bac23f406f8aa601ba26dc553044e094c02944d3808e13ea072c80f10de106423480e4899b167c12e42b3833a152415944cb890621c2264c5510a9a39d2263c005126d131602180a4898316741b844bf9dd21df225dc391038a3c5a249c1a1092507762f3859703b912d61d68260802f005c28344a987560982252c7d30111128e2cd859f1c9905de1288176893f11c413043d1841e126a18bc1c7062d0b5e59b819b17f9046e08d849f0c1500c61e882d70061127611680d089370594097403189ee00c2249c5490ac90c4e020831288b3153476443fb82520fea127c553049d043e27b810e84df09bc22c448f8a92245a195c0090655078602381e088ff153c49941d78b3e075a20dc00d12ad0cc6254833087a3116c3cb42a389c20a8a148c54f0835058e2cb85330b62179c0b185af0b0a14ec1e8849d0522111c17a825d0ada132430386f288df17d42dc827d125508862918517044111ae1b8867d0c85051e0de838d028e3c944494467833a1b3c3b0446588ae0982231c1a30e390d1e2a383468883067422044618b3e01ea0b4c46102d21422207c45507ce09821f5ccbf037e32921d2c09f07660e920b4c45307d61d9c0b4840e88c30fac7a1444b88be033a096c2bb02590906120844a88bb06743df44598c76129439842ed85da0fca1d2c3a504c1114677483ae889f13644924411990a33840b28ac087ff0ffc20887ca889b1034584815d15d5112e43e84510d090e4e1ca839288930f0423e826086570cac2ff845f0069110e241834a88830684595443f8a9624cc0e286090dc905d61b0817482430c04090443d8c3a15f2215c0010db110860e286430ab2246220ac1a30e5d063e0ce818e8823056c0b28c9a881b2b846c081611ac50ffe56187c915690a7e14f80cc87f70fec3e78af487f7056c0ae8b1e87d332141078ce487cb1c8c74e879c87b70e8c18c82fe87ab0984176879e87a70da413043138ca2255c77883d90625047e0ae811e86fb0e741be43cf89063a3a1e5c36503461be416a43c9808a13ea1e3c43507870b0c1f743c187e60fc41d8c42d072f101413043898b2e18b42d84377868a0b34485436791960e5408042dd88120b7c16e82e4820720ec032827502050d8e267849081ab151c06a4125872a04921a3c3610e850cfe2a687b8867301143b9433189a20f5c13043158082) (ReplayFast.packedGroup 6 0x14242ee443d8d3a10f4690442998ee31b40a9861900b6054c631864107ef167c2d08d5e85bb109416e43198a4e319216cc52118c908e6639854d050905de02d8c7082a7016c6368c6302a631c40bb831904721494632423982a631c463383190472086416c859f1a6a109456d423998ce155418c823907ee117c2048429002a14840048ace88bf15542898ecd0e2e08e422f819b0c521a02214c40910de005423480091d660e2c56c43f7885234d218ccc6706321474260859b07ee16ac63a43f787ee34ca260c55502ba08e42808ee7063a06fc30743198632167c63b43198aaa057403f822718ed05de636805b18c6054c6388c6702ee0c6423fc5250a46344218ccc6b18da318c02d815318e2319c0bb85cd0a4e01ec68d417782ee148c63541778b9e31ac2aa8e8f086a11a423983ef1d660e0c17f845b07aa0c64634415382a605dc1828c670aaa11fc26085250a3a174468b44c18aaa0c140ed86af0a4213042e8c38b012d11fe633815308cf119c08fc201040a047a233c555050905de0bb85250a4614742338d1082ef054c633847f07a205dc2e6c6af0a4e17421e8c5210a3e34420bbc5551d22186c74b860b0ba6149c69e83d102ee17321e8c25d1dbe0f4418781650bbb026469f45d38aaa3a4430d8e971a2e174c567863b17c205de1c881c502ee243a2e9c25d1dbe0f4418781650132346223fc47f0b9f173c28f85d18b3e35022e7c3f70983167c6ab447f8aaa1d5a1d7ce8f086a11a41f78eb307ea0cae1c18921077d054e6928555065634ec1d78d510a4a147468a8d4f071610dc1f98153040e11a440043af9a7615542cf85130e2e182c5b383af1a2a14846a7838b0cc23acc56b84691d560fcc4818bea875f167c2af8e83044e250c0668669075d0cae69285230a4e147c6a88d151a9e167c113832b070a12fc56b819b0ce1117e55980090d762f147558b4085b30b64204880f08320aea16cc3091a1e14844028d328473155412e8edf0e35076e18285130c16228c38b83f505d60fbc20c87530f2a183c290863c82ef11fc2be846902ed063e20083d480d3153433a405b80b6146c689851700b6352c636851500b6191c0c78d231a9231b41c581bf00d208e20c7c5191a72016e02d85190a2a145c28d8c6d031e0b6468d8d291abe355c0ed8d4085b3146c632851518ce31cc2cf8c6d0a2a146463586470471063e28b8c770a36145c28a851918c6063c32382d91a2e19d42cb8d19065b102430e42d98a36145c28a851918c6063c3238c6718e606fc11c85cf033a1f9a11cc1bf0716254c28982d90e2e174c3ce418f9a223504690818f0d0e01ea0c7cd210812063c19686e3033a204456a405b98da145428c851b00b608e43288d128473146428a85170a361a6c11c8d0f1a6a34cc6968d1f1a6e089c30642398a2a191c28c85170a36117c68d8d170472344222fc5170bba145c28a851908be1a9400986470b3e089c30584c11a4e356425f862689831454323855f1d06089c30a89531275117e3238d411a42350c69e81bf098108e668686211a39016e28b805b1a9631b428d85151a26167c22f82391a4501a62e7806880b731b428a85190a2e146c02d86470d46180c2e88d171a4e355c5f6838d044e01322e8c6470cea1abc1c586030b3e34a45f782050099173e2e885cf0bf11a8e6888d411a422f9c11fc59f044e12fa02dc5150a2e146c02d8d0f1a6a34cc11f8d1e80b701f428a86470a2e146c34d86a30d4a3aac02d8d5716d2167c305405b80fa1a8c3528eab0a2e016c30a46af8b3e346a02dc59f040e0804694805b16d9185603e86a30d4a3aac28a86470a2e146c31d86150c1608e45af46a58a2a191c28b851b0d4a345c56c8d570d53167c19546a58a361454323851707161a145678ad1047e2b6a351c5150c8e146428b851b1a2235042cf832b0d3b182c2e6469b99fa33fc684823f1a0d1a2e0cd83848d0f35042cb8d3e8d0b0c1c04b4071871601c2336c66d1aa51a0e2d08d0a8cef0e2c3ce80f9116d10f62a8853f0cfa157c34f81c508fe243c1c8843c8cdb182c28987171a860c1445182eb07ea19b41f784190ea517762ee8d5e8983130433e85e8842f154410b88b68ceb0e2c2898eb30e2e1dba04bc2f1012e1c541fa8ef50f060fc2217c67f07a110962158ef885bb0b744378425101d0fde2a683f6884b10bc212833709fe1242339c67d11e5063e6908d3d037e063a336cbf10cda2b72338cbeb1d562d9a337c59b0b423572336ceab16dd07fe0ce86d10cfa04c40ff88f28cc7057433146699d562faa331c30507160bc42ae812c8cb316846ac46558b42350a328cd4d1a4635240ed8d388c9316846a646478a9a15546934609833a1392233c54706b6119c0ae8609033a3dac46983050b1a34f2304cd211a4e16561c5806688cf34946a786091a750fe61c581bf0aba16521fbc19d11823a1477543c586b6119c3868ecd1d4e0b443cc85fd07ee0fe41e284bd0eb116ee1c582308a67166c69f44e586b6151c29983f509ca3dbc31b820b0b7519062af8e83044e05240ae8c7085bb102416e880f05be133c4b1463f82c201fa1b1c409101e21bc29c83628c3f3bb4775461d87e20fbc234841908b1185e2d082848bbb177469446158c163aac5b645dd8aa209b60ce85dc83b715440df838b0c3a076c30b861f0afa))) (q (q (ReplayFast.packedGroup 6 0x2f6a096c067010a04640ed820d025a167c033807b17a104b660c88b5183604b411b85150b3610643298c1c825b306c0968c1e841b046403381db078a0ae45e7820d17a10ae61e9811985720462097c22706ae250a08cc3f900ce076c1fe8ca9083607e4656815d025e1b2474e84170231106e0338ca9071a32b40ae84a9082f106411b8caa87fb0fe403381db07fa32cc4b78caa87fb089c65582370a2a10644458cae87f30ae41e2c067082e076a096c4090689021603381db010a04b45e883fd078a30a411b841907f2167c21b8c3087f315541fc828518550fe62aa85130e2e14543ce8c2c878b0ff4096806703b602145e8841b078a167c22983f9046e0d1420c83f513122f521fccc49189e0fe428e8c4a88a7166c2cf8453046e0d1420c83f51ef60c1c09a8aa288a7313c3048c4c878b15541428bd50aaa144c38b806703b60f1411b851508321e745eb43c58c0626e44db807b189e06741e284e51899106e20d859f088e2cdc4b78b3e888f066c10382010cf1106e2aa8513050a016438b8b37167208dc28a84190f3a2cea1fec12d00ce076c0428bd107fa2f3c106c20d0aaa0a145ea43fd810a0f4e28c8bce80b3155429f85130d261b443868ecd00b108362cf8bd304b22f6a096cbcb010b0ae404240f7846e0d1420c83f51312335a042cca500ce076c042812d1951021607b806703b6021410642a58a323322042c33d071a0214100876c810b32ac11b81350832021455c420d80ce32a2093c59f1c2503de03381db01ee2d345a38555169e08dc21b823f16ad03de03381db07a606f423f819b08360a9437286e90dc63a0c348870d1d9a3b7c4a18059197625bc661405983360d74093813100b20b541688495041e083407b84470e6a0ff220dccd719aa08dc28a8519083233642e68cc687a7019c654806703b60f4c096c417194a04b46564417994e0f5e0f88caa87a7019c0ed833d194a32ac1ae82370a2a10641f28cae858b0e4416240978716153404b43a78a2a2f5a08bce8f086a11ec1f7829f0586210c156811687033bf433041938aaa064a1a5c515195d0cf628c8ca68653145466642eb88321c841f78ebd0bc504b60ae838d060a157409682ea8533071c2a68ee6851f151c31841fb8532153433d406783f60c540fd83c903f6120c03383f307e213ec20c8453008e0a3c5ef83291a060e04680840509820d2c683833d0b990e060fd84fb008e019c147895109060fc41fa83f3086e0f5c6844329879e07ea16bc329083509be0048f7e83f73214033c06703f6187c0fd84891216186403341fb80ce0f24637406780ce0c54033826f17d223ac485838306aa0dbc60d8c290a9206740fd8c35046204d455741fb8282147c62584c70b6a2abc0ad8967077207ec773426f80ce31bc485836f1976019c637826f057306741c0426f92160d54475838304de37f4118813515f509be0a0851f098e383c2da854311120e9c28b8e0c80cf019c13788eb12161224023841705720f4c6148ef90a922cdc16b8aaf02b613c410384a087a7019c13782b9091223ac4858417037a0f4c24786e51d06175c4a18b510a2e2ee21e9c06704de0ae40cd838085731224475890b082e0d540238c1b172e37cc14d8ef915f50a6e0d182b908c509be5e283d300ce09bc5a08483033611fc1f983f109f61064229800109b234c414d85150b9a34ca1e9c26f16ca2fa40cd847f1a8e145c6a582270a921d5214dc4831d1e0fcc1f884fb0a1234b2137c06718de063624183f307e213ec2848d1e80cf063413788eb121612241c18355082e019c670890b0912011c165829a84df319c19e83d309060fcc1f8843707ea15241378b2917de0f5e2cf848c87a72fa41c0c54904df1d54102875a831b0b2c301814107a623ac4858489008e0e0c1eb84170c4215e40d685e1070212dc07880ed04a204140c68c350a3e1b1462581d9041e16d4428826f0fd906360de86570319188624488eb1216105c65543d38c4231ac28f83cf16ca35240cd83d304020e12310cd23079e348230fc90b091201ae26e806b107518762a4853e8c3712244858619808a042c07942118646084230acbf90a3e3002307cd750a3e35e2306c94d1b19182e18380c28bbb15242e9c1a10eb517461c181b50c95173e241886e89830da425784c08b9b0e5437582a08aff13ec3ea87770a13100400084d988620b8a260c48310de1f54143857e8963068c5a3428789b20a1a216c365166d108e3ea877708320fd445843ed8a8614c21d3ce130d522bea17ec48308460d4c41e82fd074e0fb2211c42311c90a6e41e85170bc20e04319862b09e60a6c41f42e78eee1f542418871085a0b9a1e9c54f0336187c09842e787a612c431982e70c5512362a481e888ff066c246423d871608f222fc45f0a46147469e445f9aae147c6a0443d88fe35042938d1a8853340c2918d0887a334b428f8d3285bb352428f8d3884730f4468b85271a79076e02d8c6e82ef083c43a405b82a6076c292823900b6168468e405b82a608e433781db0a461954636851d0cb21a0c0bb805b0cc60b742d08d368473076c2928c6518da05dc0ed851d0472318a0edcc7718da016c0a9817718c610a40ed831907ee31a41b18c6b08be319a0edc319087a0fdc0ed443d8aa224e42908d1c83b709740ed866d07a234f421e830f02ca) (ReplayFast.packedGroup 6 0x71c01b83350b42152c32f8ee7044e05742464335806e337a002c30f000a149c19a8523000213ec2298117068715046864335800213ec2918541091d045e2a584a8800b00dc293800508be3772002c435061e08dc1a18005022d0c3e293830f066a0ba4250847f0c2a36bc6b685231b5a136c307447f88fe129c25b8f7f09811326113865e8983148c67f84db1a1112de2918d611ade05ae12981c502d615ca253cf7f1a151286293830f066a12842538c5b0b4224dc60e8b3b0aa603fa253c4a7096e3dfc2918d2709b6355a25bcf7f1a2d129e7bf8d588943149c18783350942129c2d08f7f17c207745f144a79efe2fc2250c527061e12847bf84a68967071412744a78a9616842918003094e12a612980bc894f152c2d0853f1e1a25241328d288943149c18783351efe148c247cd2b0a9e347411f8d5e88ff3dfc5ef43ed84a62f8a187c527066a00dc1878bfb1ace367c2918d9d09b635da187c30f0a4e0cd401b83ed1816311c6208b350b421a2c60c43ed806e0c3c293833507da11fc6ec85231cba136c703447f8a46152c2d080370a7e3c3423f81c704ca175c246c5191cb111fe01b845f8a960cfa1f6cddd1cbe2ec42918e610b3e1a2c705433f8b4237646dc85bd0e910cd61e78335067d0d0e2918519006e02146e18dd91706375c6ed859f07d90cfe21a82370092000a19ac315061f3d5402d4293981602145fd42698b3e12fa01bc523006d07761298e80806f147c01b81dd086a116c747823707de22f4234847b07ea0a7c4c082ed022e0c8417f838306861c847668ebd04d23a9c2cf8c3084d300dc28f88bd0a25077614981dd09da00dc14c8037179a00dc28f830f075d08ee743844883bb0a4c13481d7006e147c187823b075e30b46198c31185e193411381dd0a3230aa0f1c2270c7d02ee36d86e9052100de28f833b0ef608ec19a803705d210d4747823708d20cfc22f4037866a08ec14980bb086a3a3c11b83ef0bde11a423d811708060984003832105fe0e0c1ee8343006e1c8c0ab8e830f4502ee19a845b066a10d4747823708f6078c14f405d863e1fc42d3800307c6017405d43358a460cd4149851f04d208ec65f816b067f071c19f86970e4604147418eb51e090cd628f8e8f08d2247c4878335075d09a621a800f05620fcc1348014837304f40dc813e85270a4c223c33b088d0fee11b81528527148c149430f867611fa149c2930a3e14645e3829904762f540ae848d1e1a1e8c5ed42998b3e1684630429384760c3c28f829311ba0fea149c15d052605741428299066b154467a430f84760ba428f8519061e369c19a860c861f1324231830e87f73a3c234890f19110cd66d58391038e0cd4132430f8282144c0fb8ecd086a3a3c1f7846907ea0cfc18783fb056238d2246c9150a7e154462d447f8aa22502227c5a10b36317a195c43507de3a3c0fa82b1089d0c3e1958eb282cb2e342ce8b8e8133059418780988477149c11d44758aa232d207fc25301fd08ee291823b05d210d4747823708d22f8411c86af121d09a61348401072e0be211dc5231792114c28f8407193a3a3c1c8823a8713083c1c4408382460d8444b808300ad119e2cf859b18b9118e2cf85a11ced116e21a82b1046e045a22ac59f0b3637b2229c59f0b4237ba171c40105c5113e21a859886d3102429c41eb86d207aa018c45b006111262a985e8805f12cc01742c9899e0b2217bc45505ed105e00f884a819b04a40664169894e05a2203c5510a9a37aa1e0c44908ea0f021ffcd83087e36121fec253072210fa1ecc475080d023e0668c84806b00d404782fe87a706fc1ec43578a6e16243ec40cd80ce0ff40ed80cd010a05041e98487046e0d1420c827706ae04d41ff43d3819a0f4c67043fd87a6033403381db19c2121c7478cca87a70ff420b815d010a019c1e943fd87fa105c0338447198d105e0338cd507fb0574042806707fa0f4c1fe8067082e111e747841b890e076a20bc467194d0ff62338caa87f32e447558af687a7076c2438237068a10641ab43c5890e09dc1a2418f9d1e11cc21a83db031d0ee619082fe863b15542a68dff0a3e385a152cbad1d562c52096c59f1c89033608c812d068a121c04280cd04b33c6c13b40cd863a04640968345046e1064243808500ce033412c82a5078a0ee455d43c5846e10641a283f5116210dc564859f1149096618e8067010a046409680cd054a155428c820d1579033611b834507ea106415280cd197222c455f40cd998e0964066833d8b3e337218ec33d023204b411b83450832121c042831d15720ee60ad83578086042c26e883b04ee018404e85d1013d0c760428119025a0a9624383451d5609de41d84b3020508360ad81f7852607da096c0850232010c0968ef900ce32ac66a85551582056c78d8b4f03360c7410283b88047042c011412d841a32ec03382a5158233540ad8cab0aaa04b467182770a3a3a0c3d18ce6819b2afc66e82270a920332106c119041a0d5c1c0c135169d080e2af82031d310d5e65d8cab088e0162106c06719a9058e2d687170cc104b61c583810a6d047e315844f0c65046603381da810b019c0ed8085023208340968bcb02c615545ea811f0509058e4d789b3187a30fc243823702ba21bc20c88c91886058c21b8c44825b046403381db025a2f4c15cc237086e)) (q (ReplayFast.packedGroup 6 0x137400285271ad2303428f81dd1bc102ae0b2831880b3149c4974055800a149c6dd403582ba001408281e700b2001c28c8003043200d405580551a8e399c0218c4909b6148c7324055800a001c001855500aa168432480530086314202ac35d0aaa001417480551d1a0ef4129824f0a3e0e0c7918e81036a0b741a48c4a81572d945dd804300de2cda01ac005000e000c28c8555006a02ac6a380431892014c0de8555063502ae1ae8603000a001c001855500aa02ac02180530a3e124c6254053840e081402940ab800a147c2498d4880ab0d740038555002600141748e8d0a7e097476c83bd0d263c3475e84bd0a460b4416a889b06160c3424a846d0e821cfc33287e50d120e6c0df82a1032a065c78080ab02ae01540a28a7b023500d60028007000614642aa8b651766010c59b823f17720d6c01a851d17690866002813518dd01660ae8555000a04140f381fb043208ec12282db000a016414ec5230665091600282451b4a16841298e810b1509162aa80050336185c413851f1cd508ee0028b771776185c28c8bb28433001404741fb826a076a0aec005020a07d409a821902ba001c001804318362e5c49481fa82bb057400285191c190576002821903ce3214674815d0aa207da10cc3d703e907ee00281fb0a3e383a0fac00518dd079e2938005193107760cd846a8323066c0c84165800a0e02082c005197502961628ecd0175028e6068de1125e0e442a68ed681030d6c01ac58d062d00c63b48de0805b167c7194005886a001401680350752207417f803107dd00d6040803518d90206040802d8146001421a85230a4e084401640a3886a00141d48339020a2072040c165000900d619d80350596028c0f340358102050410c8035000a148c21a810b008613743d980d3048a08bc157829d052a029404e84990746030201ac219010200d429184350a3e31a4407851903ae151c0fa8d291aae07746af41f58abe3a0c55985cb18e1044e0df823a8147001421a852301020504108833b005b00d474783ef0e8a07d417f8113102a3c1406e802d014608ba10cc005086a148c040814104220ac463442118216010c26e87b301a6037400f822f053a02720b2c10b078d020604082cb0432001475580810a4e10d419d83ef07ea0fcc234851f0a4600d4108898702ca0eba040c33b006a10d404081e706d60caa10cc33b03cf00d421a80051d1e0fbc164818f83ea025608582c281030ac42938c92806b10d411b83cf18da0204002843507de063c29382370a32148c1b88267006a08640f385550129079e1678005086a147c2918519046e149c1f7818f01020dc4133803504320ba404a854d063a386c70c81e715f9025621a83ef07ea0fcc2348523075e261c04a42cf800a10d428f85230a3208dc29383ef031e02041b88035059e08666878d1f0aaa34d410c8ad303c634c2167c2cf0aaa15346df4035800a10d41f7818f000e000c463832300690b3e293852308aa0eba040c435046e0f3c6368435046e00141be826707e611cc1f7840307aa140c17f8321031e0f3c28f877b06020fd423485270a32148c17482cf1d8602041e88ad307a634c2040cdf71722167c04042cf872e0c0c16743979b92372c6da8dc716fe167c01b437d886a0fcc23983ef08060f54002850305fe0c84180818f0a4e0f3c28c851f088e0e5c0668d9b1aee36641be8ae3037e181a1cbcdd71b722bbc6ec88051acd0df62068d811b060d5c6b94371886a0f3c1fd436b800a0fbc1ed840107810cfe74c8eb3036a240219ac4e717310bf619d805a85cf159c36e4293801e000a108c4071bb2152c6ee41f183420e120e3c5471aed05ae2aa852c806f06840ba4005806e147c00284350b021f542918bef17e22fb4747846907da1842082c2ff08f20842002c5230a4e001401b858107ee00dc2c0851f020a05ac0e38d57022e357a0e3c94309b63c341b88d5882d734ac69484c91a4d041668d8d1d1a1a05ac68b408b84f6086a042c0071efd001601b84cb000a147c1734005806e120c18a851f000a0bf400087d50eee047c2db813d128e04fa01bc0850a46022c01b8cdc8117147c01b808b020a14b4113823f1c16381c2cf865e820b00dc0f88c6c8117149c01b8c96800b00141b585190a3e00dc04585270526311c0028523188a167461f8c0b1882152c29f8f0d0562172c556408b800a0dac045803706fa146419f808b000a00dc6cc83351b3e04142ce85e702c20ac457141058a3e366a045c00506d6147c19f80cd000a148c01b84350562203c0eb83ef08020b0c0828397070614bc28980250116071c0de8e0686fb148c6ce433f800a0dac19f80370a4e359a19fc00506d60cfc01b85230a4e376a19fc005067e0dae1d8837d0a0e3a3a19fc51f067e00dc2938dd8867f15a402d8005006e0cd41b5854b0a4e0cfa1b5ce0b0b3e11ac37b819b17610cd622d80058a3e0012187c0ff169900161878001000a0cd42a0850d08e211e421a829f1302127c1b58011073a0ee219ac03719b1001600280850a822f12042c03717a100161878005010a0cd4174845f0a8210a222fc00109f6167c113865f0a82342a19ac5270a8233f2042c523006e36742cf85271ace089c4a98d76800b148c0028085066a071c291845f0b42152c32f8ee7044e057428c85411aa1117e2a08c78866b) (ReplayFast.packedGroup 6 0x349a0d8c1451bf105ae1108dae828b0674339861c821f13fc04740638a4e3324087806303b5043e655852100c605ac021810b0a4a0ccc0878cd5028a11a419f825303610516085804300ca03b413a825b052a051400141b1847a39aa087c10b00c6088c08781031e360722031c06318dd03ce22e84b080c7148403140df8a92151470e406399c6149403140c188220acc65540638182146c78d80630706037c66440e7957a332c38d8ca681bf0ccc2a1822f197503060608cc8818f13fc28284128183011408580f30182149419981d508ee150c0638383096a157c06f8e9d09de1eca063c045083a25e41a740c1808a042c07984810ad2149419980c7045208ac07381b107060e8415b80c1013a06d428d85430abe1a7c2bd857d0b220eda073c525011e141407340f381e60d420d8c25b0361043e087848b09ea0cba117c3cd19c1088e27984fd08760be2110c569004632140028c80811f023c1a4421f8a96181210cc30706ba0e3a108c59b0b4236c204aceab086e02542ef41d986e61dc20bcc4570a15028e18380a282cf13d426b84df05f105960548280821f133c24584fd0875034e0de80d30bd5008e0118c8881fb0c1c083407d86ba23ba011c02318f9014648e805101f900de20188b2804700dc03e817907160cec6428023021e059c0b281d9086e0fea0b2c33b02ca016a0eccc0517e6034c11041678a4a008c642817900fa00dc0878167004632140bc803700fa043c6318165838a180c1c5854f046e1064270845907ca1e742fc828b06b205920b3c5e51809043e301838b0a9e2fdc0e2810f07e61064270845907ca1e742fc828b092e059638a80d911c5043e19d841a806f05e403e8c8500460e2c01b838b03b2043c2ef40379b0e2fdc12983ff006e12ea069c2c100b5025e183809680fb32140698eab00fa0f1463140e39d56087a03ecc8502f20cec02d8c8501a6059c0bc8219071601f46478253191a177c43983f508d2038c40085171ad501f6021810b1d5601f41c5833b05d2170c10884190a5208846b881650c9a04341ae8469020603cc46d8934844306fc2f54219990a034c75581790a4a01ac2348c8d0b3e08f2069c16702f2321401180d305fa0e2c1a2810f87ea0bea069c33b00b60e2c08781c908d222dc22c872308323a7474180d30cc2088c73f8ade839313740e48010821f323c1c58525043211a445b87231d3a198408742198432137210fc3c500b508660e4806a842f0b5417a835507060d320fcc3831d4105e66418179190a318c2428873008e13ec0ecc22f191d05e60bc84c7190a03f4631417982f2320a01cc41900710726085803d00ca20ec13a806104b60a5c04e417982ce3214011821702f207640e48315043207e410f825319fa2b345ef81bf09b60c1c44c82211a11086618a848510e608620e4c1c9047607e6685806719f907260bc8047090a13ec439854f0392168412981f9017a30120e4c54f1ae2301c02981c88477094c2d08e8119f9085e10b8525062a05e410cc219045f094c64681e7178d08665748c071b660c1c2cf8288842f318c0088f7e83f3079c0588b2a83cf0e5421f41c995d2301c0cbc307072a15820bcc91d02f2318c028c48500a220e20bcc0111239059e0118c7e81fb1214035c27707e1014603580fd0052014421384b482cb2fcc7558b7082bb05e44a541458216032c06880df003e14ac21d411b808e242c24480f2822f23ac48580dd87060d5411840c78216072406940ab830a034a031c4dd008e1074031834e809b1fec33040238046322201bc46910e5008e63e8c850156016c0558c85018e00dc174832d0046077c0ec821d07162f1c63d81c5111a07e4089804c804700dc1748f1b004631ec23484870f8a200201bc0dd00b6045c77c842b0a361bdc5a18c8b190e166c01b41178dee0e2c55a8bc71686071405480890d323c1c38a86e50f3a112420c8237191d037606e805a821f2b9c086c5a104a6193410b40dd82163c6c1c582e9004611a42438459191e10642d08253042e12743268c8c818f02ac6414071837e01c2011c2770216010c079810305be13fc46d8022815732240558c850186318a055cc85018e146c63e80dd00820dbc3d0810d021e166c271869f0156045c5e340ab9b56301c2c680aa821f36c42598c02821b003448e40dd98fa153c6438c8b08ba163406e8c6306ee323a073c10b01c20be407383ad0875039e085832f021e1f0406540dd89d218e42b140c798fa322463d8067191e06fc2d0825301cd030e242886e81570e5442040a788020bb2039c30500e61de2051c0c30a25023e0b3841c80e714d41df405d87ea1dda02ac00d007e0dd4039403b814e1072017c005005e335201ac5490a6100c60518264805f00d40028009005e1374637402f806a015404780590aaa147c18f81c306aa001429185ff0282002428c81f503b23be402e803b01be0374017840b06fe0f8417f80c70156312c01882691cd102ae0df80a5189e161c113889481473c94162408f80aa00d4002808f00b21554051851f000a00240ed84dd026a15e41c2875b189500be291802e8147001414e4059800a32aa017c439021a0bfc06884d1045e0a5401780ee80ab00d4004831f0632015429381c30a46147c26e800506aa028a02ac00500aa148c02c40558156015401a83190012)))) (q (q (ReplayFast.packedGroup 6 0x5d62928bb881bb0e541c68e5a802f05142a0801680ab1214023835301ba197200bcbd3002e00d402a88ed195632ec560819701f7148467140b9953a2c74031c55302e9015600b8145006a339410780550a4a15240ce806302610156485835511d60e0c6f9823115f5005e0a28055043a134c05c80170053083c2a4819d0e4e04c42928edf099a33ea00bc20f005206b426980f3196a005c31c8868817332c4269854904da33e202acbd300aa051456080b901f61c9c67440fb828a2b0402a80b91cde0fa444f40b992160d541b785790172083c09886cf1dbe1a44292872d1772152426640b9976e15240c185250d1e1334736405598360514560819919ca083c476856d0ade10bc7068055035a2e5c2b880a9002e1f3443480fb0171066660d890b06de0d545cb8e110ae21cb4107891283271554072417b871a0c1c3814019833a190c15581790dc600643094179872a0714252864280731ddc01c87d4828b05145e2417784a6154c134414583b600d46378c67028a14840bb817902f616842a98253017a03f456c417b95ba3564292854f07ee03f20bcc52105d2146c18a821318e603cc155417782ee31e41298c7309c210644078c6882ef15fc634414598ce31bc01a814518ea083c2cd81770a4231e42a98253017a31ca0bbc2e909061f543bb85210a4a106408f83f50a3618dc10985b305e61c5c3c4414598d231d42bf872718f1038e2a981e4817f167c6274035806a320405f80358a4e038c01a893d0a4a334c48f814482eb07940cd8eee828b099465341378246066420a40e38a4e038c0208cc9089a31aa014c48500521ff409b883480ab003416b817b1de20c9402a8f4281c7149c01a80e319a62d2c096c5530b4203fa071c527194d03060028ce8817f00146424099801a1b6201ac0350a4e331c2928244806b149c01a8c3509a62f9a01ac527006a148406040358a4e036c05f851b028a00d418a8e3f1c46131c58785250a4204b4720854f013100d60a2851b0282149429080e309a600d42cf843c828b0c4c29285210b9e038e5d1812d03ba390205fc52701b6146c07184c70282149429084a3044602fc269877707ea08e4251854f028a07741c48baa817f02fc5d188751c81038e0ba85210a36038c18a8b0f02ee38fa071c22301c605dc2698d3d03ba2d8a0bbce431c82153c21741758a4a128a01ac549033a14fc33e86431c8e389c01a8ba6828b07745d440e396222c4c0bb8a9a81b70164653409f8a4a0182049ccb901fa2afa032c3f300720fc2030c1b10126018401680050489018606d809303620cec01680e30b3e0cec016805b005a08dc243804309ba106414583c50216019441d886f00c2027c128809d070606d43758193160209d46fb40db8a4200b404981b10676016c19d802d046e121c26e84190ef60f1441d806103f2107204bc59f0b423882049c5210362151c06d851b08c606c401680050b3e168472789270716075c1968093060a025c1418bc31d562c92073c005194d036e0d8854704ee00b4002851b028a036c7008dff02ea3aac07340db8362151c28d81450a7e1b4413b817911ea04c40d18289195a036c24d83f885133c6c0794179828a146c0d88179194a036c656417982f200b20a2c1b10a8e09dc0a2853f0da209943508ea4828b09dc0a2802d0a3606c42a3825d1d223af477a8179064e33120a2c253028909de01680050a4208ea0d8c521005a06c4144800504ee166c14a877b0a7d0a56368820f1d4a32a2145c237068a121c08583c50862109c12c88d0851300b41e48521005a0014144852101be083c2d181d70a7e1b44098819d00a2319a144c0df0b46075c0118d8f1b2a364c6ba864d04a618e433380e90c4506c60d88cdb005a0f2429081d7000a0a24290802d0792037c01683c91962099467c42898046364213bc0231b1109d6183824b846e00e41a241b18362092c19e85210362092c3bd81b1049609dc0168005198e00b402d834507ea0efc28d827484ef32e40168409068a016a12dc5210045092e1e4802c843f20cc22141b18a4200b40d8824b0a5e146c12d83f50a36001410f83bf198e09d607e830503d20a9212dc3f107de09dc25585c08497146c01680df0a820114286847104ee0fd420184b5069e0d541fb85f281bf150c06f421f8b3e168473041b184b600b40d8852f0a3605e47168e2b0b3a09946f8417988120fbc204836902f2092a0d8c02d008a150428d82890aca06c46fc8df51bee0a2c30841b18a82159446f827501263a440d8882f043e0a2e234850c843f087c6994289881216a413bc50b049617ec45542758a9209b471b42698b421b52132c19d0bb5096e01680050477008c06042218e0e1f72016c527005905762a385431ca503061108d8e80eb146c70640639dbe1334673402d8a421494642823b00c600b46fe8e391c8a167c03a402d8ef603040168e0f1c0a384c6f9838b0b3e13341ad85bf1d7a036c11882d1172e383457d830102b900b666a825b0b3e00b40ff8e6906b61ca212dc06300ea39a43f18e328183076c11485930a360302122c245194d05d64118175172509162308cd08477321411d8063048a3aac30d8c6e848b247403180110c3e31ba11dc0451df2146c29280c10453167c6734223974a391c0bb8e4881cf19fc07341d58a862bf20e4c5430a92) (q (ReplayFast.packedGroup 6 0x54e05d87171d9a19da0a2c51f0179044608580ca813b074c088809c826f06d40e981cd1dce097c0ab83ba8267153c0df8202815302a40de80bb07220a02093c6a718dd04861c580bb0e2e3b341788121033d041e2d0859b1c3d04062b6825481ff04fc4b281b903da03c207dc25311f102c612980b081e71374636400d801a087a072c2cb0605038e27e832e81bb003c2c2409f80ce054a030c09f001100d60308008805b00b40044017978e3214002801719010066204886f03d616a42858465101d005e0118017006a006463140d3861204ca00bc0230012147463d8c83002e31f41c680d31919005e00b80dd18f900d663e80050476002428e8005006a35946c980e31b2a019c6c48555047d038e00284db1ac900d601a80e300ce152407285490a2a08fc6c280d51b51038e6b7846101c500d6079803501b903ce01a88dd1ae2358c1298e910a263a5c77a88fb051e2dc46b38041098e182c56f40e5847e3672071cd6709a633f206ec1bd047e093c6d940d98b2e062205fc555176102f62a185491c1d024e2a9855519bd01d62a481c6806b15242a28d7a801300d4004825a802f151c0e385531b3d00262928035002e002403a80d9012602f406e88a10532076c09a85210a3602fa06ec8a1186630542d081db026a038a05fc07301b902f62928521012601d406c80170a820a6405e853f0cfa131c05f40e381fe2cc2049c5210a4a00d403a80170012036404980e3068a0fd426988bf026a146c06e830511460b4c2cf870f03fe3082071c0e30a4a30c2071cc1509a6118461340938126076a06ecc53187e2ce462a859f0b7d024e01a8017001201d406c8be50126149428d84830eee1f5426383f5023e18dc06e859f07962cfa06ec8a317d5036603a8bd2817f2f8c59480e317e102f645d854f0a96308a043c39519b101d603a8201040e1b14292891a80eb00d4004801700ea148404382e903be076c09a837b035a1dec07980bd19b20e341ad887a810f148404340bd872a1f8c1e6851b19ad02e61c68122810f021c09a8c68810f32e446f8b49071a1cda03ac521002e00d40048075010e131c07980b908d6150463940b9920a32bc6338b4706ce12142c181e8810f131c29088df197e32945a4887503fa02f203ac0350012005c04380b90402081c05f86c51c0a035403a40bf8d8a37ca05cc201040e131c2b886791955021e2908009006a24146718cbb072a146c1174025880a120c3ea828705c5002600b8009004a021c05c86d901b102e600b8087004a02fc06e8135067622d405c40dd810e009400b80090db202fc09a8f7f1df22cd46218c19041e066c0f0868081b3149423340b9884a110412e8edf017102fe0438bc48173232409840938a92150c60e4087806a021c19d8025002e024c2cf859b03b6109403d8237086e33da049c54700120d7a043c521010d02262a488e8810f00d401280170a360024043859b011204d47bf8425175e382472b80dd1cb6068c2104089806a005c012808700121b642cd8c74810f00240448f7f010e03ec6544087846e10640438ca88113076c0e4800904ba3b7c2128937051a18a40984025804a2f4a014c525017d00962908035002e009419d82e903be31bc1c6833b0012057437b835f040a08041038571035a21b433c822d024d0096637801704de335200cc047090a0d4c1a883ab059a20ac1b64017811200640a28035002e2f4c012854700522a8c04980fd0b3e168405c409382ee30ca014cbd3004a2a9c5e683070a8e024c0834025954609d45e640178112006400b8145006a00944078409013210641a28bcb0aaa2a8c15d80d90b420a640148c5681b33a4474b8b2701c62f72049c5a1184502260128145003215045e8402597a6006600b8145006a00640128089032614842aa80d9046e10643f4859f040e1384049408981060224290808301b3149448f806919ea2b1465f855101f9022665282751571020e2a380e4804b005c00c8145006a0094044808301b203ee0bb8cde81b32afc13a8cb88107011c27d84850a420fcc20c81770105024e2928cf2810733d4292891f01050226061840901320d1466f85530b420c3a012c0170032051401a8089004a02242a08cdf0b42024c2908cd88127152c0494089818632a2014c5f50b7211bc40d402589a637c413a8af8803332ac01a8ac1003203ea00bc029004a005c01a8bd101122f6205cc52518c102262cd80690a422f5a014c0350052009404480b90aaa166c0c440b9811200d40a280250172036429281d681b300d40a280250052022405c80d90aaa2b1c0bd8cc081b315540a28cf90dee03fc5aa40b9846e106405c82070a42138467840b9846e1064041852119e1022601a8029071a05140128cb10b36022429280b908ea2ae46528163196502e601480351572051437b838d026e2d1a044c2370a42106446a8cae80f7168467c4029806a0514012801719b601ec014859b046e148420c808799b2020e1ca8101106d01ee00b8ca8804b2f4c01a802500f60e346728cab0aaa32ec56081630a4a339a03dc01719a9009601a8017028a32ac6728cd50dee15541c6820f00f602e401286cf0b5a04c40cd8174804b00947668893116e125c5a780a900c6020a03dc59b041e01ea041c089010e070406c407b833a01ec09886cf0d961a447668e970106) (ReplayFast.packedGroup 6 0x31b43008b408043009400380390062015c2c98255000e2f44090809100422f6a02bc00709ba09545e7403b800e0cec015842501e100e60128039005e001c7bf81f4807300c40468031004a001c02b806f00fa00e401d80930a9e155463984d319b1024e0498113014500e628e80b10aaa030c2698039060a31c2061c0f718d902c6089810f01622d040618b5082271f5426984190ef231c2087cc6d19ae030e454823681630d744778c7119da08dc1e28227083205745ea407d969e3384015855500f901be012803100ae06040ca851500de00ec48280070126028c48e87d509a62f1420c85cd18e5028e0f88cd881270d740a98c73046e137420c874317ad01be0998ce280af33245a58c6b09a60d1466383f50aaa18b201dc13316a500c60188025000e2d045ac84dd00de2c9a018c025000e02c40568c791efe024c2e9402b98de3dfc66a4025805600c401d859b0146009457b8afb09da2bfa012c59f0b362aec0078ac1000a1b640128b1716262c8c090851d164100ee0158ab900ae00ac018803b0186003c36c8025020b003c55f8ab311360a2c55140c3800a023205fcab309ba2a8a05ac0c301e1015e0158ab9006200ac55d800f00761b64559805709ba2afc44d8aa280772b04015c03b001e00ac2cd8511006202d402980bf196102d602286d901b62f62022c04518dd02b663c84dd17b902a636c8024807700c4082802b0b4200c40468cc4805700ac0028031015100ae015803b0062023400780ad021e009465580b504aa2f4a012c0250eed043e05680310056044c04640bb82ae34f2056c031007600ac04680ad017632ac6338bcb194e32c4243823710e61064659822701a6222c1a58cac8177003c084810f198e2f4466a8c6d017608dc28e8515083233740978cd6821f003c048810f0292226c05d80d30a2a2f520a4c89b179d043e007889b17b5024600785c30a3a043c6648091046e31aa080cc590a3a3172056c031007600ac046800f015a036c26e8c6f18da31ac0a98c730a3a145463b80d318e103fe66c851d19b902360468ca4805700ec02b802a81e316a400780f080af00c402b800f01fe32ac63385a901e3121402380f081ff00c402b800f0226052407f808904a903fe0188057022605240078047020216a424280f181fe09e43d680dd01e1052659380b117b9048e5e7806f19a5044e007891c80af31a46528cbb00ae3312015c0310056319c6528ca71952193c00784dd06be2f2a060c437078500ae01d80c1005613740848113024601bc5e841239136045e2758b2682272f7444d8cde8177043c66c8b4d17a206fc05d839502c9043e090889b17ad042666d80fb91362f6206dc4dd18e9030601d8031001e32e46608b4909d6331201dc03100760014054c51f195600145a78c6f1976338c0078f7f09ba33540548bd2807700ec00786d919562d3c63784dd0bba2f4a01dc0310076023405f40b9844a057c0a4403b806231a405f8cc5169232dc65d80fb0dd21a44766803b1972015e242805110e62f3426d8cc280770d8409180b900ae0e0c01d8bcc811b31a465b8cbb090e0f14269823710e62f3465c8419011a330a05fccab09da3292056c4dd18cd011626e8bd280630114018809b800a167c05640458062026c0228ca7017e14440298cc907922f3a05fcb4b0b3e14446648cc706ba0424668409b806201142d080c10b42334a027c10f020500c60228031157a00145604031809e026c01880bf0a46147c0028c6f19ce338c4a782270a9e12fc5e940bf800a2d3c0028cd50aaa0d74110851919c100c60228b4b013601140188cc909a631aa018ccc9198e31ac1e2855506ba08dc5e782210122332c01883288137011404d8b4b000a2d3a04dc04f008a026c0028ce90a3e338c08982270159026e0588cd2809f036c022c09b008a013c0518ab90a22014c55183c51565028e2d08aca81370114027809b014609d45a040a38b422d6204dc045009e026c13a84230a22167c63b818318d9026e022804f00aa026c28885a1123e060c66f409b8a2216840298bdd00a231e202ac5a11969011602a8a9300aa0114027809b01462afc559855506ba08dc1e284190e862a8a051c4d31565026e02a8ab8811b089c0ae4055808a013c02a80fd0a9e15542118cd918da14541e28cd7013622d202ac045009e0c1c1258c66808b01145498ab901622b2a022c045009e015404680fd0aa602fa046c055008a013c19a80fc80ab01542a480fd009d0156022864f035101160468045009e2acc2428acb00a221cc55184db15910116046804f008a154c02a8c78808b0234027804d04060e0c05181bd0b8a01145e2408d9572013c02a8c66809f013c08b8cab15822d3c183851119aa31bc02987f517a61c24102808c822f068c08b8ac0809f2b0465581a3035a15540278117822e31ba0d6c1a9169d068e0d581a283531c1c15441a39956068c2a98ce8834706a40d18c6e811f023c1f1841c811b3a74741808d0cc106ae2d08ce883532b043b58cd48347011c0518ac081f30d6c31a87090e163a7477a872501f20d020cec38d033901fe113807f0cb63dc20cec35d046106661c683911c4d065e55780a31869064e1ad81d1035217f20c1c35d021105ee10282e682eb02ec1c5857482c706ac05d409b82c2026c29e415d837a1ab20abc4dd1871))) (q (q (ReplayFast.packedGroup 6 0x34033856d08a101be28e8ce70a2a01ac67080cd044e167c66a8ce90aa21142035c00d190901662a9853f044e094c33e869502562272029c47b053d012e006816a807b0fcc1f8841907ea085a008c031002100ee755803d07b2042c1e18431084e098405983a48063010c1ec806b021611f401b8261016e0e92012c5df086e21cc2d8818e801b01bc0064021860a0f34064838d17ad0036012800d0042241c01d400d801a00942cf851719b9003601080310042241c012800d0077002c1338bd104aa32a2006c025001a32e466b8cc7060a00842cf80ff195217dc1ab8bd102c23aac55f400d8042009400680a119a90096010802500b2151c02580050075012e002800b19563aa40298bd2804b012c012802100f201c465b88a7199101c6010804b004a01f4655800b001a05fc0388cbb0ed6226c6718ac101362f4a03ec04b004a0084040807d1949020603888a70a2a32fa03cc59f00f2145c66840798b3e002c03c826701020d6c0498163074d020628b8cc280f3145c48d404b804200c401285470042002c006804b197633246708cab06b60c1406a8079014a0e1c5e98ce315820e0c0488ebb026e1474114404b804a0084040804b194a01f4653404b80420214755804a810b0094010800b1136151c2af8e831d223a5c05f8291010a147405180ba810b151c2af8e83010a02343b585cb1979012e005804a810302046528ca7195a246c1ad851d0b2a32ba040c59f0016023428e80a91d56027465b8ccb199a02045e7409d815e32f404e8bd4815f054c65f80d517ad02a62a380a9157a32dc665835b014902a60a980a38a8e028c65f408d8a8e330c6688ced06b603540528bdb1d562b22012c025004200c60028126804b0234010800b0062009465540318b3e33246558ce7024200c2046c08d004102960bd8220814703e456240a180161b6204ec35b012706f4049409b8302069401e80af0139024e1c68092811b002c0464093828e196c0a7409182fa0c42046c6d9001902166638abd199633442a381e280ff093409c400d801a01be2bb8020801b0034654800d195601bc0068021000a32946588ca70b3601f64838e9106b61dac77a8ab90bb23aac5e5406f801a32a4037800d00b101be010800b001a01bc4838cb1194e2f2c2cd835e801b241c006808500fa0214006807f004102160068021001603ca03fc00b04aa2f4203ec5110b36014c621406f9e360082006c021001a031401dc00b004b226c022400d801a008400580250076012e09a889b17890096010800d004a00142aa859b0096128c08e8e2880970084005803b02a6167c2cd855500a6040201dc0211d560032012c0250016226c78d81351789009601280050016166c037803b1c923aac61d8391009501be005806e80f30c140ba404b814a108405087630ea100762348064801b0014010800b001a0074667859b113600e200ec555003a226c05f80fd18d213745e6401d8aaa166c00e80f9198100ee002859b09461474725401d8b3600ec586835b02c5003600680050042002c025801d199e166c44d8f1b179d0076005806f1136155400e80db021100760058015080210cc00e8f1b07aa07645ea406f8b36167c037404b958e166c082403b8b36167c590851d164500360028021001600ec036800d113602fc0258cd30ed63312025c55500da14fc786800b000a1aac074889b017e012c129824f1ee219ac0db81bb032a00e409f82470172086c131827b04e209f407a87f90ed618e4660400d80da1554005804b0282226c35586ef01d201e4129824f00fe3dc433581b70376065406e813f0276091c10584f9043608240c3826304f620cc0ec80e1001a01f411280f480fb12e43ef824104661fdc3f5858f0ad501e678d8bdc80771554010800b007601b444d853f0a263c3438680bf0eba172c22283eb0a3a330a01dc0050aaa002c036803b113601f400e8f1b024500762898717061201e400e84c305e100ee06d803a803b14fc78680b904ba191418481610a761a3403c85ed01a6107c39c80d7003901f678d8aa280db166c03d4057903e1ae4172403b801e03ea017c6c303da2592015c2f305ea17241828753155206645824025830201b40b640218042026c0158025004232ac633848710e6246a015c02500aa0082012c057004a00bc0108007005602a401d406f99b633dc090851d19e1015e0108511004a001c02b8053005e167c2cd806f084a01f46218121020101f62cd8007084a036a037c59b00de1094299406f8b26109461d405780421444012800700a60112017c021004a00bc015859f00ae00ec2698c7680af08d401dc51100a6168400380ac80570cec003802a805f0094003802f004216842cf851100a602b401c803b02a6015c26e82b8807731b426e8bd080732f3c26e8c6a805f00842cf8025000e33245a78cd51976339c1ae81630061008601080590042319c01280071efe241c010802f007202d46554039805e008401280070a261c5c7668039194e32a435d8bca807300942c9802f804a02140108025000e144c76684dd194e2d1c6548bcb0bb20d746524021804a00e40108005007600ba02bcc730a3a31da018c51d19c500860188039004a001c01080a9007709bc6374021920e00c401c8025000e008401d80a918dd00ee010803900760092010c0310042) (ReplayFast.packedGroup 6 0x4c40c58208802700440da801300330f6401b83490e7a0afc1534013802206f400b80b702b62a8c0488017002206f45ee8135025a2c9a008c03b011600440098ab8802300ec02f8019002203340458cb5194a1684039806e8117022c05d40118046004400b408b840e0814743896c80bf00ec02f8c7d00f2041c054806f995a022c11385171965017e09a803b00de0f1402f406f8122017e03680ba8077004c0308c7b19222adc09a8b45033600ec3718e971dbe04c410080928027017c0308c9100be004c030806f011209d4649408989a6325c1a2848704b2009a02fc0d700c201c400b80230026042c02880890182320c04e8c8d044e017a037c24f00de02744b686e51d060184651814b040a029a037c00519a631e4353806f013e2b2c5ac83070ab101be0068ca30a4a075c037409d84a631e4129809d19460184103806f800a334c0378077015a3dfc66f40ad80de01dc050c0c3015901de0078cc480df1a9c5658b59060e01dc037835d19bd027e00c8cc4813b081c05d403b83361e3a018c515001a0b6429086a7001a006403e803b00622f246498005192a035464d403b8032003464986a7001a01f41ec80e500762f24081810b011211a406084531db500ee353800d00fa0394002803b194608dc28e8419013a229c2cf8dd48077003400c8c930b42229a008c01909ba00ec008407180e2358204cc0051df232da037c06f1d3a171432e848507060d5417a85830141023e26381fa810f31c46358c6d178a0e3405a4053811e014c6638bcf07223332029c2cb0042021c029408f816a331c0588b4a811b335c6658b5115860864675401b81660bac00d408388d23bda02cc59d00b101a6006809e80b7031466a404b8436023200ec04301d5002e006804b001e001c0058c93156e2d1418380bd003a3262025c00d0b3e326400680c317921374632402780322f2464f80cb194221cc28e84690b3608f464e4019884a13b404c806900b6009c1aa8019101e012c3018431084e21bc28783310922023c00b8c9117962ae414d8b4680d3016c01383550032203c025860304a610c4213886f0a1e0cc42348491011e005c22e8825192e2f4455f829b1699016e204805a804f1024376802700b7177c01a4027901e102416f886f0dda00640348325004e0f6402d4069901e21bc267840905be16ac00c804b0c060da417b8363081e1074034800508121bb400b8019009616840548cd71996020c5ea4069881221bc2d5804b0c0600641b1880f05be0bdc267800506d2103c20e8c971792020c64a40198096180c00c404b809610242ef84ed0069012e034804b194501a602585cf08120d1403483010bfe076a034c0d90b9e037406c80db01b201a40708355000a037c64a40e18b9e10241a286ed03b5037e059838d0e463a741bc82ee81bb325c06dc4ed001103661e48409068a1b6400781da80971024006804b068a0462025c00519a6012c2128aca8097012c06bc15b016d012e20480d70e32003402583ef08321d4c28a8daa81af003421285ab1596323c786815b0f4633ea069cf1b168903261c680c880cf13745e4402180ce0082068c067032d032e03380d88193019c34240c580ce0d7a061c067031102fe0338190817b019c76840bb80ce080a05cc0670a0102de03381f6816b019c1e640b380ce1762058c0670de102be03385ac8153019c14240a780ce3a62052c0670731028e03388ee8143019c2f9409d80ce1d0a04dc0670a7d024e0338e90809b019c026408b80ce155a040c0670a2501264618049155101de0338f6080df019c2af405380ce2f345ea802117a101261838309185500be034844e802b003c27680150006101404084f7005e1a9c1b981c307ce01240d38077001e0054202808106e6070c276852100de1a9c4b281b300a605a408f407784360ab42ad4049801e1b0c123808b00ed00be0078015080a020427b84ed0a420124243802f0d86037412387ad01de086c151827d0c5d00be796806f04f21694017862e80a7014c1f94069800a2f3c02ec09b17ae024c034805d17a1024e049859f17b5024e292809281371484049405d8126148402e80050136024c2bf8c250a3630dc61c83151666305c033858d03420d94363409b8afe134c5f280930a36134c24185f117d5024e0488bc880e7019c0394091801a033400b408d82e62512040c3d5084e020203fc0cb01a20614124807e80eb010c03a81ef04ad02261e2803b05150216124824d027901d61a4881904ad019e2a480670a2a23fa033c07500ce2364002814480cf241c03a80850a3e019c2908db6810b037c28f85c680eb021404480750a4202f2044c075120e019c2a1806b1b7d01d648380750eee1f541fa841901121d4c3888ebd1122241c269818c8113241c03388f70a4236f2033c00d00cd01f60068c9680eb01f4006808900ce033403a40898a920216327856d0a82022203ec07d010a148406f408580fa148403e80910012021404680070006011c0e44091810a01f4290808d079200b4003891c811b15240ea408580fa14843bd4081814e0fba03ec54900fa0d0c6dd407d8a8e36e202ac07d19560154040818918ce164c5e5408180e201f41068ab880ab01e402a407d88ea01e60668071801a31f2037c71304d61b0a035c521193201ac28a8ce10a3a01bc67382270b3e)) (q (ReplayFast.packedGroup 6 0x42003c005032a00b4007806b001201140038ce302e6002a004c0050a3601ac0ca802d001e001400b80450012338c18482aa803706cc42185fe80070014016800f0006006c01f802a80370014009802d001e006c77c81730046009200dc005002600b428d801b03861bb43c380c70039006e002802d004217fc06384af0035008628d80130f0e0f7c00ec527066d006e0028013005a003c2d78f430826189422540138a4e0014008802d001e0114015822d1efe08a402d4007800a2b02000c0010042006400d851b000a01ac00285270022001c00980490052001400e8c49002e001400880a3106e1c3421682c7187a0104068401d800a312a009c5270022005c0028ce3001207141828124801300146704001803600640028001004e001c63780ab022100061338027000e000400e82150012149c002821518de08ac290810b095a131439e84d502ce0f7400983b4803b0004013821b04e209ec00e802a800300140178267000e31bc0858139027e053400081f2805f0014637802f04e609fc00e402f84ce009c003800900ea00ae0028c6e804f099c00282bd056a06bc40b81710272090c0888c6e804b1f5c0254007800a001c022800502e6001c2ea81950a4e0044035800b19c5008e042803302a9002e00580168043001465d401b803200140068c98803300146424017800a32aa00ac0051931004e00280470a4a01ac244811b0bc20a8c3154011800a3322005c2ab11ce05e2004c1cb039e097a002c01300120034002800b192a331c008800f0a4a32dc668859f114d00460048011001a00140058c950d4e329c00984dd0072146c2928ccb19a2167c00b8ccd00a632dc00a84b319a5005e002800b001200342908c948017004c00480170016148403e400b802e004400580430012003400c8521179100660098009002e00c40058001001a0e3400c8c9f0b36006c64d80b5018a324a00dc515002d006629080178022002c02180130012003400b8c9119522f2c292891b0185005e008800b0086004c0048017003201f466c8bd10a3614941ca8cd719ba167c05a4019802e0044005804300320d1402e83f5071a0bea00cc0170022002c021801917ba2f5c2d087e28033005c008800b008600fc004800d071a006428d8525123e00846758ced07fa33ba00ccc9d168a328c0e2835d04a6054200bc0110016010c0098009001a005c03e8c93179213b4044806d0185005e008800b0086004c0048525002e32e466c8bd1002a07141278cde802f004400580430a4a0024000803f0026005c11b801500ba10641a38b48802f002448f80170032094c00d8cc303ce2f3200dc4ed0186045c5ec4019923e028200bc0c317ad002e00980110012002c2348487002e006400d802500060a4c2928077197232fc0118cc2804b003403e8ca319263274129800f0976019a00dc0090022004c00b800b090e11a4006801b00fa328c64e85a10479006e00480110026005c00c800b090e11a400180070a4a247c00d8cdd19b2337c32682530149006e48f800900221a9c00d835d16b22d5c5a980238716043200dc00900221a9c00980050146146c0464019995e32a435380030526001c65280190b762ae200bc0110016121c2348013001200c4036801719521a9c14980191db5005e008800b090e004c004803108d2003400b852100fa328c64f82530325005e008800b090e004c004803108d2000c14980771982094c170400b802600240068873002e01f40058ca0803332941ae8b46802f00240018007052600443538013000a148400b804f11b6040a00bc009000e0044353801310e6001400b851b0b3e020438b81590055005e66e8b5719862b240ce8bda80271504008c009001a3194008851b18e100460098011002e31a418280730b4201942418c78802f00440098009001a3194633800f0afe149448e8c7918ee2f141c9801880270044004800d18da31942928c770b3e004c00b8c69001e13b463a80af018a3b345e2826716820d840cf80198a4231ca00bcc7118da0014051808706ba099c5a040138012003428d8c648023001463540098012318c633806118ca01a40bb8c788013001400880131902002401a8cd1192a033402c8cd2801300140088c81002621cc2438cd30b42094c00b8009179e325405c85171995005e0028873090a331c2438469008602540128b4b12620262009c0e70023018400980710026005c05b815b00222ae4652826f00aa32a2008c013002e01e40088047090a21cc04b80810e2e1c3401e4011802e02dc0ad801300f200440da8ab9196a32a409a85a1168e024c1ae80b11dea02cc1c183491795005e00980611921004e2a0801100c2004c0da8c7b002e325c00c801a803f1b4433e87af03fa02fa00dcbc9156e03240138c92803301840098011036a31ec00b8bc9192e006400d812d19460224649401b871a0d7400d83bc803304d400980611689005e1a480190706327c145859b041e328c03180d31926013455b8eab1689004e00881b50026005c145805106921cf426e838307ba00bc01182110766020438b82f508321ecc00f80e3073d00be0da83490706137439e80b702b6050c017807b0216010c040871705ea10643d9801f082e2c5c04180ec805f166c10780370135005e0de8017005e2f6405b809b041e050c01bc6d10d2a) (ReplayFast.packedGroup 2 0x400380d7000a2b040048003011d00260028009001606ac04d400b8002005c002801f169d002600380cd0001001e00a8061000704a4000c0010032003400a8525000a149c01680070e96000c361821502de1754007873b0036004c03f80cf022a015a003c0070a4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27771 : (runProg 6 (evenMask 217) (s27771,get4 s27771 0) p27771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h54 h67 h74 h75 h85 h89 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s27771 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5208,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u25 (R u9 Z1264 9) 25),Z6352,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨Z2164,Z7091,Z2164,Z2164⟩,⟨Z3104,(R Z7656 u85 85),Z3104,Z3104⟩⟩,⟨⟨Z309,Z5483,Z309,Z309⟩,⟨(R u96 Z1560 96),Z6660,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2336,(R (R Z7206 u10 10) u74 74),Z2336,Z2336⟩,Z3333⟩,⟨⟨Z721,Z5728,Z721,Z721⟩,⟨Z1818,(R Z6827 u85 85),Z1818,Z1818⟩,⟨(R u112 Z2479 112),(R Z7401 u13 13),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3618⟩,⟨⟨Z1031,Z6032,Z1031,Z1031⟩,⟨(R Z1976 u118 118),Z6962,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u115 Z2830 115),Z7525,(R u115 Z2830 115),(R u115 Z2830 115)⟩,Z3831⟩⟩,⟨⟨⟨Z179,Z5337,Z179,Z179⟩,⟨(R Z1359 u74 74),Z6436,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2214 u11 11),(R Z7116 u85 85),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3125,(R Z7687 u85 85),Z3125,Z3125⟩⟩,⟨⟨(R Z349 u67 67),Z5538,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1605 96),Z6727,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),(R (R Z7225 u10 10) u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5765,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1851,Z6878,Z1851,Z1851⟩,⟨(R u115 (R u113 Z2614 113) 115),(R (R Z7425 u13 13) u85 85),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3661⟩,⟨⟨(R u54 Z1105 54),Z6114,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z2007,Z6997,Z2007,Z2007⟩,⟨(R u49 (R u25 Z2911 25) 49),(R Z7546 u41 41),(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩,Z3869⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5413,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1432 32),Z6536,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),Z7148,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3203,(R Z7778 u41 41),Z3203,Z3203⟩⟩,⟨⟨Z405,Z5574,Z405,Z405⟩,⟨(R u96 Z1654 96),(R (R (R Z6757 u10 10) u41 41) u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),(R (R Z7254 u10 10) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3464⟩,⟨⟨Z936,Z5834,Z936,Z936⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z6902 u10 10) u13 13) u74 74),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2680 u114 114),(R Z7459 u13 13),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3741⟩,⟨⟨Z1162,Z6156,Z1162,Z1162⟩,⟨Z2030,Z7034,Z2030,Z2030⟩,⟨(R (R Z2997 u114 114) u121 121),Z7588,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4774⟩⟩,⟨⟨⟨Z284,Z5437,Z284,Z284⟩,⟨(R (R Z1518 u85 85) u89 89),Z6596,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2285 112),Z7172,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3260,Z7817,Z3260,Z3260⟩⟩,⟨⟨(R Z617 u74 74),Z5660,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R Z1760 u97 97),Z6796,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2437 112),(R (R (R Z7272 u10 10) u41 41) u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3515⟩,⟨⟨Z999,(R (R Z5963 u10 10) u74 74),Z999,Z999⟩,⟨(R u54 Z1934 54),(R Z6936 u13 13),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 (R Z2755 u50 50) 54),(R Z7489 u85 85),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3794⟩,⟨⟨(R u32 Z1210 32),(R (R Z6212 u10 10) u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),(R Z7069 u13 13),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u115 Z3045 115),(R Z7614 u41 41),(R u115 Z3045 115),(R u115 Z3045 115)⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5225,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u25 (R Z1276 u17 17) 25),Z6372,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨Z2170,Z7097,Z2170,Z2170⟩,⟨Z3108,(R Z7664 u85 85),Z3108,Z3108⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5505,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1575 32),Z6696,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2341,(R (R Z7211 u10 10) u74 74),Z2341,Z2341⟩,Z3341⟩,⟨⟨(R Z749 u11 11),Z5745,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1828,Z6842,Z1828,Z1828⟩,⟨(R u112 Z2483 112),(R Z7409 u13 13),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3633⟩,⟨⟨Z1041,Z6045,Z1041,Z1041⟩,⟨Z1988,Z6967,Z1988,Z1988⟩,⟨(R Z2837 u117 117),Z7531,(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3848⟩⟩,⟨⟨⟨Z183,Z5359,Z183,Z183⟩,⟨(R u75 Z1394 75),(R Z6456 u85 85),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u75 Z2224 75),(R Z7130 u41 41),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3134,Z7738,Z3134,Z3134⟩⟩,⟨⟨Z354,Z5543,Z354,Z354⟩,⟨(R u32 Z1642 32),Z6738,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z7230 u10 10) u74 74) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3434⟩,⟨⟨Z883,Z5785,Z883,Z883⟩,⟨Z1858,(R Z6886 u13 13),Z1858,Z1858⟩,⟨(R u115 Z2626 115),(R (R Z7432 u13 13) u85 85),(R u115 Z2626 115),(R u115 Z2626 115)⟩,Z3670⟩,⟨⟨(R Z1142 u85 85),(R Z6124 u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2016,Z7006,Z2016,Z2016⟩,⟨Z2962,Z7555,Z2962,Z2962⟩,Z3873⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5418,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1451 96),(R Z6543 u41 41),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),(R Z7152 u41 41),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3210 u118 118),Z7784,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u75 Z557 75),Z5581,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1658 96),(R (R Z6762 u10 10) u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z7258 u10 10) u41 41) u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3489⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5852,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1906,(R (R Z6907 u10 10) u74 74),Z1906,Z1906⟩,⟨(R u54 (R u49 Z2688 49) 54),(R (R Z7470 u13 13) u41 41),(R u54 (R u49 Z2688 49) 54),(R u54 (R u49 Z2688 49) 54)⟩,Z3760⟩,⟨⟨Z1173,Z6168,Z1173,Z1173⟩,⟨(R u48 Z2039 48),(R (R Z7040 u10 10) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3006,Z7593,Z3006,Z3006⟩,Z4808⟩⟩,⟨⟨⟨Z289,Z5441,Z289,Z289⟩,⟨(R u32 Z1523 32),Z6606,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R (R (R Z7192 u10 10) u13 13) u74 74),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7828 u41 41),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z664,Z5679,Z664,Z664⟩,⟨Z1765,Z6805,Z1765,Z1765⟩,⟨(R u48 Z2461 48),(R (R (R Z7277 u10 10) u41 41) u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3524⟩,⟨⟨Z1010,(R Z5982 u85 85),Z1010,Z1010⟩,⟨Z1951,(R Z6942 u13 13),Z1951,Z1951⟩,⟨Z2787,(R Z7494 u41 41),Z2787,Z2787⟩,Z3810⟩,⟨⟨(R u32 Z1221 32),(R Z6300 u13 13),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),(R (R Z7075 u13 13) u41 41),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3060,Z7627,Z3060,Z3060⟩,Z5056⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5312,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1333 u10 10),Z6396,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2184 u74 74),Z7103,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3114,(R (R Z7670 u41 41) u85 85),Z3114,Z3114⟩⟩,⟨⟨Z334,Z5524,Z334,Z334⟩,⟨(R u32 Z1579 32),Z6712,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2345,(R (R (R Z7215 u10 10) u74 74) u85 85),Z2345,Z2345⟩,Z3375⟩,⟨⟨(R u75 Z767 75),Z5749,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1838,Z6852,Z1838,Z1838⟩,⟨(R u49 Z2499 49),(R Z7414 u13 13),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3642⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6072,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1993,(R Z6972 u85 85),Z1993,Z1993⟩,⟨(R Z2887 u118 118),Z7536,(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3858⟩⟩,⟨⟨⟨Z187,Z5370,Z187,Z187⟩,⟨(R u32 Z1418 32),(R (R Z6466 u41 41) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2228 75),Z7135,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3155 u117 117),(R Z7750 u41 41),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z382,Z5555,Z382,Z382⟩,⟨(R u96 Z1646 96),Z6742,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z7235 u10 10) u74 74) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3452⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5792,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1866,Z6891,Z1866,Z1866⟩,⟨Z2647,(R Z7447 u13 13),Z2647,Z2647⟩,Z3708⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z6138,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2021,Z7015,Z2021,Z2021⟩,⟨(R Z2970 u50 50),Z7565,(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z3880⟩⟩,⟨⟨⟨Z263,Z5429,Z263,Z263⟩,⟨Z1466,Z6564,Z1466,Z1466⟩,⟨(R u48 Z2261 48),(R Z7157 u41 41),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3228,(R Z7797 u41 41),Z3228,Z3228⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5586,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6781 u13 13) u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R (R Z7263 u10 10) u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3496⟩,⟨⟨(R u115 Z971 115),Z5868,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z6911 u10 10) u74 74),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u49 Z2698 49),(R Z7477 u13 13),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3764⟩,⟨⟨Z1193,(R (R Z6180 u10 10) u74 74),Z1193,Z1193⟩,⟨(R u48 Z2047 48),(R (R Z7045 u10 10) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3015,Z7601,Z3015,Z3015⟩,Z4818⟩⟩,⟨⟨⟨Z294,Z5454,Z294,Z294⟩,⟨(R u96 Z1546 96),Z6628,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2326,(R (R (R Z7196 u10 10) u13 13) u74 74),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7832 u41 41),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z669 u73 73),Z5707,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6811 u41 41),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z7287 u10 10) u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3561⟩,⟨⟨Z1017,Z5996,Z1017,Z1017⟩,⟨Z1959,Z6946,Z1959,Z1959⟩,⟨Z2796,Z7500,Z2796,Z2796⟩,Z3823⟩,⟨⟨(R u96 Z1242 96),(R Z6320 u13 13),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7081 u13 13),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3077,(R Z7644 u85 85),Z3077,Z3077⟩,Z5101⟩⟩⟩,⟨⟨⟨⟨Z160,Z5330,Z160,Z160⟩,⟨(R Z1355 u89 89),Z6420,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2189,(R Z7110 u85 85),Z2189,Z2189⟩,⟨Z3119,(R Z7682 u85 85),Z3119,Z3119⟩⟩,⟨⟨Z341,Z5532,Z341,Z341⟩,⟨(R u96 Z1601 96),Z6721,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z7220 u10 10) u41 41) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3385⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5757,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1845,(R Z6863 u41 41),Z1845,Z1845⟩,⟨(R u115 (R u113 Z2604 113) 115),(R Z7420 u13 13),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,Z3651⟩,⟨⟨(R u54 Z1099 54),Z6088,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨Z2001,(R Z6981 u85 85),Z2001,Z2001⟩,⟨(R u49 Z2898 49),Z7540,(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3862⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5381,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1425 32),(R Z6480 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2233 75),Z7141,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u54 Z3163 54),(R Z7769 u41 41),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z400,Z5563,Z400,Z400⟩,⟨(R u96 Z1650 96),(R (R (R Z6752 u10 10) u74 74) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,(R (R Z7249 u10 10) u74 74),Z2401,Z2401⟩,Z3458⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5815,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1870,Z6895,Z1870,Z1870⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7454 u13 13) u41 41),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3724⟩,⟨⟨Z1152,(R Z6143 u41 41),Z1152,Z1152⟩,⟨Z2026,(R Z7020 u41 41),Z2026,Z2026⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7570 u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5433,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6578,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z7167,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3236,Z7806,Z3236,Z3236⟩⟩,⟨⟨(R Z590 u11 11),Z5649,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1751,(R Z6789 u13 13),Z1751,Z1751⟩,⟨(R u112 Z2433 112),(R (R Z7268 u10 10) u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3503⟩,⟨⟨Z991,Z5872,Z991,Z991⟩,⟨Z1929,(R (R Z6916 u10 10) u74 74),Z1929,Z1929⟩,⟨(R u54 Z2748 54),(R Z7485 u13 13),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3771⟩,⟨⟨(R Z1197 u85 85),(R (R Z6202 u10 10) u74 74),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2061 112),(R (R Z7050 u10 10) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3023 u51 51),Z7608,(R Z3023 u51 51),(R Z3023 u51 51)⟩,Z4875⟩⟩,⟨⟨⟨Z298,Z5469,Z298,Z298⟩,⟨(R u96 Z1556 96),(R Z6640 u41 41),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,(R (R (R Z7201 u10 10) u13 13) u74 74),Z2332,Z2332⟩,⟨Z3322,Z7851,Z3322,Z3322⟩⟩,⟨⟨(R Z695 u13 13),Z5715,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u115 Z1797 115),(R Z6821 u85 85),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u112 Z2475 112),(R (R Z7291 u10 10) u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3614⟩,⟨⟨Z1025,Z6008,Z1025,Z1025⟩,⟨Z1972,Z6953,Z1972,Z1972⟩,⟨(R Z2809 u51 51),(R Z7508 u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3827⟩,⟨⟨(R u25 (R u9 Z1257 9) 25),(R Z6340 u13 13),(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨Z2153,Z7086,Z2153,Z2153⟩,⟨Z3086,(R Z7651 u85 85),Z3086,Z3086⟩,Z5146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z5209,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u25 (R u9 Z1266 9) 25),(R Z6356 u85 85),(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨Z2165,Z7092,Z2165,Z2165⟩,⟨Z3105,(R Z7659 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z310,Z5484,Z310,Z310⟩,⟨(R u96 Z1561 96),Z6664,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2338,(R (R Z7207 u10 10) u74 74),Z2338,Z2338⟩,Z3335⟩,⟨⟨(R Z723 u74 74),Z5730,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1820,Z6839,Z1820,Z1820⟩,⟨(R u112 Z2480 112),(R Z7402 u13 13),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3619⟩,⟨⟨Z1036,(R (R Z6034 u10 10) u74 74),Z1036,Z1036⟩,⟨Z1977,Z6963,Z1977,Z1977⟩,⟨(R u115 Z2831 115),Z7527,(R u115 Z2831 115),(R u115 Z2831 115)⟩,Z3832⟩⟩,⟨⟨⟨Z180,Z5339,Z180,Z180⟩,⟨Z1360,Z6440,Z1360,Z1360⟩,⟨Z2217,(R Z7117 u85 85),Z2217,Z2217⟩,⟨Z3127,(R Z7734 u41 41),Z3127,Z3127⟩⟩,⟨⟨(R Z351 u67 67),Z5539,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1608 96),(R (R Z6731 u10 10) u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2363 48),(R (R Z7226 u10 10) u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5767,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1853,Z6881,Z1853,Z1853⟩,⟨(R u115 (R u113 Z2615 113) 115),(R (R (R Z7427 u13 13) u41 41) u85 85),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3663⟩,⟨⟨(R u54 Z1114 54),Z6116,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2010,(R Z7002 u41 41),Z2010,Z2010⟩,⟨Z2946,(R Z7548 u41 41),Z2946,Z2946⟩,Z3870⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5414,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1440 96),Z6540,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z7149,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3205 u118 118),(R Z7779 u41 41),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u75 Z544 75),Z5576,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1655 96),(R (R Z6758 u10 10) u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),(R (R Z7255 u10 10) u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3465⟩,⟨⟨Z941,Z5836,Z941,Z941⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6903 u10 10) u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u54 (R u49 Z2682 49) 54),(R Z7460 u13 13),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3756⟩,⟨⟨Z1163,Z6158,Z1163,Z1163⟩,⟨(R u48 Z2032 48),Z7036,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2999,Z7589,Z2999,Z2999⟩,Z4800⟩⟩,⟨⟨⟨Z286,Z5438,Z286,Z286⟩,⟨Z1519,Z6600,Z1519,Z1519⟩,⟨(R u112 Z2286 112),(R (R (R Z7188 u10 10) u13 13) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3261,(R Z7819 u41 41),Z3261,Z3261⟩⟩,⟨⟨Z658,Z5668,Z658,Z658⟩,⟨(R (R Z1761 u97 97) u114 114),Z6798,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2456 48),(R (R (R Z7274 u10 10) u41 41) u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3517⟩,⟨⟨Z1002,(R (R Z5964 u10 10) u74 74),Z1002,Z1002⟩,⟨(R u54 Z1941 54),(R Z6937 u13 13),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u54 (R Z2756 u50 50) 54),Z7491,(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3795⟩,⟨⟨(R u32 Z1215 32),(R (R Z6220 u10 10) u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),(R (R Z7070 u13 13) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3048 u121 121),(R Z7615 u41 41),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5231,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,Z6380,Z1307,Z1307⟩,⟨Z2176,Z7099,Z2176,Z2176⟩,⟨Z3109,(R Z7666 u85 85),Z3109,Z3109⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5508,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1576 32),Z6700,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2342,(R (R Z7212 u10 10) u74 74),Z2342,Z2342⟩,Z3357⟩,⟨⟨(R u75 Z761 75),Z5746,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1830,Z6844,Z1830,Z1830⟩,⟨(R u112 Z2484 112),(R Z7410 u13 13),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3635⟩,⟨⟨Z1044,Z6046,Z1044,Z1044⟩,⟨Z1989,Z6968,Z1989,Z1989⟩,⟨Z2840,(R Z7532 u41 41),Z2840,Z2840⟩,Z3852⟩⟩,⟨⟨⟨Z184,Z5360,Z184,Z184⟩,⟨(R u75 Z1403 75),(R Z6458 u85 85),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2225 75),Z7131,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7746,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z378,Z5547,Z378,Z378⟩,⟨(R u96 Z1643 96),Z6739,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),(R (R (R (R Z7231 u10 10) u41 41) u74 74) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3437⟩,⟨⟨Z894,Z5786,Z894,Z894⟩,⟨Z1859,Z6887,Z1859,Z1859⟩,⟨Z2628,(R (R Z7433 u13 13) u85 85),Z2628,Z2628⟩,Z3679⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z6130,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2017,Z7007,Z2017,Z2017⟩,⟨Z2965,Z7556,Z2965,Z2965⟩,Z3874⟩⟩,⟨⟨⟨Z247,Z5422,Z247,Z247⟩,⟨(R u96 Z1452 96),Z6546,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),(R Z7154 u41 41),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,Z7791,Z3211,Z3211⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5582,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1712,(R (R Z6763 u10 10) u74 74),Z1712,Z1712⟩,⟨(R u48 Z2410 48),(R (R Z7259 u10 10) u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3491⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5859,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6908 u10 10) u74 74),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u49 Z2692 49),(R (R Z7472 u13 13) u41 41),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3761⟩,⟨⟨Z1180,(R (R (R Z6174 u10 10) u13 13) u74 74),Z1180,Z1180⟩,⟨(R u48 Z2041 48),(R (R (R Z7041 u10 10) u74 74) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3009,Z7595,Z3009,Z3009⟩,Z4809⟩⟩,⟨⟨⟨Z291,Z5442,Z291,Z291⟩,⟨(R u32 Z1532 32),Z6608,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2309,(R (R (R Z7193 u10 10) u13 13) u74 74),Z2309,Z2309⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7829 u41 41),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z665 u73 73),Z5702,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1770,Z6808,Z1770,Z1770⟩,⟨(R u48 Z2462 48),(R (R Z7279 u10 10) u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3525⟩,⟨⟨Z1014,Z5990,Z1014,Z1014⟩,⟨Z1954,(R Z6943 u13 13),Z1954,Z1954⟩,⟨Z2789,Z7495,Z2789,Z2789⟩,Z3813⟩,⟨⟨(R u96 Z1235 96),(R (R Z6304 u13 13) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,(R Z7076 u13 13),Z2110,Z2110⟩,⟨Z3061,Z7629,Z3061,Z3061⟩,Z5062⟩⟩⟩,⟨⟨⟨⟨Z141,Z5314,Z141,Z141⟩,⟨Z1348,(R Z6402 u85 85),Z1348,Z1348⟩,⟨(R Z2185 u74 74),Z7104,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3115,(R (R Z7671 u41 41) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z335,Z5526,Z335,Z335⟩,⟨(R u32 Z1580 32),(R (R Z6714 u10 10) u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,(R (R Z7217 u10 10) u74 74),Z2348,Z2348⟩,Z3378⟩,⟨⟨(R u75 Z768 75),Z5751,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1840,Z6853,Z1840,Z1840⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R Z7416 u13 13) u41 41),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3644⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6073 u41 41),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1995,(R Z6973 u85 85),Z1995,Z1995⟩,⟨(R Z2890 u118 118),Z7537,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3859⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5371,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1419 32),(R (R Z6468 u41 41) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,Z7136,Z2229,Z2229⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7752 u41 41),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z383,Z5558,Z383,Z383⟩,⟨(R u96 Z1647 96),(R (R (R Z6749 u10 10) u13 13) u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),(R (R (R Z7236 u10 10) u74 74) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3454⟩,⟨⟨Z920,Z5794,Z920,Z920⟩,⟨Z1867,Z6892,Z1867,Z1867⟩,⟨Z2648,(R Z7449 u13 13),Z2648,Z2648⟩,Z3710⟩,⟨⟨(R Z1147 u118 118),Z6139,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2023,(R Z7016 u41 41),Z2023,Z2023⟩,⟨(R Z2971 u50 50),Z7566,(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z3881⟩⟩,⟨⟨⟨Z267,Z5430,Z267,Z267⟩,⟨(R u25 Z1484 25),Z6568,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨(R u112 Z2269 112),Z7159,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3229,(R Z7799 u41 41),Z3229,Z3229⟩⟩,⟨⟨Z565,Z5597,Z565,Z565⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6783 u13 13),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R (R Z7264 u10 10) u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3498⟩,⟨⟨(R u115 Z980 115),Z5869,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z6913 u10 10) u74 74),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u49 Z2699 49),(R Z7478 u13 13),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3765⟩,⟨⟨Z1194,(R (R (R Z6186 u10 10) u74 74) u85 85),Z1194,Z1194⟩,⟨(R u48 Z2048 48),(R (R (R Z7046 u10 10) u41 41) u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3018,Z7602,Z3018,Z3018⟩,Z4822⟩⟩,⟨⟨⟨Z295,Z5455,Z295,Z295⟩,⟨(R u96 Z1547 96),(R Z6632 u41 41),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2327,(R (R (R Z7198 u10 10) u13 13) u74 74),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7837,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z670 u73 73),Z5708,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6812,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R (R Z7288 u10 10) u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3564⟩,⟨⟨Z1018,Z5998,Z1018,Z1018⟩,⟨Z1963,Z6949,Z1963,Z1963⟩,⟨Z2797,(R Z7502 u85 85),Z2797,Z2797⟩,Z3824⟩,⟨⟨(R u96 Z1244 96),(R (R Z6324 u13 13) u41 41),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7082,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3078,(R (R Z7645 u41 41) u85 85),Z3078,Z3078⟩,Z5107⟩⟩⟩,⟨⟨⟨⟨Z161,Z5332,Z161,Z161⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6422 u41 41),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2197,(R (R Z7111 u41 41) u85 85),Z2197,Z2197⟩,⟨Z3120,(R Z7683 u85 85),Z3120,Z3120⟩⟩,⟨⟨Z342,Z5533,Z342,Z342⟩,⟨(R u96 Z1602 96),Z6722,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),(R (R Z7221 u10 10) u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3388⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5759,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1846,(R Z6865 u41 41),Z1846,Z1846⟩,⟨(R u115 (R u113 Z2605 113) 115),(R Z7421 u13 13),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3654⟩,⟨⟨Z1101,Z6100,Z1101,Z1101⟩,⟨Z2002,Z6992,Z2002,Z2002⟩,⟨(R u49 (R u25 Z2902 25) 49),Z7542,(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩,Z3863⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5389,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1426 32),(R Z6488 u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2236,Z7142,Z2236,Z2236⟩,⟨Z3181,Z7770,Z3181,Z3181⟩⟩,⟨⟨Z401,Z5564,Z401,Z401⟩,⟨(R u96 Z1651 96),(R (R Z6754 u10 10) u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z7250 u10 10) u41 41) u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3460⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5816,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1871,Z6897,Z1871,Z1871⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7455 u13 13),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3733⟩,⟨⟨Z1159,(R Z6144 u41 41),Z1159,Z1159⟩,⟨Z2027,(R Z7021 u41 41),Z2027,Z2027⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7571 u41 41) u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3885⟩⟩,⟨⟨⟨Z276,Z5434,Z276,Z276⟩,⟨(R (R Z1514 u85 85) u89 89),Z6580,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),Z7169,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3251,Z7812,Z3251,Z3251⟩⟩,⟨⟨(R Z591 u10 10),Z5652,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1753,(R Z6791 u13 13),Z1753,Z1753⟩,⟨(R u112 Z2434 112),(R (R Z7269 u10 10) u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3505⟩,⟨⟨Z992,Z5955,Z992,Z992⟩,⟨(R u54 Z1930 54),(R Z6932 u13 13),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 Z2749 54),(R Z7486 u13 13),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3773⟩,⟨⟨(R Z1198 u85 85),(R (R Z6204 u10 10) u74 74),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2064 112),(R (R Z7051 u10 10) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3025 u51 51),Z7610,(R Z3025 u51 51),(R Z3025 u51 51)⟩,Z4900⟩⟩,⟨⟨⟨Z299,Z5473,Z299,Z299⟩,⟨(R u96 Z1557 96),(R Z6647 u41 41),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,(R (R Z7202 u10 10) u74 74),Z2333,Z2333⟩,⟨Z3326,Z7852,Z3326,Z3326⟩⟩,⟨⟨(R Z697 u10 10),Z5720,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u115 Z1799 115),(R (R Z6822 u41 41) u85 85),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u112 Z2476 112),(R (R Z7292 u10 10) u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3615⟩,⟨⟨Z1027,Z6016,Z1027,Z1027⟩,⟨(R Z1973 u118 118),Z6955,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2810 u51 51),(R Z7511 u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3828⟩,⟨⟨(R u25 Z1258 25),(R Z6344 u13 13),(R u25 Z1258 25),(R u25 Z1258 25)⟩,⟨(R (R Z2158 u10 10) u41 41),Z7087,(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z3094,(R Z7652 u85 85),Z3094,Z3094⟩,Z5164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z5214,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u25 (R u9 Z1270 9) 25),Z6361,(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨Z2167,Z7093,Z2167,Z2167⟩,⟨Z3106,(R (R Z7660 u41 41) u85 85),Z3106,Z3106⟩⟩,⟨⟨Z320,Z5487,Z320,Z320⟩,⟨(R u32 Z1573 32),Z6668,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2339,(R (R (R Z7208 u10 10) u41 41) u74 74),Z2339,Z2339⟩,Z3337⟩,⟨⟨Z724,Z5731,Z724,Z724⟩,⟨Z1821,Z6840,Z1821,Z1821⟩,⟨(R u112 Z2481 112),(R (R Z7404 u13 13) u41 41),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3620⟩,⟨⟨Z1037,(R (R Z6035 u10 10) u74 74),Z1037,Z1037⟩,⟨Z1978,(R Z6964 u41 41),Z1978,Z1978⟩,⟨(R u115 Z2832 115),Z7529,(R u115 Z2832 115),(R u115 Z2832 115)⟩,Z3842⟩⟩,⟨⟨⟨Z181,Z5352,Z181,Z181⟩,⟨(R u25 Z1362 25),Z6444,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2218,Z7128,Z2218,Z2218⟩,⟨Z3130,Z7735,Z3130,Z3130⟩⟩,⟨⟨(R Z352 u67 67),Z5540,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1636 32),Z6735,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7228 u10 10) u74 74) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5780,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1856,Z6883,Z1856,Z1856⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R Z7428 u13 13) u85 85),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3665⟩,⟨⟨Z1133,Z6120,Z1133,Z1133⟩,⟨Z2013,Z7003,Z2013,Z2013⟩,⟨Z2958,(R Z7551 u41 41),Z2958,Z2958⟩,Z3871⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5416,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1445 96),(R Z6541 u41 41),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),Z7150,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3206 u118 118),(R Z7780 u41 41),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u75 Z545 75),Z5577,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1656 96),(R (R Z6760 u10 10) u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),(R (R Z7256 u10 10) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3467⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5837,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1899,(R (R Z6904 u10 10) u74 74),Z1899,Z1899⟩,⟨(R u54 (R u49 Z2686 49) 54),(R Z7467 u13 13),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3758⟩,⟨⟨Z1164,Z6162,Z1164,Z1164⟩,⟨(R u48 Z2035 48),(R (R (R Z7038 u10 10) u13 13) u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3002,(R Z7590 u41 41),Z3002,Z3002⟩,Z4802⟩⟩,⟨⟨⟨Z287,Z5439,Z287,Z287⟩,⟨(R u32 Z1520 32),(R Z6602 u41 41),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z7189 u10 10) u13 13) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3262,(R Z7821 u41 41),Z3262,Z3262⟩⟩,⟨⟨Z659,Z5669,Z659,Z659⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6799 u41 41),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u48 Z2457 48),(R (R (R Z7275 u10 10) u41 41) u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3519⟩,⟨⟨Z1005,(R Z5972 u13 13),Z1005,Z1005⟩,⟨(R u54 Z1943 54),(R (R Z6939 u13 13) u41 41),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 (R Z2757 u50 50) 54),Z7492,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3799⟩,⟨⟨(R u32 Z1218 32),(R (R Z6224 u10 10) u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),(R Z7072 u13 13),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3052,(R Z7616 u41 41),Z3052,Z3052⟩,Z5028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5269,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u25 Z1312 25),Z6386,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2179,(R Z7100 u41 41),Z2179,Z2179⟩,⟨Z3112,(R (R Z7667 u41 41) u85 85),Z3112,Z3112⟩⟩,⟨⟨Z329,Z5513,Z329,Z329⟩,⟨(R u32 Z1577 32),Z6704,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2343,(R (R Z7213 u10 10) u74 74),Z2343,Z2343⟩,Z3359⟩,⟨⟨(R u75 Z763 75),Z5747,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1832,Z6845,Z1832,Z1832⟩,⟨(R u112 Z2485 112),(R (R Z7411 u13 13) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3639⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6048,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1990,Z6969,Z1990,Z1990⟩,⟨(R u54 Z2841 54),Z7533,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3854⟩⟩,⟨⟨⟨Z185,Z5363,Z185,Z185⟩,⟨(R u75 Z1406 75),(R Z6460 u85 85),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2226,Z7133,Z2226,Z2226⟩,⟨(R (R Z3153 u117 117) u121 121),Z7747,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z379,Z5548,Z379,Z379⟩,⟨(R u96 Z1644 96),Z6740,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z7232 u10 10) u74 74) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3439⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5787,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1860,Z6888,Z1860,Z1860⟩,⟨Z2645,(R Z7444 u13 13),Z2645,Z2645⟩,Z3680⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z6136,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2018,Z7010,Z2018,Z2018⟩,⟨(R Z2967 u50 50),Z7562,(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z3875⟩⟩,⟨⟨⟨Z261,Z5423,Z261,Z261⟩,⟨(R u96 Z1456 96),Z6548,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),(R Z7155 u41 41),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3222,Z7794,Z3222,Z3222⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5583,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1723,(R Z6779 u13 13),Z1723,Z1723⟩,⟨(R u48 Z2411 48),(R (R Z7261 u10 10) u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3493⟩,⟨⟨Z967,Z5862,Z967,Z967⟩,⟨(R Z1919 u97 97),(R (R Z6909 u10 10) u74 74),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u49 Z2693 49),(R (R Z7473 u13 13) u41 41),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3762⟩,⟨⟨Z1184,(R (R (R Z6175 u10 10) u13 13) u74 74),Z1184,Z1184⟩,⟨(R u48 Z2044 48),(R (R Z7043 u10 10) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3011,(R Z7598 u41 41),Z3011,Z3011⟩,Z4811⟩⟩,⟨⟨⟨Z292,Z5446,Z292,Z292⟩,⟨(R u32 Z1533 32),Z6616,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2318 u13 13) u41 41),(R (R (R Z7194 u10 10) u13 13) u74 74),(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7830 u41 41),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z666 u73 73),Z5704,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6809,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2463 48),(R (R Z7281 u10 10) u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3536⟩,⟨⟨Z1015,Z5992,Z1015,Z1015⟩,⟨Z1955,(R Z6944 u13 13),Z1955,Z1955⟩,⟨Z2790,Z7497,Z2790,Z2790⟩,Z3820⟩,⟨⟨(R u96 Z1238 96),(R Z6312 u13 13),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7078 u13 13),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3066,Z7630,Z3066,Z3066⟩,Z5088⟩⟩⟩,⟨⟨⟨⟨Z158,Z5323,Z158,Z158⟩,⟨Z1351,(R Z6404 u85 85),Z1351,Z1351⟩,⟨(R Z2186 u74 74),(R Z7108 u85 85),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3117,(R (R Z7672 u41 41) u85 85),Z3117,Z3117⟩⟩,⟨⟨Z336,Z5528,Z336,Z336⟩,⟨(R u96 Z1599 96),Z6717,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),(R (R Z7218 u10 10) u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3380⟩,⟨⟨(R u75 Z769 75),Z5752,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1843,Z6857,Z1843,Z1843⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z7417 u13 13),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3645⟩,⟨⟨Z1095,Z6080,Z1095,Z1095⟩,⟨Z1996,(R Z6974 u85 85),Z1996,Z1996⟩,⟨(R Z2892 u118 118),Z7538,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3860⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5372,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1420 32),(R Z6470 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2230 75),(R Z7138 u41 41),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7755,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z385,Z5561,Z385,Z385⟩,⟨(R u96 Z1648 96),(R (R Z6750 u10 10) u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7237 u10 10) u74 74) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3455⟩,⟨⟨Z923,Z5795,Z923,Z923⟩,⟨Z1868,Z6893,Z1868,Z1868⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7451 u13 13),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3715⟩,⟨⟨Z1148,Z6140,Z1148,Z1148⟩,⟨Z2024,(R Z7018 u41 41),Z2024,Z2024⟩,⟨Z2984,(R Z7568 u85 85),Z2984,Z2984⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5431,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1502,Z6570,Z1502,Z1502⟩,⟨(R u112 Z2273 112),Z7161,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3234,Z7804,Z3234,Z3234⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z5624,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6784 u13 13),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R (R (R Z7265 u10 10) u41 41) u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3500⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5870,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1924,(R (R Z6914 u10 10) u74 74),Z1924,Z1924⟩,⟨(R u49 Z2700 49),(R Z7483 u13 13),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3767⟩,⟨⟨(R Z1195 u85 85),(R (R (R Z6188 u10 10) u74 74) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2050 48),(R (R Z7047 u10 10) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3020 u51 51),Z7603,(R Z3020 u51 51),(R Z3020 u51 51)⟩,Z4848⟩⟩,⟨⟨⟨Z296,Z5464,Z296,Z296⟩,⟨(R u96 Z1548 96),(R Z6637 u41 41),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2328,(R (R (R Z7199 u10 10) u13 13) u74 74),Z2328,Z2328⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7839,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5713,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6814,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R (R Z7289 u10 10) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3566⟩,⟨⟨Z1019,Z6000,Z1019,Z1019⟩,⟨Z1968,Z6950,Z1968,Z1968⟩,⟨Z2807,(R Z7503 u85 85),Z2807,Z2807⟩,Z3825⟩,⟨⟨(R u96 Z1245 96),(R Z6328 u13 13),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,(R Z7083 u85 85),Z2136,Z2136⟩,⟨Z3080,(R Z7648 u85 85),Z3080,Z3080⟩,Z5137⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5334,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6424 u41 41),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2206,(R Z7114 u85 85),Z2206,Z2206⟩,⟨Z3121,(R Z7684 u85 85),Z3121,Z3121⟩⟩,⟨⟨(R Z347 u67 67),Z5534,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1603 96),(R Z6724 u41 41),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),(R (R Z7223 u10 10) u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5760,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1847,(R Z6868 u41 41),Z1847,Z1847⟩,⟨(R u115 (R u113 Z2612 113) 115),(R Z7422 u13 13),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3656⟩,⟨⟨(R u54 Z1102 54),(R (R Z6102 u10 10) u74 74),(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z2004,(R Z6994 u41 41),Z2004,Z2004⟩,⟨(R u49 Z2904 49),Z7544,(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5393,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1430 32),(R Z6492 u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,(R Z7145 u41 41),Z2242,Z2242⟩,⟨Z3191,Z7775,Z3191,Z3191⟩⟩,⟨⟨Z403,Z5565,Z403,Z403⟩,⟨(R u96 Z1652 96),(R (R Z6755 u10 10) u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),(R (R Z7251 u10 10) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3462⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5832,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1873,Z6898,Z1873,Z1873⟩,⟨(R u115 Z2659 115),(R Z7457 u13 13),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3735⟩,⟨⟨Z1160,Z6146,Z1160,Z1160⟩,⟨Z2028,Z7023,Z2028,Z2028⟩,⟨(R Z2995 u121 121),(R Z7572 u85 85),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z3886⟩⟩,⟨⟨⟨Z277,Z5435,Z277,Z277⟩,⟨(R Z1516 u85 85),Z6588,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2280 112),Z7170,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3252,Z7813,Z3252,Z3252⟩⟩,⟨⟨(R u75 Z599 75),Z5655,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1756,(R Z6792 u13 13),Z1756,Z1756⟩,⟨(R u112 Z2435 112),(R (R Z7270 u10 10) u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3506⟩,⟨⟨Z993,Z5960,Z993,Z993⟩,⟨Z1931,(R Z6933 u13 13),Z1931,Z1931⟩,⟨(R u54 Z2750 54),(R Z7487 u13 13),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3774⟩,⟨⟨Z1199,(R (R (R Z6206 u10 10) u41 41) u74 74),Z1199,Z1199⟩,⟨(R u112 Z2065 112),(R (R Z7052 u10 10) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3031,Z7611,Z3031,Z3031⟩,Z4903⟩⟩,⟨⟨⟨Z300,Z5476,Z300,Z300⟩,⟨(R u96 Z1558 96),(R Z6648 u41 41),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2334,(R (R (R Z7203 u10 10) u74 74) u85 85),Z2334,Z2334⟩,Z3328⟩,⟨⟨Z706,Z5723,Z706,Z706⟩,⟨(R u115 Z1808 115),(R Z6825 u85 85),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u112 Z2477 112),(R Z7398 u13 13),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3616⟩,⟨⟨Z1029,Z6020,Z1029,Z1029⟩,⟨(R Z1974 u118 118),Z6956,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2813 u51 51),Z7522,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3829⟩,⟨⟨(R u25 (R u9 Z1260 9) 25),(R Z6348 u13 13),(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨(R (R Z2159 u10 10) u41 41),(R Z7088 u41 41),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3101,(R (R Z7653 u41 41) u85 85),Z3101,Z3101⟩,Z5189⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),Z5217,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u25 (R u9 Z1273 9) 25),Z6363,(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨Z2168,Z7094,Z2168,Z2168⟩,⟨Z3107,(R Z7663 u85 85),Z3107,Z3107⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5499,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1574 32),Z6672,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2340,(R (R Z7209 u10 10) u74 74),Z2340,Z2340⟩,Z3339⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5743,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1822,(R Z6841 u41 41),Z1822,Z1822⟩,⟨(R u112 Z2482 112),(R Z7407 u13 13),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3632⟩,⟨⟨Z1040,(R Z6044 u13 13),Z1040,Z1040⟩,⟨Z1980,Z6965,Z1980,Z1980⟩,⟨Z2833,Z7530,Z2833,Z2833⟩,Z3847⟩⟩,⟨⟨⟨Z182,Z5353,Z182,Z182⟩,⟨(R u25 Z1375 25),Z6448,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u75 Z2219 75),Z7129,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3131,Z7737,Z3131,Z3131⟩⟩,⟨⟨Z353,Z5541,Z353,Z353⟩,⟨(R u32 Z1638 32),(R Z6736 u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z7229 u10 10) u74 74) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5784,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1857,(R (R Z6884 u10 10) u74 74),Z1857,Z1857⟩,⟨(R u115 (R u113 Z2617 113) 115),(R (R Z7430 u13 13) u85 85),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3668⟩,⟨⟨Z1138,(R Z6122 u85 85),Z1138,Z1138⟩,⟨Z2014,Z7005,Z2014,Z2014⟩,⟨Z2959,Z7553,Z2959,Z2959⟩,Z3872⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5417,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1450 96),(R Z6542 u41 41),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),Z7151,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3208 u118 118),Z7783,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u75 Z548 75),Z5580,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1657 96),(R (R Z6761 u10 10) u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),(R (R Z7257 u10 10) u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3488⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5849,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1901,(R (R (R Z6905 u10 10) u74 74) u85 85),Z1901,Z1901⟩,⟨(R u54 (R u49 Z2687 49) 54),(R (R Z7468 u13 13) u41 41),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3759⟩,⟨⟨Z1167,Z6164,Z1167,Z1167⟩,⟨(R u48 Z2038 48),(R (R Z7039 u10 10) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3005,Z7591,Z3005,Z3005⟩,Z4805⟩⟩,⟨⟨⟨Z288,Z5440,Z288,Z288⟩,⟨(R u32 Z1522 32),(R Z6604 u41 41),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,(R (R (R (R Z7190 u10 10) u13 13) u74 74) u85 85),Z2292,Z2292⟩,⟨Z3264,(R Z7822 u41 41),Z3264,Z3264⟩⟩,⟨⟨Z660,Z5671,Z660,Z660⟩,⟨(R (R Z1763 u97 97) u114 114),Z6804,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u48 Z2459 48),(R (R (R Z7276 u10 10) u41 41) u74 74),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3521⟩,⟨⟨Z1009,Z5980,Z1009,Z1009⟩,⟨Z1946,(R Z6940 u13 13),Z1946,Z1946⟩,⟨(R u54 (R Z2759 u50 50) 54),Z7493,(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3800⟩,⟨⟨(R u32 Z1219 32),(R (R Z6228 u10 10) u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),(R Z7073 u13 13),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3054,Z7619,Z3054,Z3054⟩,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5309,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u25 Z1316 25),Z6388,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2183,Z7101,Z2183,Z2183⟩,⟨Z3113,(R (R Z7669 u41 41) u85 85),Z3113,Z3113⟩⟩,⟨⟨Z330,Z5521,Z330,Z330⟩,⟨(R u32 Z1578 32),Z6708,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2344,(R (R Z7214 u10 10) u74 74),Z2344,Z2344⟩,Z3372⟩,⟨⟨Z765,Z5748,Z765,Z765⟩,⟨Z1834,(R Z6849 u41 41),Z1834,Z1834⟩,⟨(R u112 Z2487 112),(R Z7413 u13 13),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3641⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6056 u85 85),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1991,Z6970,Z1991,Z1991⟩,⟨Z2865,Z7535,Z2865,Z2865⟩,Z3855⟩⟩,⟨⟨⟨Z186,Z5369,Z186,Z186⟩,⟨(R Z1408 u89 89),(R Z6464 u85 85),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2227,Z7134,Z2227,Z2227⟩,⟨(R Z3154 u121 121),(R Z7748 u41 41),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z380,Z5551,Z380,Z380⟩,⟨(R u96 Z1645 96),(R Z6741 u41 41),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7234 u10 10) u74 74) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3451⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5788,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1865,(R Z6889 u85 85),Z1865,Z1865⟩,⟨Z2646,(R (R Z7446 u13 13) u41 41),Z2646,Z2646⟩,Z3684⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6137,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2019,Z7013,Z2019,Z2019⟩,⟨(R Z2968 u50 50),Z7563,(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z3878⟩⟩,⟨⟨⟨Z262,Z5427,Z262,Z262⟩,⟨(R u96 Z1458 96),Z6560,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R Z7156 u41 41),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3223,Z7796,Z3223,Z3223⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5585,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6780 u13 13),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R (R Z7262 u10 10) u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3495⟩,⟨⟨(R u115 Z969 115),Z5865,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R (R Z6910 u10 10) u41 41) u74 74),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u49 Z2694 49),(R Z7475 u13 13),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3763⟩,⟨⟨Z1191,(R (R (R Z6176 u10 10) u13 13) u74 74),Z1191,Z1191⟩,⟨(R u48 Z2045 48),(R (R Z7044 u10 10) u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3012,Z7599,Z3012,Z3012⟩,Z4816⟩⟩,⟨⟨⟨Z293,Z5453,Z293,Z293⟩,⟨(R u32 Z1535 32),Z6624,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2319 u13 13),(R (R (R (R Z7195 u10 10) u13 13) u41 41) u74 74),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7831 u41 41),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z667 u73 73),Z5706,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6810,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2465 48),(R (R Z7282 u10 10) u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3559⟩,⟨⟨Z1016,Z5994,Z1016,Z1016⟩,⟨Z1957,(R Z6945 u13 13),Z1957,Z1957⟩,⟨Z2795,Z7499,Z2795,Z2795⟩,Z3821⟩,⟨⟨(R u96 Z1241 96),(R Z6316 u13 13),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7080 u13 13),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3073,Z7632,Z3073,Z3073⟩,Z5089⟩⟩⟩,⟨⟨⟨⟨Z159,Z5329,Z159,Z159⟩,⟨(R (R Z1354 u74 74) u89 89),Z6416,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2188 u74 74),(R Z7109 u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3118,(R Z7674 u85 85),Z3118,Z3118⟩⟩,⟨⟨Z340,Z5529,Z340,Z340⟩,⟨(R u96 Z1600 96),Z6718,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),(R (R Z7219 u10 10) u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3384⟩,⟨⟨Z774,Z5753,Z774,Z774⟩,⟨Z1844,Z6860,Z1844,Z1844⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z7419 u13 13),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3649⟩,⟨⟨Z1098,Z6086,Z1098,Z1098⟩,⟨Z1998,(R (R Z6975 u41 41) u85 85),Z1998,Z1998⟩,⟨(R u49 Z2895 49),(R Z7539 u41 41),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3861⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5374,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1424 32),(R Z6472 u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u75 Z2231 75),Z7139,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3158,Z7768,Z3158,Z3158⟩⟩,⟨⟨Z386,Z5562,Z386,Z386⟩,⟨(R u96 Z1649 96),(R (R Z6751 u10 10) u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),(R (R Z7248 u10 10) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3456⟩,⟨⟨Z926,Z5813,Z926,Z926⟩,⟨Z1869,(R Z6894 u41 41),Z1869,Z1869⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7452 u13 13),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3719⟩,⟨⟨Z1149,(R Z6141 u41 41),Z1149,Z1149⟩,⟨Z2025,(R Z7019 u41 41),Z2025,Z2025⟩,⟨Z2991,(R Z7569 u85 85),Z2991,Z2991⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5432,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1508,Z6572,Z1508,Z1508⟩,⟨(R u112 Z2274 112),Z7162,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3235,Z7805,Z3235,Z3235⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5628,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1749,(R Z6787 u13 13),Z1749,Z1749⟩,⟨(R u112 Z2432 112),(R (R Z7266 u10 10) u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3501⟩,⟨⟨Z989,Z5871,Z989,Z989⟩,⟨(R u54 Z1927 54),(R (R Z6915 u10 10) u74 74),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 Z2736 54),(R Z7484 u13 13),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3769⟩,⟨⟨(R Z1196 u85 85),(R (R Z6198 u10 10) u74 74),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2058 112),(R (R Z7049 u10 10) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3021 u51 51),Z7606,(R Z3021 u51 51),(R Z3021 u51 51)⟩,Z4860⟩⟩,⟨⟨⟨Z297,Z5468,Z297,Z297⟩,⟨(R u96 Z1549 96),(R Z6639 u41 41),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2330,(R (R (R Z7200 u10 10) u13 13) u74 74),Z2330,Z2330⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7842,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5714,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1796,(R Z6819 u85 85),Z1796,Z1796⟩,⟨(R u112 Z2474 112),(R (R Z7290 u10 10) u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3613⟩,⟨⟨Z1023,Z6006,Z1023,Z1023⟩,⟨(R Z1971 u118 118),(R Z6952 u41 41),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2808 u51 51),(R Z7504 u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3826⟩,⟨⟨(R u96 Z1247 96),(R Z6336 u13 13),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2150,Z7085,Z2150,Z2150⟩,⟨Z3081,(R Z7650 u85 85),Z3081,Z3081⟩,Z5145⟩⟩⟩,⟨⟨⟨⟨Z178,Z5336,Z178,Z178⟩,⟨(R (R Z1358 u74 74) u89 89),Z6428,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R Z2212 u11 11) u41 41),(R Z7115 u85 85),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3124,(R Z7686 u85 85),Z3124,Z3124⟩⟩,⟨⟨(R Z348 u67 67),Z5537,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1604 96),Z6725,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),(R (R Z7224 u10 10) u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5764,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1848,Z6870,Z1848,Z1848⟩,⟨(R u115 (R u113 Z2613 113) 115),(R (R Z7424 u13 13) u85 85),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3660⟩,⟨⟨(R u54 Z1104 54),(R Z6112 u13 13),(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨Z2006,Z6995,Z2006,Z2006⟩,⟨(R u49 (R u25 Z2908 25) 49),Z7545,(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5394,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1431 32),Z6534,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),Z7146,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3194,(R Z7776 u41 41),Z3194,Z3194⟩⟩,⟨⟨Z404,Z5573,Z404,Z404⟩,⟨(R u96 Z1653 96),(R (R Z6756 u10 10) u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),(R (R Z7253 u10 10) u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3463⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5833,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6899,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u115 Z2664 115),(R Z7458 u13 13),(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3738⟩,⟨⟨Z1161,Z6148,Z1161,Z1161⟩,⟨Z2029,Z7031,Z2029,Z2029⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7574 u85 85),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4760⟩⟩,⟨⟨⟨Z283,Z5436,Z283,Z283⟩,⟨(R (R Z1517 u85 85) u89 89),Z6592,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),Z7171,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3258,Z7814,Z3258,Z3258⟩⟩,⟨⟨(R u75 Z600 75),Z5659,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6793,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2436 112),(R (R Z7271 u10 10) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3514⟩,⟨⟨Z997,(R (R Z5962 u10 10) u74 74),Z997,Z997⟩,⟨(R u54 Z1932 54),(R (R Z6934 u13 13) u85 85),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u54 Z2754 54),(R Z7488 u13 13),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3793⟩,⟨⟨(R Z1200 u85 85),(R (R (R Z6208 u10 10) u41 41) u74 74),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2067 112),(R Z7068 u13 13),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3044,(R Z7612 u41 41),Z3044,Z3044⟩,Z4910⟩⟩,⟨⟨⟨Z308,Z5480,Z308,Z308⟩,⟨(R u96 Z1559 96),(R Z6652 u41 41),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2335,(R (R Z7205 u10 10) u74 74),Z2335,Z2335⟩,Z3331⟩,⟨⟨(R Z720 u74 74),Z5727,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6826 u85 85),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2478 112),(R (R Z7399 u13 13) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3617⟩,⟨⟨Z1030,Z6024,Z1030,Z1030⟩,⟨(R Z1975 u118 118),Z6961,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u115 Z2818 115),(R Z7524 u41 41),(R u115 Z2818 115),(R u115 Z2818 115)⟩,Z3830⟩,⟨⟨(R u25 Z1261 25),Z6350,(R u25 Z1261 25),(R u25 Z1261 25)⟩,⟨(R Z2162 u10 10),Z7089,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3103,(R Z7654 u85 85),Z3103,Z3103⟩,Z5192⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27771 ok27771)
