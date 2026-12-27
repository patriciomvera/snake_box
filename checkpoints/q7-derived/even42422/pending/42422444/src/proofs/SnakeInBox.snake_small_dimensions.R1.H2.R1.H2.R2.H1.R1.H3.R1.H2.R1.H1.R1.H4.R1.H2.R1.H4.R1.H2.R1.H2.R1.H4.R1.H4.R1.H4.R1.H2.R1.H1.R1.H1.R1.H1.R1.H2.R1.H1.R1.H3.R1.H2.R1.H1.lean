import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s19774 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 878296495806578716) (lf 548875) (lf 548875)) (node (lf 11745419407) (lf 9371846801737359360040) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 134151425392676) (lf 64327135158341) (lf 64327135158341)) (lf 140204444672183)) (node (node (lf 1171471) (lf 1144030866671910996) (lf 1171471) (lf 1171471)) (node (lf 3825541145) (lf 9298140893534214635566) (lf 3825541145) (lf 3825541145)) (node (lf 67626072694811) (lf 9224317901636362715206) (lf 67626072694811) (lf 67626072694811)) (lf 1148555360443547838)) (node (node (lf 101715094462601) (lf 7895990173451506008088) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441185969646010416) (lf 7822338331533634011208) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 1777873) (lf 3424567)) (node (node (lf 1324087979945549858) (lf 7527082315773431414812) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 119310502125705) (lf 82472901722126) (lf 119310502125705) (lf 119310502125705)) (lf 131956697825452) (lf 3277173))) (node (node (node (lf 9597689991) (lf 963877533244899358) (lf 9597689991) (lf 9597689991)) (node (lf 11879702701) (lf 6862999537914772619308) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269854716100) (lf 108862791794726) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 136905775456441)) (node (node (lf 927828394321764486) (lf 9150512881256066826256) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 138001394393243) (lf 7527172400960118521908) (lf 138001394393243) (lf 138001394393243)) (lf 8389369947) (lf 3293449)) (node (node (lf 120407194837147) (lf 7600878297068635340824) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412161093) (lf 9371927890719907987540) (lf 46734412161093) (lf 46734412161093)) (lf 2007269) (lf 3162439)) (node (node (lf 101716168335525) (lf 7896161312436369653788) (lf 101716168335525) (lf 101716168335525)) (node (lf 14832738501) (lf 108861718052886) (lf 14832738501) (lf 14832738501)) (lf 1657386792259289136) (lf 3441021))) (node (node (node (lf 1188989886728896521) (lf 981891932693938220) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7852171301) (lf 8043681230626878980140) (lf 7852171301) (lf 7852171301)) (node (lf 122609976631495) (lf 1622086) (lf 122609976631495) (lf 122609976631495)) (lf 140204713140467)) (node (node (lf 14161240211) (lf 6420178589958019465240) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 9371873829932193398836) (lf 12685107381) (lf 12685107381)) (lf 14832738461) (lf 3277079)) (node (node (lf 120958896808090) (lf 9371864807339775852568) (lf 120958896808090) (lf 120958896808090)) (node (lf 47834058006599) (lf 7231871349203642138632) (lf 47834058006599) (lf 47834058006599)) (lf 1908841) (lf 3293523)) (node (node (lf 1417261) (lf 9150512888952648220702) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 90170288537626) (lf 1712209) (lf 1712209)) (lf 66528305913909) (lf 918813493921603600))) (node (node (node (lf 42334217674763) (lf 963877534855512118) (lf 42334217674763) (lf 42334217674763)) (node (lf 93696104730989123407757334) (lf 7600869301964008489006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 108864805060676) (lf 5973401685) (lf 5973401685)) (lf 139105067245789)) (node (node (lf 1252047979033116695) (lf 6641602569237720039448) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341879) (lf 7822338321638029361206) (lf 8523341879) (lf 8523341879)) (lf 14967070879) (lf 3309861)) (node (node (lf 999903581552459918) (lf 6641584557038233780252) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120453701) (lf 135249057988616) (lf 44535120453701) (lf 44535120453701)) (lf 9150666052579048063176) (lf 3195235)) (node (node (lf 11879686285) (lf 7527082322370501181480) (lf 11879686285) (lf 11879686285)) (node (lf 14027399313) (lf 107763145932836) (lf 14027399313) (lf 14027399313)) (lf 9298276040563618513076) (lf 819738699561877528)))) (node (node (node (node (lf 1597573) (lf 927848736091652124) (lf 1597573) (lf 1597573)) (node (lf 1433743) (lf 8043699242826365239336) (lf 1433743) (lf 1433743)) (node (lf 102762974726248130400632900) (lf 9076743930354720194596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9372063017957968363702)) (node (node (lf 43433863553039) (lf 1117012562409111619) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622839) (lf 7600878312461798129716) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356819) (lf 135254024044626) (lf 138003676356819) (lf 138003676356819)) (lf 3219847)) (node (node (lf 118759605084310) (lf 6715425574329711493144) (lf 118759605084310) (lf 118759605084310)) (node (lf 1548473) (lf 9371900862525073948744) (lf 1548473) (lf 1548473)) (lf 194620672196642) (lf 3375425)) (node (node (lf 100616656707719) (lf 8043591149838238384156) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906121) (lf 115458251046926) (lf 128107668906121) (lf 128107668906121)) (lf 16175128783) (lf 3277175))) (node (node (node (lf 10134610055) (lf 878301994170105896) (lf 10134610055) (lf 10134610055)) (node (lf 11879686313) (lf 7822230229749414133804) (lf 11879686313) (lf 11879686313)) (node (lf 65426781003847) (lf 134151559610406) (lf 65426781003847) (lf 65426781003847)) (lf 1121531563521933528)) (node (node (lf 10035389090457605750796) (lf 6346382606463792283672) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16845856923) (lf 8043681235024925491252) (lf 16845856923) (lf 16845856923)) (lf 6241820701) (lf 3244301)) (node (node (lf 120409073901723) (lf 9371765728147973521432) (lf 120409073901723) (lf 120409073901723)) (node (lf 117111747322053) (lf 76974940848136) (lf 117111747322053) (lf 117111747322053)) (lf 16443547813) (lf 3424585)) (node (node (lf 128104984289417) (lf 7822194193255813709854) (lf 128104984289417) (lf 128104984289417)) (node (lf 990906280989720716) (lf 134150485868566) (lf 990906280989720716) (lf 990906280989720716)) (lf 16175145169) (lf 3359103))) (node (node (node (lf 6198790635083801870468) (lf 981891932828155950) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103366442524836) (lf 9371864818334892130348) (lf 103366442524836) (lf 103366442524836)) (node (lf 118211661586583) (lf 135253218738246) (lf 118211661586583) (lf 118211661586583)) (lf 140204578857147)) (node (node (lf 5704687641) (lf 7895918115857467949080) (lf 5704687641) (lf 5704687641)) (node (lf 12685058221) (lf 9298113875234985246772) (lf 12685058221) (lf 12685058221)) (lf 6376087631) (lf 3424537)) (node (node (lf 17044242358287) (lf 9371873814539030609944) (lf 17044242358287) (lf 17044242358287)) (node (lf 118211393167559) (lf 1114120) (lf 118211393167559) (lf 118211393167559)) (lf 1621361844068098120) (lf 3424599)) (node (node (lf 11068316686594672459788) (lf 7527046293573482151976) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965261) (lf 134150754304026) (lf 7583965261) (lf 7583965261)) (lf 1675405039931916340) (lf 981863889644314640))) (node (node (node (lf 42334217805837) (lf 963880284506996808) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505322663) (lf 9297969756748374245422) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 127556503011396) (lf 5973286937) (lf 5973286937)) (lf 2089087)) (node (node (lf 118208171532435) (lf 7600833261072361553944) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819325111) (lf 9298140897932261146678) (lf 12819325111) (lf 12819325111)) (lf 17114587343) (lf 3260711)) (node (node (lf 1351717) (lf 6715389547731715719196) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 8560027917512914272268) (lf 57729259986953) (lf 57729259986953)) (lf 9150666052579047833768) (lf 3178857)) (node (node (lf 12684992653) (lf 8043591156435308150824) (lf 12684992653) (lf 12684992653)) (node (lf 1522263958689046594) (lf 127554355527716) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 9298276040562678857908) (lf 918841536568459288)))) (node (node (node (node (lf 106662426886276) (lf 1135014318951071772) (lf 106662426886276) (lf 106662426886276)) (node (lf 3288719405) (lf 7896161319033439420456) (lf 3288719405) (lf 3288719405)) (node (lf 134704470319301) (lf 115459861659686) (lf 134704470319301) (lf 134704470319301)) (lf 66528440393833)) (node (node (lf 43433863667727) (lf 6641512492847125954576) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416524441) (lf 9371765743541136310324) (lf 12416524441) (lf 12416524441)) (node (lf 999920078253867162) (lf 135256305746036) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326211)) (node (node (lf 50029859676187) (lf 7600869289869380583448) (lf 50029859676187) (lf 50029859676187)) (node (lf 1597507) (lf 9371900864724097204300) (lf 1597507) (lf 1597507)) (lf 1990887) (lf 3506497)) (node (node (lf 1384489) (lf 7822239228152575868956) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443753096) (lf 134149948997646) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16174932143) (lf 3449251))) (node (node (node (lf 13355901063) (lf 981891932425502760) (lf 13355901063) (lf 13355901063)) (node (lf 16174686377) (lf 9371756731943835041836) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215151174) (lf 9003056034351061729318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1121530463204868280)) (node (node (lf 97316510998665) (lf 6862891440528599253016) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094124077) (lf 7822338320538517733428) (lf 4094124077) (lf 4094124077)) (lf 14832853205) (lf 3490065)) (node (node (lf 981886983818403986) (lf 7600959361861928157208) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111478853765) (lf 90169080578056) (lf 117111478853765) (lf 117111478853765)) (lf 15638257863) (lf 3457357)) (node (node (lf 8560118005452542083208) (lf 7527082316872943042590) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1504253957957607494) (lf 108861718052886) (lf 1504253957957607494) (lf 1504253957957607494)) (lf 16443662547) (lf 3506559))) (node (node (node (lf 7379454317793767399558) (lf 918841538447507508) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 134153036538020) (lf 9298113870836938735660) (lf 134153036538020) (lf 134153036538020)) (node (lf 135804653068439) (lf 2015350) (lf 135804653068439) (lf 135804653068439)) (lf 1135045111048782010)) (node (node (lf 151738242203676) (lf 6641584554839210524696) (lf 151738242203676) (lf 151738242203676)) (node (lf 16980091053) (lf 9371909858729212428340) (lf 16980091053) (lf 16980091053)) (lf 8523604055) (lf 3391773)) (node (node (lf 87421577519247) (lf 9371900836136794882072) (lf 87421577519247) (lf 87421577519247)) (node (lf 118210990497927) (lf 137448081276936) (lf 118210990497927) (lf 118210990497927)) (lf 13282196226605859799080) (lf 3318163)) (node (node (lf 12684992677) (lf 6715398561528040243240) (lf 12684992677) (lf 12684992677)) (node (lf 14027448525) (lf 115459056353306) (lf 14027448525) (lf 14027448525)) (lf 139104664576213) (lf 702645109250031640))) (node (node (node (lf 95117487743109) (lf 963882483530252364) (lf 95117487743109) (lf 95117487743109)) (node (lf 1107989974287310998) (lf 7600959373956556062766) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564384921) (lf 9224480030123436720196) (lf 14564384921) (lf 14564384921)) (lf 1720444884563509310)) (node (node (lf 7895918115861830975622) (lf 9371720692151699734552) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819292335) (lf 9371864826031473524794) (lf 12819292335) (lf 12819292335)) (lf 778333) (lf 3391789)) (node (node (lf 1315079681447600162) (lf 7895981168451274506268) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 99135164195684672269221896) (lf 107761535320076) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16175112397) (lf 3342697)) (node (node (lf 1360121175547961382) (lf 7527091329569755938856) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 118211795902611) (lf 107763145932836) (lf 118211795902611) (lf 118211795902611)) (lf 69826975031351) (lf 981868287690825752)))) (node (node (node (node (lf 11074117765) (lf 918841536971112478) (lf 11074117765) (lf 11074117765)) (node (lf 3288702993) (lf 9371909852132142661672) (lf 3288702993) (lf 3288702993)) (node (lf 990910679573217476) (lf 7305793449980110340134) (lf 990910679573217476) (lf 990910679573217476)) (lf 136905775554793)) (node (node (lf 113810124972175) (lf 8043483056850111528976) (lf 113810124972175) (lf 113810124972175)) (node (lf 1531963) (lf 7896044232040197341236) (lf 1531963) (lf 1531963)) (lf 1126021967331868826) (lf 3547567)) (node (node (lf 50031738740763) (lf 9297969744653746339864) (lf 50031738740763) (lf 50031738740763)) (node (lf 1614019) (lf 8043744303011894837332) (lf 1614019) (lf 1614019)) (lf 1908965) (lf 3195205)) (node (node (lf 57727112241161) (lf 7896125283639350624284) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495245659191222284) (lf 90170020102166) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 139654084542638) (lf 3342715))) (node (node (node (lf 22541666230281) (lf 878300894926897196) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825639461) (lf 7822257251347178405932) (lf 3825639461) (lf 3825639461)) (node (lf 119311441748119) (lf 115461874925636) (lf 119311441748119) (lf 119311441748119)) (lf 68727732002907)) (node (node (lf 936845489248256136) (lf 7895909108658213191704) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8389107765) (lf 9371864822732938641460) (lf 8389107765) (lf 8389107765)) (lf 14832804045) (lf 3293461)) (node (node (lf 10478164998020038606860) (lf 9371846792941266337816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412634141899923931268) (lf 7748371176069194350600) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1892519) (lf 3162451)) (node (node (lf 12483674284) (lf 9371756724247253647390) (lf 12483674284) (lf 12483674284)) (node (lf 14966972615) (lf 134150485868566) (lf 14966972615) (lf 14966972615)) (lf 1126035163149394130) (lf 702640711203520528))) (node (node (node (lf 1812062219) (lf 1116991671687995444) (lf 1812062219) (lf 1812062219)) (node (lf 65424767508519) (lf 9371927868729675431980) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 135254024044626) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088513050675216444)) (node (node (lf 47832447000599) (lf 7822176175558769311768) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 7379535399074901999670) (lf 4228341815) (lf 4228341815)) (lf 8523603999) (lf 3522847)) (node (node (lf 122606218043535) (lf 9298140881439586730008) (lf 122606218043535) (lf 122606218043535)) (node (lf 8486430125394151096454) (lf 8560181037701221892104) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835899561) (lf 3490145)) (node (node (lf 1548461) (lf 7822203205952626606120) (lf 1548461) (lf 1548461)) (node (lf 14027432137) (lf 91270471270436) (lf 14027432137) (lf 14027432137)) (lf 136905641074869) (lf 774702703288090648))) (node (node (node (lf 774704907479523460) (lf 1117005965339246659) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825655861) (lf 7896161322331974303790) (lf 3825655861) (lf 3825655861)) (node (lf 16711885001) (lf 135253218738246) (lf 16711885001) (lf 16711885001)) (lf 140204578693311)) (node (node (lf 7896026205551422750854) (lf 7379481339386699038744) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325167) (lf 9298113878533520130106) (lf 17114325167) (lf 17114325167)) (lf 1827033) (lf 3359023)) (node (node (lf 1026919682631049348) (lf 7822203199355556839452) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595147973) (lf 134149814779916) (lf 128106595147973) (lf 128106595147973)) (lf 16174915757) (lf 3441009)) (node (node (lf 11879702671) (lf 7527172394363048755240) (lf 11879702671) (lf 11879702671)) (node (lf 8929188018558074372242) (lf 108862657576996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204444672243) (lf 1135014318682636312))))) (node (node (node (node (node (lf 141841429446666) (lf 783712101566103580) (lf 141841429446666) (lf 141841429446666)) (node (lf 1433767) (lf 7600977385056530694184) (lf 1433767) (lf 1433767)) (node (lf 5704933445) (lf 135250937036836) (lf 5704933445) (lf 5704933445)) (lf 140204310421687)) (node (node (lf 43431850270731) (lf 981902379597906006) (lf 43431850270731) (lf 43431850270731)) (node (lf 12416639157) (lf 6863008549512073887796) (lf 12416639157) (lf 12416639157)) (node (lf 12765570287955625000986) (lf 9224471024023693590598) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3162371)) (node (node (lf 119307280507017) (lf 8043564126041450856472) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 9371864833728054919240) (lf 1564861) (lf 1564861)) (lf 122060556402896) (lf 3522871)) (node (node (lf 1324087980348203042) (lf 7600869292068403839004) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 128106595147913) (lf 90169483231246) (lf 128106595147913) (lf 128106595147913)) (lf 138554572898476) (lf 3309941))) (node (node (node (lf 10134560903) (lf 1116979577060089886) (lf 10134560903) (lf 10134560903)) (node (lf 11879702697) (lf 7379508371979579588652) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 9002902911963730853926) (lf 1761367) (lf 1761367)) (lf 136905775325369)) (node (node (lf 927837190414786694) (lf 7896161305839299887120) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819325083) (lf 7600959377255090946100) (lf 12819325083) (lf 12819325083)) (lf 6241869853) (lf 3326217)) (node (node (lf 102814874558611) (lf 7822239225953552613400) (lf 102814874558611) (lf 102814874558611)) (node (lf 1459208065542299714) (lf 9372081013107238862932) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 1876165) (lf 3211591)) (node (node (lf 92919941079177) (lf 8043735265026314502172) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793800333) (lf 1228822) (lf 121509793800333) (lf 121509793800333)) (lf 1974505) (lf 3473789))) (node (node (node (lf 1188989886728962057) (lf 810743594935025710) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11363716799950966136868) (lf 9371846803936382615596) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804653068499) (lf 115462009143366) (lf 135804653068499) (lf 135804653068499)) (lf 139105067229403)) (node (node (lf 115459056910483) (lf 6641539518842936737816) (lf 115459056910483) (lf 115459056910483)) (node (lf 12685107373) (lf 7896161325630509187124) (lf 12685107373) (lf 12685107373)) (lf 16980353181) (lf 3293463)) (node (node (lf 990895282651873420) (lf 7822347312344609701912) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1468216364308684866) (lf 7305658325498614562824) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 66528037642313) (lf 3342675)) (node (node (lf 26941055082509) (lf 7896161313535881281566) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465229) (lf 1261594) (lf 5436465229) (lf 5436465229)) (lf 68727329169461) (lf 918841536031588368))) (node (node (node (lf 24740957921293) (lf 981891933365026870) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107859607) (lf 7822230230848925761582) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401625) (lf 8560181070686570725444) (lf 5973401625) (lf 5973401625)) (lf 16980549853)) (node (node (lf 100615985504407) (lf 6862963498122637312024) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243487) (lf 7896161326730020814902) (lf 4228243487) (lf 4228243487)) (lf 14967038159) (lf 3326245)) (node (node (lf 999903581552427150) (lf 7527028272577902870556) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 57729259987013) (lf 78074720927756) (lf 57729259987013) (lf 57729259987013)) (lf 9150666052579048063144) (lf 3260771)) (node (node (lf 103915460010125) (lf 7600869298665473605672) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948497) (lf 108862657576996) (lf 16174948497) (lf 16174948497)) (lf 9298276040563618382004) (lf 900803493190197272)))) (node (node (node (node (lf 1204359) (lf 954870333855924252) (lf 1204359) (lf 1204359)) (node (lf 12819226791) (lf 9371864816135868874792) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 107763280150566) (lf 119311307530437) (lf 119311307530437)) (lf 9150697582724241866934)) (node (node (lf 25840603750411) (lf 1144050653250650179) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416622761) (lf 7822239241346715402292) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 137453047332946) (lf 122610245066907) (lf 122610245066907)) (lf 3260675)) (node (node (lf 118759605084296) (lf 6862999526919656341528) (lf 118759605084296) (lf 118759605084296)) (node (lf 1548465) (lf 7896161338824648720460) (lf 1548465) (lf 1548465)) (lf 1892581) (lf 3408193)) (node (node (lf 1035923583082487942) (lf 9297969746852769595420) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8560262142083443769540) (lf 134149948997646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16175128751) (lf 3309943))) (node (node (node (lf 11208351879) (lf 900827139132686376) (lf 11208351879) (lf 11208351879)) (node (lf 11879686289) (lf 7896017206044386557996) (lf 11879686289) (lf 11879686289)) (node (lf 47834326425623) (lf 135251071254566) (lf 47834326425623) (lf 47834326425623)) (lf 1121531563521933496)) (node (node (lf 10035389090457605750792) (lf 6420169582758764707864) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1126004373065261210) (lf 9298059832039456702516) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8389369933) (lf 3211535)) (node (node (lf 837756402579759250) (lf 7822257240352062128152) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 125907840344261) (lf 76974940848136) (lf 125907840344261) (lf 125907840344261)) (lf 15369543845) (lf 3457353)) (node (node (lf 128105521160329) (lf 7822203200455068467230) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 135249997512726) (lf 1695823) (lf 1695823)) (lf 16175145137) (lf 3383707))) (node (node (node (lf 7379382255801213173892) (lf 1116988373153112110) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1098981675520925860) (lf 7822347323339725979692) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804116164759) (lf 1720402) (lf 135804116164759) (lf 135804116164759)) (lf 140204578660539)) (node (node (lf 5704687645) (lf 9297870665461944008728) (lf 5704687645) (lf 5704687645)) (node (lf 12685058205) (lf 9371900851529957670964) (lf 12685058205) (lf 12685058205)) (lf 8523604059) (lf 3522841)) (node (node (lf 10551960965571011592206) (lf 7896161310237346398232) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 127007486189767) (lf 115457848393736) (lf 127007486189767) (lf 127007486189767)) (lf 1621361844068098088) (lf 3359067)) (node (node (lf 11879686309) (lf 7600833269868454576168) (lf 11879686309) (lf 11879686309)) (node (lf 7583965257) (lf 137449289236506) (lf 7583965257) (lf 7583965257)) (lf 1675407238955171892) (lf 1080943082922860560))) (node (node (node (lf 9887797112474236461066) (lf 981894683016511560) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 135801968320663) (lf 9371756733043346669614) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 134153572876356) (lf 14564384981) (lf 14564384981)) (lf 1720444884832141374)) (node (node (lf 118208171532423) (lf 7822194189957278826520) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819325103) (lf 7822320309438543102010) (lf 12819325103) (lf 12819325103)) (lf 14966972575) (lf 3309863)) (node (node (lf 29140078370853) (lf 7379472334386467536924) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 91268860657676) (lf 57729796874309) (lf 57729796874309)) (lf 9150666052578913616040) (lf 3211625)) (node (node (lf 1433647) (lf 9371756729744811786280) (lf 1433647) (lf 1433647)) (node (lf 1522266157712302146) (lf 134151425392676) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 2023543) (lf 927825091357073432)))) (node (node (node (node (lf 9463472261) (lf 878300893987373086) (lf 9463472261) (lf 9463472261)) (node (lf 3288719401) (lf 8043735271623384268840) (lf 3288719401) (lf 3288719401)) (node (lf 134704738771141) (lf 127554489745446) (lf 134704738771141) (lf 134704738771141)) (lf 66528306077785)) (node (node (lf 9961593097067841052682) (lf 7379382255796850196496) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16711622825) (lf 7379535397975390371892) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 137455329034356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935)) (node (node (lf 50029725442059) (lf 7822230218754297856024) (lf 50029725442059) (lf 50029725442059)) (node (lf 565315) (lf 9298140910026889052236) (lf 565315) (lf 565315)) (lf 1892547) (lf 3522881)) (node (node (lf 31338833174565) (lf 7822257242551085383708) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 135249460641806) (lf 1679437) (lf 1679437)) (lf 139654084739278) (lf 3187075))) (node (node (node (lf 13356032135) (lf 1116985074618007587) (lf 13356032135) (lf 13356032135)) (node (lf 16174686353) (lf 7379517379178834346028) (lf 16174686353) (lf 16174686353)) (node (lf 103366625961301253300994070) (lf 9076897053841562697766) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2056315)) (node (node (lf 114908697043081) (lf 7379400274593406222360) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107771) (lf 7896125296833490157620) (lf 8389107771) (lf 8389107771)) (lf 14832853197) (lf 3522833)) (node (node (lf 981886983952621714) (lf 7822320290746845429784) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 117111747289221) (lf 7231862342004387381256) (lf 117111747289221) (lf 117111747289221)) (lf 15638257831) (lf 3490125)) (node (node (lf 8560118009301034123400) (lf 7822230222052832739358) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12322848423588720590862) (lf 9076689879462610255894) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 16846348531) (lf 3539327))) (node (node (node (lf 7379454317793767399556) (lf 954870335466537012) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1098981675520925860) (lf 9371900847131911159852) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804116066455) (lf 2048122) (lf 135804116066455) (lf 135804116066455)) (lf 1144052310303523002)) (node (node (lf 1237015) (lf 7379454317788934766616) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 9298140896832749518900) (lf 16980091037) (lf 16980091037)) (lf 6376054815) (lf 3473693)) (node (node (lf 122606218076311) (lf 8043744270026546003992) (lf 122606218076311) (lf 122606218076311)) (node (lf 127008023109831) (lf 107761266884616) (lf 127008023109831) (lf 127008023109831)) (lf 136905372803303) (lf 3375457)) (node (node (lf 11611185293) (lf 7379481348182792060968) (lf 11611185293) (lf 11611185293)) (node (lf 14027448521) (lf 127553684439066) (lf 14027448521) (lf 14027448521)) (lf 139104933028053) (lf 711652308504789016))) (node (node (node (lf 95118293082253) (lf 1117004865827602499) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107986675685179542) (lf 7822320302841473335342) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564368585) (lf 115462009143366) (lf 14564368585) (lf 14564368585)) (lf 17114816759)) (node (node (lf 7896026205551489900690) (lf 6641611576436974796824) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12819292319) (lf 7822347331036307374138) (lf 12819292319) (lf 12819292319)) (lf 778321) (lf 3457325)) (node (node (lf 1026919682631073957) (lf 9371720694350722990108) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99135754527527676485861384) (lf 108861046964236) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16175112365) (lf 3457387)) (node (node (lf 1360121175547961358) (lf 7822239234749645635624) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 133605361361107) (lf 7748515306650433257508) (lf 133605361361107) (lf 133605361361107)) (lf 1684415537923154006) (lf 1080947480969371672)))) (node (node (node (node (lf 13221601413) (lf 954849988058832926) (lf 13221601413) (lf 13221601413)) (node (lf 7583703085) (lf 6641611587432091074604) (lf 7583703085) (lf 7583703085)) (node (lf 1098999269854716114) (lf 107763280150566) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 136905775554777)) (node (node (lf 96217938911367) (lf 7379508356586416799760) (lf 96217938911367) (lf 96217938911367)) (node (lf 11585104751533025091610) (lf 8043618184630142189620) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1810525) (lf 3178761)) (node (node (lf 10404369013426366930954) (lf 9371756720948718764056) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1630403) (lf 9298122900026426048596) (lf 1630403) (lf 1630403)) (lf 16443580645) (lf 3260741)) (node (node (lf 57727112224777) (lf 8043699236229295472668) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052440094493409292) (lf 7748371183765775745046) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 139653413453998) (lf 3375485))) (node (node (node (lf 40134926016521) (lf 900827139401121836) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325255864357) (lf 9297996777246626889772) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 127556503011396) (lf 135804250415303) (lf 135804250415303)) (lf 68727731871803)) (node (node (lf 936845489248239752) (lf 8043483061248158040088) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4094009373) (lf 7822347327737772490804) (lf 4094009373) (lf 4094009373)) (lf 16980353237) (lf 3326229)) (node (node (lf 103914386186381) (lf 7822338305145354944536) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412670170696942895236) (lf 8560027915313891016712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781959) (lf 3195219)) (node (node (lf 1425580) (lf 7822239229252087496734) (lf 1425580) (lf 1425580)) (node (lf 122609439662223) (lf 135249997512726) (lf 122609439662223) (lf 122609439662223)) (lf 2007157) (lf 711647910458277904))) (node (node (node (lf 1155085) (lf 1116999922052169780) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 6862999539014284247086) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 134155988795496) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1711436586065559612)) (node (node (lf 47832447049751) (lf 7895963151853741735960) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 7822257256844736544822) (lf 4228341807) (lf 4228341807)) (lf 14967070935) (lf 3178789)) (node (node (lf 855771350710796430) (lf 9371927857734559154200) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466154191170060422) (lf 115457848393736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136905372803273) (lf 3514795)) (node (node (lf 1417357) (lf 7895990182247599030312) (lf 1417357) (lf 1417357)) (node (lf 16174948557) (lf 7231871364596804927524) (lf 16174948557) (lf 16174948557)) (lf 139104664461525) (lf 783709902542848024))) (node (node (node (lf 918820095555379332) (lf 963886881576763476) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3825655833) (lf 8043735274921919152174) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 137452242026566) (lf 16711884953) (lf 16711884953)) (lf 17114783967)) (node (node (lf 1253401) (lf 7527055291976643887128) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 9371900854828492554298) (lf 17114325151) (lf 17114325151)) (lf 1827025) (lf 3506479)) (node (node (lf 1368103) (lf 6715425576528734748700) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 135249326424076) (lf 110514274869385) (lf 110514274869385)) (lf 16980222125) (lf 3482023)) (node (node (lf 1450159) (lf 7600959370658021179432) (lf 1450159) (lf 1450159)) (node (lf 8929206032956583854226) (lf 8560181053094384680996) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 136905775538391) (lf 1143997876692082712))))) (node (node (node (node (node (lf 1106053) (lf 878300893853155356) (lf 1106053) (lf 1106053)) (node (lf 12819226767) (lf 7822338313941447966760) (lf 12819226767) (lf 12819226767)) (node (lf 7852433491) (lf 137449960325156) (lf 7852433491) (lf 7852433491)) (lf 140204310192311)) (node (node (lf 25840603766799) (lf 1117010363385823299) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 7379517383576880857140) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 127557442535506) (lf 138003542139091) (lf 138003542139091)) (lf 3187075)) (node (node (lf 119309428007049) (lf 9297942723055982067736) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564857) (lf 9371873840927309676616) (lf 1564857) (lf 1564857)) (lf 876611) (lf 3391803)) (node (node (lf 100617059377319) (lf 7822230220953321111580) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035269) (lf 91268994875406) (lf 128107132035269) (lf 128107132035269)) (lf 138553767592108) (lf 3211639))) (node (node (node (lf 11208302727) (lf 1134993975838007326) (lf 11208302727) (lf 11208302727)) (node (lf 11879702673) (lf 7527082324569524437036) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587207) (lf 115459861659686) (lf 48934106587207) (lf 48934106587207)) (lf 136905641238745)) (node (node (lf 927837191354310790) (lf 5829873772398985314328) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16845889723) (lf 7822320306140008218676) (lf 16845889723) (lf 16845889723)) (lf 6241820749) (lf 3178765)) (node (node (lf 120409073885339) (lf 8043600154838469885976) (lf 120409073885339) (lf 120409073885339)) (node (lf 1459212463588810818) (lf 9298140915524447191126) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 1876133) (lf 3293511)) (node (node (lf 128104447402149) (lf 9298113862040845713436) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758931085) (lf 115458787917846) (lf 13758931085) (lf 13758931085)) (lf 1974481) (lf 3506557))) (node (node (node (lf 92918464454791) (lf 954858784151855150) (lf 92918464454791) (lf 92918464454791)) (node (lf 134702591025317) (lf 7822338316140471222316) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631447) (lf 127556637229126) (lf 122609976631447) (lf 122609976631447)) (lf 139105067229371)) (node (node (lf 3557007385) (lf 7600770210677578252312) (lf 3557007385) (lf 3557007385)) (node (lf 12685107357) (lf 8043735278220454035508) (lf 12685107357) (lf 12685107357)) (lf 1826911) (lf 3326231)) (node (node (lf 120958896808076) (lf 7896134288639582126104) (lf 120958896808076) (lf 120958896808076)) (node (lf 1468220762355195970) (lf 107761266884616) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 66528037642281) (lf 3424597)) (node (node (lf 1351112876781576228) (lf 9371900839435329765406) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 5436465225) (lf 115459056353306) (lf 5436465225) (lf 5436465225)) (lf 1675407239156768852) (lf 954842291477438480))) (node (node (node (lf 42333143965709) (lf 1116992771199623222) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802102669463) (lf 7896017207143898185774) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 9076689904751377694788) (lf 5973385289) (lf 5973385289)) (lf 16980549821)) (node (node (lf 118208171548823) (lf 7379472332187444281368) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341871) (lf 9298113876334496874550) (lf 8523341871) (lf 8523341871)) (lf 17114587351) (lf 3162407)) (node (node (lf 303139) (lf 7822176177757792567324) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 6125057699778824273932) (lf 40136939708425) (lf 40136939708425)) (lf 8855486620552901755048) (lf 3309923)) (node (node (lf 12684992677) (lf 7822230227550390878248) (lf 12684992677) (lf 12684992677)) (node (lf 1728595) (lf 1343524) (lf 1728595) (lf 1728595)) (lf 9150688575524852891828) (lf 900827138058944536)))) (node (node (node (node (lf 1597575) (lf 963877533110681628) (lf 1597575) (lf 1597575)) (node (lf 11745419407) (lf 7896134297435675148328) (lf 11745419407) (lf 11745419407)) (node (lf 121510330785989) (lf 108862791794726) (lf 121510330785989) (lf 121510330785989)) (lf 9372058511608756486326)) (node (node (lf 43432789794827) (lf 5829855753602429288464) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416622745) (lf 7896026217641687826484) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855771) (lf 134155988795496) (lf 138003407855771) (lf 138003407855771)) (lf 3293443)) (node (node (lf 1269787) (lf 7379508360984463310872) (lf 1269787) (lf 1269787)) (node (lf 1515697) (lf 8043735291414593568844) (lf 1515697) (lf 1515697)) (lf 1990885) (lf 3440961)) (node (node (lf 1035927981128999046) (lf 9371756723147742019612) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7969930299079227113608) (lf 115458251046926) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 17114734799) (lf 3342711))) (node (node (node (lf 13355835527) (lf 918841537642201128) (lf 13355835527) (lf 13355835527)) (node (lf 16174686381) (lf 8043591158634331406380) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003799) (lf 137450094542886) (lf 65426781003799) (lf 65426781003799)) (lf 1121531563521802424)) (node (node (lf 79724190736521) (lf 6641530511643681980440) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548349) (lf 9371846808334429126708) (lf 1548349) (lf 1548349)) (lf 6241755165) (lf 3244303)) (node (node (lf 981871590655615122) (lf 7896044216647034552344) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 112713432342661) (lf 78074452492296) (lf 112713432342661) (lf 112713432342661)) (lf 1908967) (lf 3375437)) (node (node (lf 8560118009301034123428) (lf 6715425577628246376478) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535523106831) (lf 137449020801046) (lf 44535523106831) (lf 44535523106831)) (lf 16577896691) (lf 3408255))) (node (node (node (lf 7379454313395251101828) (lf 878301994975412276) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 134153036562613) (lf 7896161321232462676012) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804653068487) (lf 1900648) (lf 135804653068487) (lf 135804653068487)) (lf 1144052860663513306)) (node (node (lf 151736094523416) (lf 6346436649659320827928) (lf 151736094523416) (lf 151736094523416)) (node (lf 16980091061) (lf 8043744285419708792884) (lf 16980091061) (lf 16980091061)) (lf 6376087583) (lf 3244315)) (node (node (lf 10551960982613777399822) (lf 8043735262827291246616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 113812943986823) (lf 127552476479496) (lf 113812943986823) (lf 113812943986823)) (lf 1621357445551554600) (lf 3440987)) (node (node (lf 11879686285) (lf 7822194198753371848744) (lf 11879686285) (lf 11879686285)) (node (lf 5436416017) (lf 107762474844186) (lf 5436416017) (lf 5436416017)) (lf 139104933028083) (lf 1116971880478695440))) (node (node (node (lf 9887797121270329483274) (lf 1144024269602144328) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 855785096552431766) (lf 7822257252446690033710) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564384969) (lf 137452107808836) (lf 14564384969) (lf 14564384969)) (lf 14093884496544902398014)) (node (node (lf 118209782210711) (lf 7895981166252251250712) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325087) (lf 9371846811632964010042) (lf 12819325087) (lf 12819325087)) (lf 17114587295) (lf 3326247)) (node (node (lf 1315075283132653602) (lf 7527046286976412385308) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 57729259970569) (lf 1146892) (lf 57729259970569) (lf 57729259970569)) (lf 24294408299) (lf 3260777)) (node (node (lf 26941189316623) (lf 6863008542915004121128) (lf 26941189316623) (lf 26941189316623)) (node (lf 1522266157846519874) (lf 137449960325156) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 69827109511223) (lf 954846689523949592)))) (node (node (node (node (lf 11074084997) (lf 819741998096760862) (lf 11074084997) (lf 11074084997)) (node (lf 3288719377) (lf 9371900844932887904296) (lf 3288719377) (lf 3288719377)) (node (lf 134705007206597) (lf 135251071254566) (lf 134705007206597) (lf 134705007206597)) (lf 66528306077753)) (node (node (lf 9961593105863934074890) (lf 7600743184681767469072) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16711622809) (lf 7527109350565335220276) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967399051418) (lf 137455463252086) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3482023)) (node (node (lf 50031738724379) (lf 7896017195049270280216) (lf 50031738724379) (lf 50031738724379)) (node (lf 581699) (lf 7896161339924160348238) (lf 581699) (lf 581699)) (lf 1990851) (lf 3547567)) (node (node (lf 22542605918217) (lf 7822320292945868685340) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495245659191222340) (lf 137448483930126) (lf 1495245659191222340) (lf 1495245659191222340)) (lf 139654084739246) (lf 3195259))) (node (node (node (lf 7305658333200028598407) (lf 1116985074618228776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8855234388183685070992) (lf 7527091331768779194412) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215151126) (lf 108864805060676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69827377979483)) (node (node (lf 936828446616682632) (lf 7526974227183351070744) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4094074925) (lf 8043699249423435006004) (lf 4094074925) (lf 4094074925)) (lf 16980353243) (lf 3178773)) (node (node (lf 1286173) (lf 7896107267041817853976) (lf 1286173) (lf 1286173)) (node (lf 8412670172896167502018) (lf 7305649318299359805448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023655) (lf 3539277)) (node (node (lf 8560118009301034107016) (lf 7896017198347805163550) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027448519) (lf 115458787917846) (lf 14027448519) (lf 14027448519)) (lf 16577880275) (lf 684626312694005776))) (node (node (node (lf 1006739467) (lf 963877534721294388) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 9371909854331165917228) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 127557442535506) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072701)) (node (node (lf 30238650343447) (lf 7527028270378879615000) (lf 30238650343447) (lf 30238650343447)) (node (lf 9298010295745849426076) (lf 9371927873127721943092) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8523604047) (lf 3490077)) (node (node (lf 105014032031887) (lf 9298122867041077215256) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486466157489772093634) (lf 8560172030501967134728) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 132506789388489) (lf 3408225)) (node (node (lf 1417381) (lf 7527055300772736909352) (lf 1417381) (lf 1417381)) (node (lf 16174948559) (lf 134150754304026) (lf 16174948559) (lf 16174948559)) (lf 139104933028021) (lf 756688304778575896))) (node (node (node (lf 112710479126669) (lf 1144026468625399884) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107989974220062870) (lf 7822338317239982850094) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885013) (lf 127556637229126) (lf 16711885013) (lf 16711885013)) (lf 140204578889919)) (node (node (lf 7896026202252887867526) (lf 6715398552731947221016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17114325175) (lf 7896161328929044070458) (lf 17114325175) (lf 17114325175)) (lf 1585318752055656528) (lf 3506477)) (node (node (lf 1026915284316102788) (lf 6641611578635998052380) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912455614661) (lf 115458116829196) (lf 114912455614661) (lf 114912455614661)) (lf 16980517069) (lf 3285391)) (node (node (lf 11142112670088899641358) (lf 7896026211044618059816) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8929206034056162730178) (lf 8560172045895129923620) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1684415537923153974) (lf 1116976278525206552)))) (node (node (node (node (lf 13221798021) (lf 954870333990141982) (lf 13221798021) (lf 13221798021)) (node (lf 7583703081) (lf 7379481350381815316524) (lf 7583703081) (lf 7583703081)) (node (lf 1098997070630109380) (lf 7748515307749944885286) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 136905775554745)) (node (node (lf 113811198828687) (lf 9371756716550672252944) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107355) (lf 9297996781644673400884) (lf 12685107355) (lf 12685107355)) (lf 6241869909) (lf 3211529)) (node (node (lf 10404369013426501148682) (lf 6863008534118911098904) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1728707) (lf 9371909876321398472788) (lf 1728707) (lf 1728707)) (lf 15638241477) (lf 3293509)) (node (node (lf 89462576903014139050622984) (lf 9298077833243826683932) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14027432133) (lf 91269531746326) (lf 14027432133) (lf 14027432133)) (lf 1974385) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 918841537910636588) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094074917) (lf 7822320301741961707564) (lf 4094074917) (lf 4094074917)) (node (lf 119311441649815) (lf 134153572876356) (lf 119311441649815) (lf 119311441649815)) (lf 69827243499579)) (node (node (lf 10403111059) (lf 9297861658262689251352) (lf 10403111059) (lf 10403111059)) (node (lf 8389107757) (lf 7896134304032744914996) (lf 8389107757) (lf 8389107757)) (lf 14832803997) (lf 3162391)) (node (node (lf 121506572230797) (lf 8043699234030272217112) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670172895966150788) (lf 9076536749378697986056) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577781927) (lf 3227987)) (node (node (lf 1523884) (lf 9297978755151535980574) (lf 1523884) (lf 1523884)) (node (lf 13893165199) (lf 137449020801046) (lf 13893165199) (lf 13893165199)) (lf 68727597867093) (lf 756683906732064784))) (node (node (node (lf 15944059559947) (lf 1135014320561684532) (lf 15944059559947) (lf 15944059559947)) (node (lf 65425170161703) (lf 7379508373079091216430) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798001593970114710) (lf 135255500439656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1711436585662906428)) (node (node (lf 1252047977422454807) (lf 9371702677753190219800) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341883) (lf 7822320307239519846454) (lf 8523341883) (lf 8523341883)) (lf 14967070927) (lf 3195173)) (node (node (lf 999886538786652302) (lf 9372080980121890029592) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8486466157489704943750) (lf 127552476479496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136905372803241) (lf 3539297)) (node (node (lf 97318390243469) (lf 9371729708147047514152) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 7305658340891777351716) (lf 14027432081) (lf 14027432081)) (lf 139104664330421) (lf 810731500307120152))) (node (node (node (lf 918828891648401540) (lf 1117009268907638868) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825639465) (lf 9298113871936450363438) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 8560235114981610897478) (lf 1794139) (lf 1794139)) (lf 17114783935)) (node (node (lf 1677910025) (lf 7600842268271616311320) (lf 1677910025) (lf 1677910025)) (node (lf 9371806279240076607646) (lf 9371909862027747311674) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1810649) (lf 3522863)) (node (node (lf 30239724216359) (lf 6862999529118679597084) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 137448349712396) (lf 128107132035271) (lf 128107132035271)) (lf 138554573095116) (lf 3506545)) (node (node (lf 11879702695) (lf 7822320299542938452008) (lf 11879702695) (lf 11879702695)) (node (lf 8929206034056095482002) (lf 115459727441956) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905775538359) (lf 1144021517937393688))))) (node (node (node (node (node (lf 1204357) (lf 900827138327379996) (lf 1204357) (lf 1204357)) (node (lf 1564847) (lf 7896125290236420390952) (lf 1564847) (lf 1564847)) (node (lf 7852433477) (lf 9002956954059747770404) (lf 7852433477) (lf 7852433477)) (lf 9372063017957968363734)) (node (node (lf 43432789811215) (lf 1144031966183538774) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639129) (lf 7527091336166825705524) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 134154512400466) (lf 121510733439131) (lf 121510733439131)) (lf 3195139)) (node (node (lf 118757524684936) (lf 9371729699350954491928) (lf 118757524684936) (lf 118757524684936)) (node (lf 1564849) (lf 7896161336625625464904) (lf 1564849) (lf 1564849)) (lf 876579) (lf 3350935)) (node (node (lf 96218610196615) (lf 7896017197248293535772) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595131529) (lf 1163278) (lf 128106595131529) (lf 128106595131529)) (lf 17114734823) (lf 3252619))) (node (node (node (lf 13355786375) (lf 1144021518340046878) (lf 13355786375) (lf 13355786375)) (node (lf 16174686383) (lf 7600869300864496861228) (lf 16174686383) (lf 16174686383)) (node (lf 65427317907539) (lf 127554489745446) (lf 65427317907539) (lf 65427317907539)) (lf 136905641238713)) (node (node (lf 9346855575561) (lf 6198808653873847435288) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001528610971) (lf 7896107282434980642868) (lf 138001528610971) (lf 138001528610971)) (lf 8389369941) (lf 3195149)) (node (node (lf 102815008776339) (lf 9297978751853001097240) (lf 102815008776339) (lf 102815008776339)) (node (lf 1459212463857246274) (lf 9372081016405773746266) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 16443547845) (lf 3342663)) (node (node (lf 101716168319113) (lf 9371900838335818137628) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738445) (lf 127553416003606) (lf 14832738445) (lf 14832738445)) (lf 1974449) (lf 3539325))) (node (node (node (lf 110510650499205) (lf 963865983540813870) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702859460773) (lf 8043699245025388494892) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164807) (lf 134153707094086) (lf 135804116164807) (lf 135804116164807)) (lf 139105067032763)) (node (node (lf 5704491033) (lf 7822131139562495524888) (lf 5704491033) (lf 5704491033)) (node (lf 16980091067) (lf 8855392017465150701620) (lf 16980091067) (lf 16980091067)) (lf 6376087639) (lf 3408153)) (node (node (lf 1302559) (lf 9298086838244058185752) (lf 1302559) (lf 1302559)) (node (lf 1468220762757849154) (lf 108860778528776) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 62129453998121) (lf 3359063)) (node (node (lf 1351112876781576204) (lf 7379472340983537303592) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 5436448841) (lf 127553684439066) (lf 5436448841) (lf 5436448841)) (lf 1675407239156768820) (lf 963849490866397200))) (node (node (node (lf 42334217707533) (lf 954873085252239432) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015642742935) (lf 8043591159733843034158) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385241) (lf 115461874925636) (lf 5973385241) (lf 5973385241)) (lf 1139548161054572732)) (node (node (lf 100615985488019) (lf 7527046284777389129752) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341855) (lf 9371900852629469298742) (lf 8523341855) (lf 8523341855)) (lf 14967038111) (lf 3211559)) (node (node (lf 319523) (lf 6641602571436743295004) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 90169349013516) (lf 57729796874311) (lf 57729796874311)) (lf 9150634525732254580904) (lf 3342691)) (node (node (lf 11611185293) (lf 7896017203845363302440) (lf 11611185293) (lf 11611185293)) (node (lf 50033618231379) (lf 115459727441956) (lf 50033618231379) (lf 50033618231379)) (lf 9298262528114529304756) (lf 918817891968114712)))) (node (node (node (node (lf 1597587) (lf 1116978477548462108) (lf 1597587) (lf 1597587)) (node (lf 12819226767) (lf 9371873823335123632168) (lf 12819226767) (lf 12819226767)) (node (lf 134705007206611) (lf 1359910) (lf 134705007206611) (lf 134705007206611)) (lf 2039929)) (node (node (lf 43433863536651) (lf 6420151563962208682000) (lf 43433863536651) (lf 43433863536651)) (node (lf 16711622837) (lf 9297978767246163886132) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967399051474) (lf 135255500439656) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3318163)) (node (node (lf 32437673631771) (lf 7527082313574408159256) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466222612656) (lf 9298113888429124780108) (lf 104466222612656) (lf 104466222612656)) (lf 1876163) (lf 3473729)) (node (node (lf 1035927981531652230) (lf 7527091322972686172188) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262142083443769480) (lf 127552879132686) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 17114734767) (lf 3408249))) (node (node (node (lf 11208417415) (lf 954870334661230632) (lf 11208417415) (lf 11208417415)) (node (lf 11879653521) (lf 9297969755648862617644) (lf 11879653521) (lf 11879653521)) (node (lf 65426780905495) (lf 9002956955159259398182) (lf 65426780905495) (lf 65426780905495)) (lf 1121531562716496056)) (node (node (lf 97316511015049) (lf 6715317487938654404632) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094124085) (lf 7600977391653600460852) (lf 4094124085) (lf 4094124085)) (lf 8389369885) (lf 3457297)) (node (node (lf 981886983952629915) (lf 7527172385566955733016) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 125908377215173) (lf 6051207670890045292552) (lf 125908377215173) (lf 125908377215173)) (lf 16577798375) (lf 3391821)) (node (node (lf 8560081976655523119240) (lf 6862999530218191224862) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 52232104501263) (lf 9002893895968383074326) (lf 52232104501263) (lf 52232104501263)) (lf 16846332147) (lf 3441023))) (node (node (node (lf 7379454317793297612932) (lf 900827139937992756) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134152768102564) (lf 8043735273822407524396) (lf 134152768102564) (lf 134152768102564)) (node (lf 122609976533143) (lf 1998964) (lf 122609976533143) (lf 122609976533143)) (lf 1144052860663513274)) (node (node (lf 151738242203672) (lf 6420223625954293252120) (lf 151738242203672) (lf 151738242203672)) (node (lf 12684992669) (lf 9298122882434240004148) (lf 12684992669) (lf 12684992669)) (lf 6376054863) (lf 3277083)) (node (node (lf 10551960982613777367054) (lf 9298113859841822457880) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 127008023060679) (lf 134149546344456) (lf 127008023060679) (lf 127008023060679)) (lf 1621361843598065704) (lf 3539291)) (node (node (lf 1450157) (lf 7895981175048344272936) (lf 1450157) (lf 1450157)) (node (lf 7583965201) (lf 108861986488346) (lf 7583965201) (lf 7583965201)) (lf 136905641320661) (lf 1134986279256612880))) (node (node (node (lf 9887797121271134789642) (lf 954875284275494988) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1107989974287311014) (lf 7527172397661583638574) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885015) (lf 9076743947946906239044) (lf 16711885015) (lf 16711885015)) (lf 1720444884831944766)) (node (node (lf 6715326495144419672198) (lf 8043555118842196099096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325179) (lf 7822338323837052616762) (lf 17114325179) (lf 17114325179)) (lf 9371950412022486253726) (lf 3424553)) (node (node (lf 1315079681179164706) (lf 7822194192156302082076) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 99135754527527676485877828) (lf 115458116829196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16980517093) (lf 3309929)) (node (node (lf 34637770711055) (lf 7379517376979811090472) (lf 34637770711055) (lf 34637770711055)) (node (lf 133605092925651) (lf 7305793448880598712356) (lf 133605092925651) (lf 133605092925651)) (lf 66528440148023) (lf 954870333587488792)))) (node (node (node (node (lf 13221568645) (lf 900827138461597726) (lf 13221568645) (lf 13221568645)) (node (lf 3288703017) (lf 8043744278822639026216) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834406084) (lf 137450094542886) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872496543862660726840)) (node (node (lf 9961593105864873598986) (lf 7822104113566684741648) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9150418326558640242840) (lf 7822257255745224917044) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1126020867820241050) (lf 9224416987425234813010) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3514795)) (node (node (lf 50029859659787) (lf 8043591147639215128600) (lf 50029859659787) (lf 50029859659787)) (node (lf 680003) (lf 9371900865823608832078) (lf 680003) (lf 680003)) (lf 133056343867586) (lf 3178821)) (node (node (lf 57727112241189) (lf 7822338307344378200092) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249052440094493409292) (lf 84672461881366) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 131956832059566) (lf 3219847))) (node (node (node (lf 1122313) (lf 1144021519011135528) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 7822239236948668891180) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 1605700) (lf 119311441748167) (lf 119311441748167)) (lf 69827377979451)) (node (node (lf 936845489248256140) (lf 7822122132363240767512) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4094074909) (lf 9298077846437966217268) (lf 4094074909) (lf 4094074909)) (lf 14832853149) (lf 3277077)) (node (node (lf 1946378253) (lf 9298059816646293913624) (lf 1946378253) (lf 1946378253)) (node (lf 7822338331541218279556) (lf 90169080578056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1892551) (lf 3359055)) (node (node (lf 12550791341) (lf 8043591150937750011934) (lf 12550791341) (lf 12550791341)) (node (lf 114912858267791) (lf 127553416003606) (lf 114912858267791) (lf 114912858267791)) (lf 16846315731) (lf 878285499884830736))) (node (node (node (lf 1812045835) (lf 981891933230809140) (lf 1812045835) (lf 1812045835)) (node (lf 31339772698647) (lf 9298140892434703007788) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 134154512400466) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1711436586065756252)) (node (node (lf 47830836387863) (lf 7600815246673852039192) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 9372080995515052818484) (lf 1564735) (lf 1564735)) (lf 6375989279) (lf 3359007)) (node (node (lf 105014031999119) (lf 9371909843336049639448) (lf 105014031999119) (lf 105014031999119)) (node (lf 7896134315035445444742) (lf 108860778528776) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136904835899593) (lf 3473761)) (node (node (lf 12684992653) (lf 7600842277067709333544) (lf 12684992653) (lf 12684992653)) (node (lf 14027448465) (lf 135250265948186) (lf 14027448465) (lf 14027448465)) (lf 136905641205973) (lf 878294296514854936))) (node (node (node (lf 95118293049477) (lf 963883575726948419) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515577) (lf 7822347324439237607470) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 134153707094086) (lf 14564368537) (lf 14564368537)) (lf 17114816735)) (node (node (lf 7896026205551489900678) (lf 6862972505321892069400) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226783) (lf 8043735281518988918842) (lf 12819226783) (lf 12819226783)) (lf 1827037) (lf 3522861)) (node (node (lf 1026919682362613892) (lf 6862972507520915324956) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119310502125765) (lf 127552744914956) (lf 119310502125765) (lf 119310502125765)) (lf 16980517037) (lf 3408241)) (node (node (lf 11879702695) (lf 9371765736944066543656) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 9002893903664964468772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1684412239320891446) (lf 1134990677303123992)))) (node (node (node (node (lf 882795696314450053) (lf 963857187447791646) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7583703057) (lf 7822203208151649861676) (lf 7583703057) (lf 7583703057)) (node (lf 1098999269653364932) (lf 9002893904764476096550) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775456473)) (node (node (lf 783713206245908614) (lf 7822320286348798918672) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16845873339) (lf 9371783757939645825076) (lf 16845873339) (lf 16845873339)) (lf 6241869901) (lf 3227913)) (node (node (lf 102815008792731) (lf 7379517368183718068248) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 9298140914424935563348) (lf 1613893) (lf 1613893)) (lf 15638241445) (lf 3342661)) (node (node (lf 97318121824421) (lf 9371864809538799108124) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432077) (lf 107762206408726) (lf 14027432077) (lf 14027432077)) (lf 202317723467824) (lf 3416479))) (node (node (node (lf 1188972293469110281) (lf 954870334929666092) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 64325524299813) (lf 7896107278036934131756) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804250415255) (lf 135253084520516) (lf 135804250415255) (lf 135804250415255)) (lf 13946297033705294348346)) (node (node (lf 14161207443) (lf 9371648634557661675544) (lf 14161207443) (lf 14161207443)) (node (lf 8389107741) (lf 9298086853637220974644) (lf 8389107741) (lf 8389107741)) (lf 16980353229) (lf 3211543)) (node (node (lf 120956816408716) (lf 9298077831044803428376) (lf 120956816408716) (lf 120956816408716)) (node (lf 1630279) (lf 91268592222216) (lf 1630279) (lf 1630279)) (lf 15503777959) (lf 3277139)) (node (node (lf 1523886) (lf 7822257243650597011486) (lf 1523886) (lf 1523886)) (node (lf 999913480378695822) (lf 8560235088593331830806) (lf 999913480378695822) (lf 999913480378695822)) (lf 68727597867061) (lf 900799095143686160))) (node (node (node (lf 24740957888523) (lf 1144021519816441908) (lf 24740957888523) (lf 24740957888523)) (node (lf 65424633159703) (lf 7527082325669036064814) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 137454523727976) (lf 1777753) (lf 1777753)) (lf 16980599029)) (node (node (lf 1252047979033067543) (lf 6420241640352802766872) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309039) (lf 8043681236124437119030) (lf 4228309039) (lf 4228309039)) (lf 17114587355) (lf 3260709)) (node (node (lf 999903581552459926) (lf 6641539521041959993372) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1646665) (lf 134149546344456) (lf 1646665) (lf 1646665)) (lf 136904835670185) (lf 3162467)) (node (node (lf 11879686309) (lf 7379508369780556333096) (lf 11879686309) (lf 11879686309)) (node (lf 16174948553) (lf 8560036937906308562980) (lf 16174948553) (lf 16174948553)) (lf 9298276040563618513108) (lf 878300893584719896))) (node (node (node (lf 918828892453707908) (lf 1135023667417153620) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825639449) (lf 9371900848231422787630) (lf 3825639449) (lf 3825639449)) (node (lf 67626206978131) (lf 9076743949046417866822) (lf 67626206978131) (lf 67626206978131)) (lf 140204310257855)) (node (node (lf 10330573028832560988168) (lf 7822203197156533583896) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499769) (lf 9371927876426256826426) (lf 499769) (lf 499769)) (lf 1810641) (lf 3424565)) (node (node (lf 1324083581899038754) (lf 7379508363183486566428) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 128107668906183) (lf 82472901722126) (lf 128107668906183) (lf 128107668906183)) (lf 138554573095084) (lf 3178869)) (node (node (lf 12819226791) (lf 8043681228427855724584) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 127554355527716) (lf 1744981) (lf 1744981)) (lf 140204444672215) (lf 878294296783290396))))))
set_option maxRecDepth 524288 in
private def p19774 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10041f446af85c61aba3c0c6970f611dfe295801d06791dee18b80028eeb1d041f44773803a05e23b5c3e919760c9a2f9c6690be51da61708cea86770c6419d46d189461b423a8c31d19ed1c564608cf88e0f0f1c69e439b894a0e6a193c313064d0c96189832486470c4c191416d82ca05b21a2c315068905be0b2816e8dfb1c5437e46f78e2a1bda001c70700051b1638386c48d771c1c35d46a38e0e1a8a361c7510d851ae63a886b88d431d44350456d8ef615b2398c77b0e611bce3bd86f28e931e443a447458f221d12394c7910e511c063c887008e5f1e7c39747058f3e1c123a5c7ab0e951d963ba87808d9f1dd436746b78eea1ada354c7870d511d763cb876a8d3b1e5c34e47578f261dfa3aac7930ed115b63b9856c8a131d9428444f58eba13d23a9c75709e91c463aa84f48e1f1d4c27a43018e220c02348c70f0601000e348800287d30c5c1f443ed862e0fb2659c319196506060b3818082ff059c0bf4347862a0d1a072c4e701c9351603b8d549a4b00746924d438632351269dc2b91a75344618c8d429a1b05946864ce5806234424fbc31919c90ce618c8338866f0c6419b433d86320cf21fcc31d07f10fde18e83f687eb0c741fa433586320cd21adc31b06b50d5e18d835686b30c6c1ac43fb863a0fea1fec31d07f91bbe3c886ee8e270c0427a89f70e251c2638483009adf0c0438a87129adb14dc1de802d06b935ae056807c996b059c65a4d67862a359a37cc7ab0df135a664e86dc9acf059c3764d65802e0e3a6b1c2010056063a4e0c2a9037d05c60b281709143270404288a09ac318442fb47898eea1e2268cc01719711b6e0ed81bc86870c541a1417182e2142468c86da8e5705943954d5f846e17826aec01d02e9356e2d087189ab302f40a881328dcf1b9c0c04d578052054405247678ece1422665c0211981176e076845a80a7059c665405180a6001402845d18ba2176c28b4d55859e05126a9c22b016d354627284549a9f0f8c11980b89a9b004c09f4d4b87b212cc28140e581ca058a2eec5dd1a9312ec3334d47857e196a697c5b31a5d351629183389a87148c19e4d4188da138c1e9850287370c841e3839a9a7f00a404f46af878602440a7c4f50d5e053a31dc1190c762f2a69ec46506420dc269dc4a70b861972690c0291a411bb637681808677148c19d4d39840206fa677c37919dd1d6e29685928d631d6c3584d37843e0f3c0544397893e0e5a69ac013002134ce0e0807e9a6316b428d8d2f8a5e145a696c31b002e0dec19c4d2b8f4a1b563ad86d4993716bc64d4d298a4e145a693c5210a2d326e18d852119b51b6618d80bf0b62326a34cc6990db13496295833a8d931e44364470d8e1a0c02677c51d0ac11e1667783008e071a6438146d18222133436881388d5f1b5c3a946958d2a1aba36bc7ab0dad1dde3cb87848ebf14a40bb472b864e333c0b746b38d321aca378c7770de115ae3af85088ad315ac28585688bd31dec39545e38bd214342f147798e521e443bc4d2383a601f2690c0bd0021347e2d885169a3b080c0c74d1b994e1c823cec79f0f39333e370871d8ea21c72365c6990d951e3e667878e8e2f142438b8d198f261d7a68bc5250afd345629a85929a2714dc1ae472382a204b234dc7930d351bb6376872306893446224835c9a1f00c41ae4d0d848205c2685c4e90a0533c62ae863086bb0c6c1ae438d87a6004467883190719048e09180109a0f13d4683866c9a1313d43388d0799ce1d4a682c31d08ad340e25b8cfc8f531ea43d5879a9a030b1467fc2e9061d23060448087118133f626e850299f70c6426e8cf3096212cc19e4cf9918a021447e470b8e160c02679c3d319e6140a67bc3f707f216dc24a4cf586320cea674cce9060133ce1bb83be99e30c6c1a6801093ef1a643ae46d189ea1b443cf875493a327dc17289d099df1c2c3acc79f0de11a5e34b875909e933b627c83be806b0d3401a47338eb61cca3d1c6f30ef61e8a675c2790be20c043388ce98e12339e3d587a88d7f1e5c35f473d88f218ba366c73d0f0e1b32672c51d0675338e1f280c299c3157c31846ff8f221bfa66fc5b30a2d092e164824a99bb146428b4cdb8a6e145a66cc31916e1335e29a85168d5b1e1c3564cd589a219c2669c6730a6a18321aac31b06a9334626a8670999f1e7c36847778f3e1dda666c31906f20d523a3c7ab0e8d1cde3d5873699971b9c0bf47618ec21422664c6e90d831dd436047258ea21c92663ccad0dc91a4e34986ec8e471a4c39346898d120c5439183468d571e5c3554cc5889200c407c4cc38e4a1d44375468b8d16000a660c017002132fe39187970e7532f60db857e8d0b0c9c38b86850d071a0c00146e38d261b8a1f5c31707d532ee653873880df015c0374ca38006328c0b846b58f261ad208dc057026e046a65cc02300211d063a887408ec714241f587630e7f1dd439f4cb786f21582373c5090dce1e5c3b04cb5832e0602659c01b002132c609b80d0995f1d8c2844cad8f261b6a352c7930d4932ae0568021014532a60168010994f1e4c38b468f8a121d94346c68f0d1a000a652c0290021328e36d87930d0501be09b806e994300840084c9f8e461a24343c687000532763cb8722993711241fe45a18f2e1b9a0c1c167030508761e5821d0a8e168264cc1850359) (ReplayFast.packedGroup 6 0xc3a22cc45d09f2116222ac31d063611b422a4f0786360f4c1df4f0589da058a781c02301f13c061898c609dff12041f54efd88e611ac1ad41e383ca077c18741dd83ba078c18745dd859a177277dc71d0edd337e29e8cde9df311bc3144ef78d360102133c02f04ce063a77ac42b07d13bce2038325019e3bc635d871e9ddf0f8405c4eed831a0bc41418dc49dd714ac0bb4ee987ae02ea74ccee904063a62760c1bd037e07440e581ff061d074e0e98ec09dd3059c6074ee78b223afa772c1d50a4a1602760cec103753b8e2d68cd69dc30be417781be9dbf11e423a8d249dbb00742958ece8e971d2c2414edb85ea1a0276cc4e905de1a0274bc4db1d2d3b5e0ea85250b093b262738dde9d83081c0de801903a6385c7608ec902f13b566fa86589da7168c2bf4ed1800a3b3e0de81bb02ea3b2e0bc8ec505823b2a764c2c11d913b3629b85969d970bac764c223061d3b1e26081449d8b05e414581749d870db41914ec183a6006470b828b02f13a6674c8ebf83aa06ea75ec0a700813ad600a81a31d693aee0158539041a063a75ccc4506ca30ea75bc4b90a053ad60ba82c902ed3ace019835c9d6307440de4eaf858e06f2756c2031d413aae304860d08de18c2754c6a30e3d3a9e14985590369378629f8de09d4b03f40214ea386c60c92745c201005614e47458d389d4306fc16181ba9d3f08b40dd4e9d840606ea74dc0fd01bd3a660b28be49d2f11b46a54e958b62349a749c20313813a461dc835c9d1f0764746c29f037904961628125028139fe29f80331cfd3a2e0c58e8983760ba41428e7c9d0f080c73fc18b050a06fc1748e7f037d03b617980ed1d0b139c0b14e8389d613b42cd4e8183ae06f273fc1bb1cfb08a4161830e9cf708040158539031539e620383249cef072c0dd4e7587260c9a6cbc19502fe365c3724e73862a1bb2738c57f0b020b34737c4bf0ccd39b61b1854d06861c943b74e6b840606fa283c5070a0a1a1a734c4e702b9399e07083470d8a1c9a353c5350ce6181a036c06d00821a743534e6585da1384094815e9cc7168464e83450bde0602730c0ad002635ac03d82cf0281397e05d822503753976237862e9cb714b46c44e59817e112c2da83f899c30a4c6704e5785b209e43854e558436167a302c4e505ea18143404e53852a042a728c2330175381e0cc854f1c0e0602727c0130289258623d863081ef23444f280c712c103ce079800b01ed39362d98cd69c97080c6fc4d99874a3662724c1bb05d606f2723c5a30a5a391417c85929c8b14b42d18596918312cc25c83fa84a3168c2c040978d561afc04b88c101c1093e1288309049d390e0e781ba9c8306ec0c5818f039e38fe142830e9c7b2b2448c80c7131538ee02a868c9c73172c1f58e378e821e0a71ac7ab07d538ce1928ccf02dd38c61d583429c5f0c4c3474d0789b20b9c6834e2d89b20b9c3894e2b99ce19ba714c0ad0095389e15481bc8dcf059c3734e25833205fa376c167085e097c3764e2388920ff26b5c0131ad537b6019818c906720cc6f6427584ea0c92710c1eb0375387e0a381eb0149387618a868e9c3700940084e1980660d6a70bc1d3003205d270ac2e70cdd383600a8e0c9c270c6c28b4e118b6e145a707c19702fd38360d181749c1709040b74e09832e05b4663ccc702fd381e34987709c0b0aa436d4e03804e34d2700c00506b537fe0c881c102d937f602c868c9bf7009c1ad4df983b606ea38bc717064937de29285169beb1e743884dad9b5a153a6f9c6f903e137c60b68def8dba16840c04ded8ec21d742a74deb834600940c54d8d86c636326f4cd1b068536361a18d8d0e41379e144862e9bcb12c424a4de3803a0ce26f0c033031d377e17b81609bbb108c05f83f89bb716dc24680c107f5376611280ba9baf00540bc4dd5834a36d40c6817705060bc41384dd3885a0fa26e8c0890155373e12f81809b9b108c6e5c3ff07f1372629685169b8f12340608d8e9b8b0b24110830e9b8714dc1ac4dc18c22153a6dfc4010b95171e30885c69b7b06440bf4dbb8f121ba26dac5331b6936e62ce854c9b0f10b46c34db788520d126dac1a5031533a6674866e9b670a2c0d94db188460fa26d7c3e91b5b0d7c211835a9b57142c1ac4d7f870e35fa6d4c3b51b09369e009804e9b4b0ed41be835884eb333c0b6427384ea0c141394da386c60c8a6d0c1990301367e28e8379067136762938411067918b6149862c86e70dcc2f487529b3736441fd4489890a12242814d9980360ce26cbccad1b0136562088d9387f23646003833c9b1f16dc1fe4d8d994e0c8a6c5c40507d136262d7851b0a2d361e12f80e09b0b0dd41ac4d838a620de41ac4d81832a05b26bfc01713ed35f61e883389af714c46bd425d84be060a12cc25d04b21c4a6bdc37906b535e6237862c9aef0c6428e85169aeb0d7c1ff8cf49ae70d8c1a247818f0219ba6b8c3690689355630885c88eeb1dd42844d3d868a32fe65f83e88ebf037c360868a854f054469f42a185420a9a122c24503421d7a694c52b0ee50a9e153830e99f3130c169814499ef14e40fe819f03150e8e1d1833c99d70d941a24bf788062fda65dc19b02d9230621183ab06b91eae3a086e08f3f08340c546618b5e198432847978b3a165a3b5c4030ed51e4e18c85af1a511e463bb85f68f0f)) (q (ReplayFast.packedGroup 6 0x312a7f6cba3017a2f0a7f5c2890c612f16655809f037e13ac176815e972f2f1406080bf172d3fa67f48c4a9eef3ddc6264fe981822f0a7f3c2a5037d3f9639887529fc70a647354ce3821a338a5e9cc8501822f4a7f0c3631f693f7e1048df8993f0c5464f8fb49f370d9407e8f9a9fbb1c746d14fdb9d321a125e2cba5017a2f127ecc4eb02bd3f5e290851918b53d5e02b816504823d5a7eac05700053a8e2008ea29fa71bac0c14fd1832a37be6f7816e9bfb0c546fe4fcf832e05ba284ce990a113f360cb86e10dd63e060b68f811c1d3f2e15d81389dc33b841554e89815a01226b1c315082934e6056807899c7034c67146a7887e1a9a100c0fb019d00ae28582011ac600ac7448d389f930d8c59d4fc7832201225eccbe903322f627bcc19b1ef13bce07e8ef29f2309042028f2a9e9b3d347c84fc58f56382a795c0cf1e56382a73ac6b5195a329c73a8d329cf30d9473c4fc386ca3ee62018d1a9cc311c408341099f7213dc27d84f91cc20424195851907150426056800b000e0422779c3651de50426714810900993bc61208407019e3bc419349b7936e382a7e0c3651bd13aa6201819b01fa0db41488ea900853ee60058fb89f7f0da40cd8ea49f7b10ac1a34d33800e09046994fbb841206ea344c42b0d123bd27dcc0ad1956028417b815e9f6f076c6b54f7788060d8c68dc3251a363ed213ac363032e3ddc7c082749f6b10ac1a24fb388d610627d8c4f709fa115a7d7c07900fa13040a043a7874e140a7d6c4dd1bc93eae224835a9537002c0038383009d257e147863085970b2c164895f06160b2c16480b900f126de35086e08e2f0d8c1898716935f1c9c1a241ff83fe063a4afc07f07ba01e208cc50d0a163eaa087c9af021e257c08a89b6821f046408749af92fa2a6c08889ae9f5710dc77e83f89f53066c7874fa785d6063a210c4f709f210824d6c02503191b461e286d092132a344d680d712113e96270815c9187230c4da80d51229230e06d80d911853e8e48980d713653e860838912971709045c541e983d207860f0830e9f3f1d942e44e77840639da7cec2031e193e660b287670dc63e627cdc19500853e660ca8d811f02014a7cbc36506493e5621487749f2700c41bf843d06b53e46370816e9f1f1e140e34dbb832e36ea7c6c4750c513dc60cb82411c163dc46aa4f8b995a382a6ddc25f030236ec6b045558a160dfc2aa850309be164a351c6a30ee13e261b183251a3636da6f4cde906493e1e1b28195064a09d438c81c10b423e160dd81eb02fd32e60098cb89f0706546c0817f1f0307047104f7f8962140a7bec02707060d6a20fc03106b5107620f84fd08393dee0f58df89ef305bc2e0854e9eef0d8c7078d5b06493dd67b885ca9ee739fc3b34f718eca1b7a7b6c19706c638ca746c1d71d193d9e0f5859a9ecb1d0c77f4d3381a2343409a8d32906b07340fd81ba906720d44194775862e1dd27aec2191eb9395e1578e569e9b0594346472b86261caa79cc52d1ed912662d884989cff0c5479c450780aa141a72fcf3b1cbd39de73f8de083ef07dc73b4e29802638a26cac5271b290e5e1e183969e9717547b2479f8a5e3d3232cc52f1e9506c62578658805700ac3cf41af83620c340d74ed183aa3b42711c0bf1c453a2e7458eba99a716cc66946a78b661a9a6d2c5371b49351e2578d4699e30a4c6784f0d805e3d9a70bc5251c2d176623a85d89d6714fc75942fb8a4a3c32102c2fb04093c1617d8f049c3314fc70c4f01862a3c02670c47919c1258614a89609dbf0c6476f4e5187c639426ccc5231b31378e2958de29a8b12f46a24cbf9b6e10a465f429186da0c92084c29102113dbe18d853f0a2d3db62d185629ed714a41238172893310441fc800719e9125e24c84f7092d1d8e202876283fb07f40c74f69885e0d127b3c53d04d6063a64cc309061632627b2c2cd051e199c27e86309ec712d43334f61858e19143334f5f84fe1c2a7aec067038d0f3e771862e843f0f3c10f4f5b895e19727acc1d503713d5e65886b50d05043e08789889eab1d5c2e54f538a7a145a6bbc52d1aed3d462d1852d0b293d3e29a8d268b3f16d422383fc843f087c2cf4f4d8a3618642b04f4b8a3618642b14f498bf6145a70ac4d91c293d1e3a484348d2b1a543484f458bae18c27a1c4291b153d0679c872706851986259866097ef10145fb4f3f89b6115a79ec4e702bd369e05b8da70171176614785d90c613cee11580ba882b01640014413882610542814f3982ce000a79bc26b1d753cd61ad83d306b9349e2d68d269e6716bc32f86508ebb1d7436e4dfb86f637ea391c0070e450816276868083f308140fc830e8747006c1d14f318bbe0a3c2f34ed18a4a3b42797c37719e93cb620183ea9a4b0c646924f2b8d6e1b7a650c01319411d8e18b87629e5308244e04f278a620de428e85648d131a2439d455f8abe0e2a68ac6731a293c9629c82030b2d3c8e29b83549e430d7c0c885669e3f0d7c0254f1d841206fa78dc6190bc13c6629a85b50a2d3c5e0da80250359053626c82e70299196615f86589e2b329c6568325019205ba789c28b05060632788c50d05920b342c24f0f86da18441928efb0a9d3c3600c81e702f11bb618983650dd93c2e28c8dc89e13013c024846d07c2140a22ec5150a1e177c2f282cd0516) (q (ReplayFast.packedGroup 6 0x4002381c7030f65400613e87088dfb1bf43d94f15846602da021c69b032a3c540214fff8b62002c1fc80050a4e3a5a7fec5b107f53fee1788227061d3fde23c86288ed7179c2ef8479051e18ba38bc5190ed505960b287169fe714642d18d498b0215f41688d489fdf16c420883f89fab12c42358fb989b6140a74bce9719e93ede16082489d2f0cf474b83fa9d6f33d419c846b1d6d1da609584e102611abe29d8d2689af135c357468789a21da20bbc01902ed059e0b386869e830c547a041a3804a068a312c5310c4914ce28d85329b6b14946da4e11863a38421c0c53b0701347629c8d1c971314c45c444998a4e126279cc5191e7138a60108e289b2b16c46ca4f938a623e4a7bec5311ef93e8600980ad004201326ffc6b1015135ae6ff8d6a99530c6c6544f2b83f60c3a326c65f0c993af61b6819b1d793c6e0cb8df09bab197c2ef4dbf8706159a0d2c51f034915a613682850ad114ce2d68f1a800714cc0018fec99c7197c2c2476b8b461582299cf2b1f42100c74c8c51085234f41f4876b06ca1d0c1c98b491ac614cc5c38fb716d91dd60ea865f0afd1b560078e5a8d131954067c1c10b09000e2018f2b0856003c01586891dea1cec64e8fe1189a34bc62883e5019e034c22c87410e860c7c36a85bb000610745f28dd5181e09cc12f8ae28dab003c7dc46bb9d321dd2001c7830dc61aec0b2840319c61a2431983131a1a09046df80d1057a12bc32d87a50daa04e402f80029f8f06ac14b4fb99cb6313a7d0c6890056003c7264ee186c6065c6b34e478c1e159a344cee10d123fb263dc46b0c1505de0bb817903420772344c3e501a6030c2018ee100563cac7dc868918f60d7c1d5852d1c8e391478f85a30acb07ec2b08565158f0a4c18746c58d8a1a4c5634f7786be3ed2796c42907d13b866298f2b0902043474c84031e5a1ce43a18ca71ac60c941b18c4d1dc22e1a7a9c79d0cb914ce1898fd4834b14cc0d24dd58a66375279bc5ad1ea53b861048f1d1d423b847a84f2b819e310263dcf771fd91d6e2408c7a8e57168c3ad40cf8a6e033a1d3c5a1195a2e9a08bc1170d19033e06783a71d320c4c39586c50d2603a473b8c51170e2b1c6074a9b80aa2db21d3cfed1d320c4c0748b8700b20e9a067c02b001e349c2018db50e561aec37186931cee313c6078be5174e09047058c4d019e06440ca80fb15362d2278fc1d9053a06f2778c0fb1e3d1b361f083908d87168c2b24117885a1b0c3a0811682371b3408d4eed8cbe179a6eac00b000e3752342c5ad0d093b3e0ea8e9c9d6b034c01b80fd1f410e9e0058003074d3a2602c8b8c9c6712d42be4deb8e823bfa5cec401173936d60038d5583aa3b3a699c71d05212e5e34986e3174d1a1630c86850bc212ec20c42cb85960922594c00b000e3a2208bc1171b0d1dee02c81490ef61a2a312c37f0c4a1582563cd8704ba022c001477b8d820382395c4031aa91a6634c87b28d0b18642f243a788062e720d1ceb51bd6068c706818d02ee08841788f13061d06966da81a502ee3bb40ba41279e263712074c0e9024d04262f385df051e3972015c109188200ac7f68685074e01643bd43a7874e1caa3bdc0e9170d1cae7f786848d0f100c148877b0e3d0e9e2018e33074d1a160158ba28ad7329c2a2ce990ad503a600583bd041235b407480a4805700ac1d3c52517c90e7e160824c824f049c5cb4097873e0e9a015c313158e151404b802b0482101c7ab8b8716da1a147958b488d0b001c05686850726076c03e4685880e090400580071de21cac07d8fc68057025c5c3802b181d025e2a28ac702ca0c4c20a80590e3e025c0b283130d061ad434686e10016001c12084071eae382c3428325019e06440ca839306be03ec699804f1651025e0b283130a8a016434186b50d1a1b8434384150e3e052479b8ac70a16002c0038241080e382c19280cf03220d7c07d80fd012e013c59f4f2b832a03f479545458a8a3fa27c0c0fd019d3cf61b68ea4812f002c0c6818b04aa025a1ddc3bb076e140a719c165062638ca717c1651c5d36be74c80028a8b14945f28f370a8a2e1c0158521189e10046d786e30d263fe46078ba7832e3e022a2cbe50806059479b83e5063e0c4c6d786bb0dc6000c02a8521174e10741278783189e3fe45b682411c1634cc2e485710a892b1e2908c4e8a8b15145634f37821231025b1c05716c53bce0e08e7b83d63822719c0031b5d38761898684812f07ac04b412780163c7410483bd024e02926d7c50b1aab002c5ce438188760e041ad4b9d8e861c7c5ce4ba78806142c005871d0e822e766d78324822f045c1f64b9780160ef478e8d6d041202941768f3c97130dfc21d835a821314940844b7f9d323872084cbe502123bcc29085191fe62e9c5bf8523173e02fc61c4b7f84822e5c0b2840706c63db41928e330e3e1c6c0c88d630eca35545bf80bf18222e2479b8c5896ff2e7473d8b7e9de704247798523186d3bce00585210a32100c2858ba3189a313c1b18ea304821c6c7b68e330e7e303c0c88f43031a09ac62841099fee3fe47f4810d01a6059419f83150a42148c6278c3704820d8c2038ef3064a37a47ab8b490e3e0eac5b68d6302122e1a7fcc51918993fde29185191eee30da7fac40507d53fce5d480bf18ad2e9e5d380bf18a93fc65d18fef817e) (ReplayFast.packedGroup 6 0x39f2231c2c119fd10ce2678463078a0d04387874708653b1e26e83d10a053ade2718eb687770de4298851d088e16d41ad8355000a002c4fb83bb07f9242618d890898f711d463d4deda04e0fa2687c133025a0b14763453f8a7e37b23b6c50f037a3b2c0dd45c78c22171c3b6854e889714dc2258d0f06ee113c281507d9e5606ea779ce271de627023a4c7490f5d3c467888178a0f7013c02483e10715416e096905b026134ce6998fcc8ebb1d742a750798846372c19240eb81d604ca83bcddb091a389c1548d450261112e018835884d71434225826b1cb141be224906ea0eb17243ab85448ab315641fe5073a0e62eec2248c78a0e7111c2258bb0a0e3019c65d506f8a1a0ff401885589a170d7479a8d0a9ddf0c5c02b868a828708947774123858e130c0a18e4f024538fe1188e3e8c7b0abc31e8ce88dfb19c437e81f4a0db12bc15f81389b57009c696837b1b5541ae15582eb037541a629385b11b35364617c8680860f10346c88d7909fe13dc1a4852307460cf46cd8005002e14442db85b5077e082427f834909ee13f422d83bf20d2394405d8595060e1a02834c09d013d364619b8335000e14341fd4d7987ea0fdc2868d90996f14744fb8cb71e4e00141498d791af5359619e8d650669384e29b8e12a0cf11b4281506585d239f2831c31d09be123a43ec00d001e13ac27180f08acb143c289856490b70a9418745bf90b6214c2df887c90b7170c2de885a9eb70afc7ad506189aa417e1e286969a8f12bc6fa8d468ab7156c39e478189961e02757c2d11d5d41762708160961b266c47080c71451266e06580c511d5128e2518b0d132e12744cd4b0d893e12944d144a3895212b42518b0ca0b70bb40b1415f81c613b40af50598e46348282bc4b907b2140a76ac4a1099618d476a505581ae03fa221c5b508860ff2775c4a10cb9390666e86431ec5353616082eb061d062e10181bf0a7234741748e40824f0074019853f031637b47758d4d05e2049a760c40b0a0507de0fb830f05463b02817c315205e36da7ffc4111ffd02760ab8151013a06fc75082aa8d8714b428c86c29f9314dc6724eb98c520e3c226835c97b305440774ba5974210a45d24b4397b206540cd8c129683065c5a0836316852d1e59a8fc916652d1661a8b45168e0d8c5a64c359d720da41b68c34a0a7065c5a6505194221294503404386ca010a827c3b50a05405673f871e980f40540b04bf797ee2fcc2038c06a09b090462d4d2b858604c20d8cd2b036135f6231871087771374258840b0776140c67d8d7c99fb03c407c847719f9412e014815101e13eae0188faaa093060c66480e09f5b1c5c7838e449eff130c169814096632cc41208b4e870b0f441c283389e8b138c19c83d11d6d3a5e1fc8fad07f934562d884111a29387e18e85b719b9345674b83f89987330c1a343d387a60f7c68a4d878012145a2ebc2c1061d155e258850b0a06401426e860d208a0d5414485571e891566285835d09ba3cd41fc81191efd09ae285802f04d6063430585590526175c23a863095ef361c70f825c8ad72c7c590863715ed077e0ef82311a990c9e189856b064d411e0788cfd850e042a460c0bf002e0dec224835706b6142c288904319ea388c46083d1081633f2666c5311999411629d8606a087142c1a583389abb14ac6ae50418632148c28b4333800e0cca81fc00b00953f6e18983931fb540f629b8e1099c71484671503b862636ba81cc42b205940de0628932a01f07548074117862e045a81ac0570d1940ce2d883f8a063060c6618344a05b0c5c8164fd38d1a3f4a817cc9d0ec140b681383eca057259c45480c912dd26be18a89ae86670ccc1fd50298a4e0c6477149f786f227da813cdaf0e8526be6d789aea04b16cc6fb500b8a7237da703c6111c0d3a6634686e09c773a6471d4f959d32402a7b9ce991f291b1674c86c4822f3a6408b4edf9d323dca3bdce990ef5105674c841499473a646514dfd9d3237f26b1ce991ac5327e74c8c9e8ec73a643b1468f9d321a3a3afce990ebd1a0e74c86828d173a6434547679d321d9a657ce99195d1d8674c8760912f00f444b468d9d321a3270ece991c39257e76f8ce106f2257c775502388ee041a810c51d0acd407e76f862ea03b18bc72e847507f11db63b2876ca037063c01281b4a0330e2c1c780171a2108be11780baa02f11ac25d8502a02b0bcc07a815ca027008c077501187a22f3e1d484bf0afd1d6e5e7875b18e5403e29281749e83142c2be4f1587b60ea240ec81d0021205e40b80109a9b14ac0ba473585e6048427084b702be353439a4e6d898605125e6c3211799363613682710a7a062a1f1c3e31e291cd60738010881f103c7fe46f78c220db470343c9832e0d8c6c68e6d068637a439084a5195a05bc15a8f4100c20f220e3c6f3038d0f261e4821b07321cd437b81c6a01b06641b48e7299ff0a0c67f500b862e1a32738c5a71ce1402632f8f330c9e137c25884908f4710147058d0d196203442e58217057a071c3d18d4684cf082c133500781d20042484c5310a2d230e4618908a00b12c426f8502a0070654663ccc702dd3cae1038f2a979b2f34636cc67090231b25e0cbc1180b30142408bfc9dd700747754c1f8966125260ed003183a101460f5003880e100c6174fd9813e3f640515001855e)))) (q (q (ReplayFast.packedGroup 6 0x23e44728939126224bc10982e5056a05ac13b88931ca2016c3c281c884ef0f0c109827d0112019c6ff830084b309644ca80c911650966065903683870b9438640f78a6a227c48588d3123a225c4b288ed0a22142c2ce85890aea15dc2c3858b0a6e14e419a817301ee13f427c846f0386281450a88d913b227944e68a11078e0b94268821104fe0ad46b786870e921ecc4f989e90cde0a24319848f092a030480e41c3913e242c4b288ed0c1e070c4f080c911a908e6179830e83870f1c2528239038628644e789db13ce283417284d50f01070e25283c704b2070c1a089cb141e275c4f182b5042209fc3a441c38642318c5f78c651832152c3b886e30d26070a12cc4cf09a2283a0e1c4a506420f1c2fd875302da17a40b782b503860dc412c8da08473129419083c711a2235c46688dd119e236c26a8211056a0b941a0871304722fba07bc89f121623b431786291bce0c2413b86630a06248c1e384c512ca1b4c2fd805b028a03dc06480cb114d1b4e26286d3142a27644f289cd056a08444b1871292cb119423488d892c712944f489f309b61a1c8284923898a1b4c50289e113aa280c4e489f1141611941e28211056a1a1c3898a0709b627a248ec535121611e42ba85372031234e29a88ed0a1608c42bb85391131225e44b857513f1225e29a889f11a6242c4fe846711da12942c485770b0e162c44b490b8ba63e32476c28f0baa18aa44fc47b052a18ba44cc2930366375c0d64897938e27ec50089d313be234c26a83c305ca1e06108827f0add1d2617284d10e251b4e4e882e105be2772320c3c708ca129411e87128bf7129423287530e620e6a2e6c70b038b1d640e245c597b62f7c1b18bdc8adf0ad4389453f8a7e225c44f453f807600e449942d9942a05f4573429b844e3a7a08ac115053615bc726411585360b6428685ad0b6a17ec2fc85fd1d5e0452251c4d1027110d65fb904d032e066c60e89ad166104e61e38d08822b15dc4b08f4b0cce13f425d84c319e218c408a8b0d2055045633384bb0986045407b813912ca03244534139819604e20e3c2e119a904e606288d8822b15d42bb8f630cce126c25d84c3094609dc0b982170b8a045415a816b027201a40e487590e160b8406580c5124504e60b582b5042e04e45fb89910d0e268209cc16b09fa13dc6b283a3067a14fc6b68d2d000a001c1f185cd01ea019c82d8bc1113104562f581151312261c4c288ad12f6132c23083e705c2036433887490869045613b83050bd60aec03481c7027204341558969022a35bc06387b3158a132c3384115922e045448541c7838e1b4a2e2c5c515962634063891a8b8b17144d380c9117d171606580c512a1128e251899f1572032c58844a3894617122e6c16b16622da40cc8b648b8b28944cd896c8947128c2e68981133217144c745cd8b9a2ac4063890e8b9b0aec2e680cb1615173634380cb15c1171615a86868947085c4f08a050196258a16cc56f0a2d0a6e2b7829b0c56173428b429b8ade1954307830904ee0a541478293051215d42bb851702e617347fb862909fa117c23784750cce3d8419a86330c8216dc32184a30b8a0a6c54f89eb155a2ae456a8a9115a20ac416c8217078e127c263871285371e0414d8ae7019224a23c0ca150192237214dc21702d61e0414d8afb15da2bfc57e8af107ce0c845f9429b85b22f845f5829b080e04340628f7f134d1e0649c894112a20c845f045c591da17143c082b509a225c410b868712e62b6c064891c92e70b74715900092e325c433787b10f6635bc108897313d327a424f84a5142527a6504849d140925ce34b9061078e280c2c889d492e30b7417089ec8f0313444b4866f0f621e044f489e1093e25ae1e386968f03085c26889690cde1ecc6b782b1121600f43c0496985ba0b84541478189a219bc3d787b30d9235bc07f82b101b22a0a2e2c781042e17145668ab31532132c24f83c705ba0ac4389478193ea281c8288a1705c20f1c3c045c582d62f845f58be708020fa471b85c491db23b45538b07019224d2476c4d111da2a1454989df05c20ac410b8ce891db23b44f789fd12d627fa476c2b5042e05ac4b488ed0d0e2b724b4c68715bd23b626883e7181217c456c82dd0c79128e4b488ed161a128a4b4ca5914aa29245218a5307ce0c8461c48ed91da28cc51e8a3f12d62902476c96911da29340648a2a92d325c4736805b12d125c65228a47146a25ae1f385f118b125a626883c712d228dc52782e10be2127c6844969878e0e6c2528fe4894725a44b6896b12e6128c4b882e1078e13442f88d088cdb0b9c33641b1836241b26eac4b3091e16bc6ea41a5803a069284bc4fb0a02115a84acff70c52102c67a4eed8b5e14847765093862e1512326c5af0c9942462088ffc9e270c5428445598a1a156242cc24f10b107f60fe818f1e263532847c3fd07f64236220840d0a0538e620282411c71422e28585110bc942261b190791ae5421e28e835b06b20e1428e8eb68667149c20885b1066a0ccc67a4d59a0b235641628144a10b00a4659504f8772413a6d8c35f1b62107a841c4db092942061b18db69b9316dc18e8dc8a0ff100c6314ced8a0233b2813c007000a3b2e29d844707fa395e1fc870586ba3cd426e84b11dfa140a14dc2af1cae1c1414d4301842e0ad41804cff85d6) (ReplayFast.packedGroup 6 0xc845a3803b0f85094e004807d001a013418c831d0392143c0bc831b0a26227c6f3818d19f208e40e181c504ed08e612c884e829b053c01c831b06320e2c00680090466053444f907b1b4e3f7c05d414d8466085c27b8213058e045433380390a2a144c30e867b00a20ba4175860d09c6166a08ac65f0426191c10b8677098a00e418c831d0392053c18d838b0aea002428781230aee05e4006862912c218c42f5907b05120454427885310a2217c4268465078e129411c4115801a144c0c6831d0632053408a843508ca20b44f4883710520f1c11cc2e11a11085e01c8577063215d428184c3063a0724091814f06360e2c11c8217105e032c3ff4239801201fc427885310a220e4402832100d2336210bc03906320c740e48503098615dc10b883f0196200210bc0390aee0c642ba80090a06130c03f831d0392048c287817902d6085c437880b00d22d9a10bc50300720c74004850f024615dc0bc816b0632198c5fb42138aee06f20e4c5d30976105a0a7c577024600e4006850f0a260a4c1188cf1113218bc028820b029e063a0e2c1c3038a05ac429832110a1071641f83211079070e417832110590676007876882e70c6418d8b44829f0a2409180390a1e08c4028857704d2226208ac319063620fc08a882e829b0c7418c851310ce10d4415414b90161fbc0628852824700e4004850f059a0a3c7a585d90baa23b44b0863108de11e42ba8577024605d4129412388be13e427e85eb0c660c7428a831b0a2608c4187867319a60b5c17882e905e6166c3298ced0922020408681230296221c2698826829713cc2788d0709a22082091c00d001e00240a5814f029a21ec40e888102461fba0a7c00d001e0024434881710da048c3f2414d894a0f1c6848887104e1ff406b814e829721c43f4881910ea048e06b866d0d32052a08ac16b04ed03de11881ac80a319941874039822a142c29a88ed1216234c48e80f7053616242ba85770b0e162c29b8539066a05cc01c80510246070c0a68a25146228a4513821300b6031c67c8966829b23b4485819d08d20a040e282e50192291452583c709aa05343898753056e1cc44b7839919f10536172849b093e12b4527896f024a3dfc51c810d024240044d486d7012205320e2c0c914a5070e09188ed121606740e1816b0b8a03240e2890b05b20a243158665061e0ba40dc41c5856a0b940e28f5e838700f42348281121623b444f81c315622b2c55d83c705ca13540e484f50e261b2c15d82b101fe261454b80d31efe09f408f8fa31585072624d849f095a2b144c2812519f22a5c02d82b11f1d070e234828111da085c36386c90d961cbc0e18ab9073601a40e441c383860aec15881c907362abc4c08a95078a13d42618125093a2ad210bc03d08d20a0448588ed018e03fc06981c9042e2b045578983078e3dfc2fd827d09a22af210bc46901fe034c48588ed042e0b4c7bf827d0602084c55980d920aa2a1c4d8828904710c061e28ab915a2133c2fd427d88de116c22c862909b603047fe4213878a084a10bc3c513022634109c4d50bf5072602d8cf9130626344c084a506420f1c26a87530e620e52091c8ed1216067409181c914d6298c52f8a61078e13542fd805b00d233e44ba41c988d20a04485816b056a032453a8a7f14ee03144bc82d30986051402d81c90dea1d64830870b093e0b7453d812514d9067610b82130247287c0648a1a80a3227c02882170426237a028c90b11da227c02888ff11e6241c47d88df11fa119413e83c7094a13542b785fb05c20b7403488f511ee22ac1448d0080a3242c476889f00a209dc0ce816b11ce048c475419d9226067448742778d0e2d1c1b6836517f506761e383210d0e048c0b5891b122213542fd805b00ce02ec448412391c223c4474827d05ca13543204051921623b444f8051033a238447388eb11e223a413e83c708ca129417284d50bf61c4c02d82b7055e02dc45488e30042048a0cec90b11da227c0ce89131236243c48883c709aa17ec028805b00d202dc23388ac833b227c13e82b502d617140be8301033a09dc4a8430182d60ad413e889f128209de17285cc833b119444f83c7064212945f7819d1252252414483411cba255a0cec2e51c5a1d2438984c509aa251449088c508de176a01cc8d30a1614d4476829b0aee05cc48e890b0aea14dc2c585870b1203dc44f85110c1e00e401b827704fa14fc18088f911ca24cc49c8931125e0ad40b584a509aa0f0c172889f03861c4c377845f033a379c0be891e8a7f085c1098a1c8603227c476890b04ee0c040648b008603227c476890b04ee032418044f589aa13d2180c051147a0c0402d8069016e2654233c02105a6130c727804e84ef2a944868a5d155a288c5518aa108ce0a0410982e50786135425287110e261cbc15682bb12fe0e64736403984ee2a944868a5d155a2a8c550846707861354252871109ea1cbc3598039113639441ccc05b073100e610980391ba109de2ce82770bd2152c0b5853f167a2cec59a85490ede1c946db8f69068a2ce46ee8b2e8a7f032429f468796662fd40cc8bda8bd3394402d854b042e0c022a5c0c914790dc67b487251e250c0613e82b502d6072437a86f30e660c045848b0516060f0c252839886031a441728a7314de29c423384a50786135434b427784fa)) (q (ReplayFast.packedGroup 6 0xb5c17282711356039e07380f282472c6c5268ac3163a252c53c8b19057a09fc1728211099618d467440ff89f213f424740f3846214842f385110b36161427e80f3024a06d2079c4fd19da38a466083a8816f08c408f85851d7601cc2c8820b030e0c3c156812f036a04d405b8ddf02c602f407a40b79c3203cc05b8aa515762a2c4618acb068217c45d940b7806e052c05b805b00ea123c0a7827f024603fc363879d018a269477589a2829f24cc4a188c7116e1b444a6414b8096004c00b83a882730d041e283b0826b2c6c58e8b07162a0f1476a848f163104be2c281258ee60bec1d4412381ae03644dd411f8462163c76d807380ee063c002817880a30a4c6788f4f0c5d011601d82930ae60144022845f079e33c2028c2930ab63b8c6704045846215e42b9803b052600e409285bb008a048c2f38eed0a2216b42d8862f1cba13f427c889f00e6047c028812f15922ac45528ac3130a0afc32e83c70f4a1a5c26884cf1596163455d412f8af204bc09a8951129e24cc45b894b127624ac31b84d1078e351a09ac57900a204d40a282af0cba1e6c6738139018a268209cc0c5134e0b7431b84d10cdd04d6028899315f62bbc57a8af915d60adc268865d078e1e746be412f80a208c42c6858f040a3b6c03b848f02d204bc09a813915de2bd44df8af314da035c26b4139855e04e437f87a10cba051606289a482730abc13f8242826b253c463892b0c76253208fc1230bce0a4c8328cff0a22047a091c2930b9e11d466b862e822b2b2455889b3154a2b2c25584d90271011609285bb046215e42b9803b052600e41ff85e7066a3bb428885ad0b62227c3178e5d09fa13e40228073022a33fc832811f9dae01de80d81ac80e70b3c0a282fb00e601dc0a5903f0369045608a80cb07fe0144063890f1232243448a8f5b078e0c843d087a50d2e1d142138408822b0ffc028811f02463b6c08a84d1026a26044c5897f115a25f41e382b31ea635f209ac0c907fe014445a88b3117a0f1c6fa8d3a8247047c09185f1022a0814247812f02e6032445d88bd114a18ec4584123915e03244bd40458526049401c82310ae60ffc2f385ad0c5e13e427e8e5d113e16c42888eed0af20cd409182d703c60c3c73e81ad036a0b3c012814f1d7601140258007091e04c46038134829f08c416b830f059e13e43408e7d038a053c06580c711e60b9448d414f822a0b74172897682470a4c09280390ae60ffc2f385ad0c5e13e477681231db600e42b9812507fe179c28885ad05263974091814d0c5e419478e814e826b04d40e141c59ff6079464c414f99da166c0ec8ffa829b386420f827282970bec03b81ad1c3606d20a0c3ff00a2050406580c7029d05061ff8051022a047c05d814b078e260406488b482470a4c0928039046215cc1ff85e70b5a18bc27c84fd1cba227c2d885111dda15e419a81230d0208141778303091e04d40a0812f028a0bec78b814c82830a4c31784fd09f2123c44f8141038705cc06488bb116a2f344594173930226245e6897e826b04d409780cb018e243c48b8bcd1219048e27c84fd046215e42b983ff066a123c09140458462353c022814d016d048e0918037042e05cc10981ff038a070c11c41ff846607fc2658d3b0f5219c2119c23901922b441198aac8473255c49c823387ce0c846374213842e05cc119821312b6032456a421383fe34ec3cd8ce70ce203241094233842e071459341258ae600ec149803912c218ac318853508de335c2fc85fd0249085e24e84a7094a2c4a109c4d112a507fe0ff814f829e24520ffc1c909e60f1c3388aa7150a2aa43d783e701b23d1a0e4c0bb1a12132c56641c5838a07240648d09078e2aaa0e4c955007a02ea0e2c4cb09a22c920e1c0c915ad05ce0b98ab9019225020b9c173156e032449f417382e62ad4064893c82e7132c31a86710f5a1ebc3ce86c90cb634ec17f8ab3121e2a1c06c80fe829722cc064897e824b08c42bc8123024a01140a68d531d76052a0a7c90f121a128c48d414d85f607a40ff81ac824b15e41188123024a00940a5ced701ed049602580151a3a06b2091c1b3036a386475d81e3041633b42cd411f930e032445c4115917e03244c640bb89a23422028c0510176129c254899c817701444cb84af161d014625284ab095a269201ec93f078e24da01dc2930462003401d80390af201441818ed70079014611881d9061d00f60c581ac8077143c1188e9d113100e601c85130a1e0034091857704260b1c01d82930462226418782e91f4d00ee0918039001e002401d847908f611d423784fd042615d4287857702f20c74006804f00a208cc6d380bb00fe3dfc092811f209600f4427883b1056219c3f2886910d6205c0b580d707ce2e6a01ec03b0072002423d8479001a00f2028c03b08f611e401c8009024611d42ba857700fa33e411c800d001200f602781728077084c01c83190aea002428781230aee05e418e800d06360e2c0a781c9042e04540a6804d00fa070c7298cf9029608e401d803d1bcd00ee0068513031a00ec3eb80c70ffd00f610b84f704260b1c08a86670c3a0ba42d3805080770c6418d827700762d045aa403b807600f43db41c3801a002402684f7058e199c18c831d0392094c30e810b001201f4006804d0a1e05e418c831b19f2052c11c81c3038a) (q (ReplayFast.packedGroup 6 0xf1c54980c9858a0502062c4a7019234ec3cd87a519ce1a5c33882e511f20f1c47d40bb89a2036c47f8a7314c629d425583c71afa02ec3ce82e705ba196c4d58a6d018a18d473282c51345036e17286710f621ecc07982111ade1bf4040816301b609fc08a40db9276036c49940f3948a28f406dc4ab12d500f6028846f08f202ac70c817b052618ac073809909a203fc29a85eb08f611d427c80db0b3633b4040811f007a29440798a7c823f28bc53480f385ca084437e403d80a2117c23a847b08f20a4c31585eb01ce026427c80ab01b608c429a80ff00e617f466b85710192253c49f8905007a129417280ba81b705ec0c2820b041a03cc170813502e61ebc48c870104f2098406980db02c6232a079cae5124e032454740ab84620a4c07b852511310266149862b01fe014423d84750132257456b80c916450266149862b01ce03fc028847908f611d422f809912a224e448d84a70b8634ec3d087a50e521d14055859103722522055c2930c5603fc028847b08f224e423a89510a6a117c11880730bfa335c6fb85230ae23a9c0d68941006e3c341908707081210ac5d74099852618ac07380ff0a6a014423c847508be08c404c80f314a62c2456580ab00e629fc2fe821119ae37dc2b88ea7035a2c440128f0d04d212ac1e3830f023e131c2698b21138a399439a82d4823f09fc38982db15f6031416289a68157014423c847501fe2c242f5845f09f213f42c88b1701562c8408f84ab162215c466b8e4d0b6a123a08fc3c50682133c6be870f0f3a1d1c32d84310c660f9424740ab878a133c250870f0e6e04e204cc2930c5603fc2f5805108f2117c27c84fd094e03245188aad057a02642c88ac1099e0d041e28d7d0e1e1e743a3865b086218cc1f283e7091e2b5204cc2930c5603fc11880c91462014423c8aad0a6a13e42cd8a6b042201cc2fe8cd71bee148c2b88ea7035a2ae401b817b1e1a09a41e3830f015626e404c82db153e0b14063898c81570c8406b8b9e8133058c040809903ea227437d86b1015501ce149862b1d561434039889881cf03fc028847b08ea11bc073812f163903fe29a8231052617e4300858f1bee01da073c05108f211ec23a846f08be13e427e80ff01ce061c58d40e780a213f427c845f08de11d423d847901fe19a429a85eb0462047c0a281eb029e03cc5268ac30246084413f870919ce19c433584d90c6618dc4e180e715e9053e118805108de11d429a811f0bd6117c27c84fd094e032451582bd0422053c27984d9039226d40c4865b0f5219aa0c4c6330c6e039c54c414f80a211e42378aa70bd6117c3388d090f660f1c6b78ab304f615c454685fd19ad05160a284a701922a9c5328591157a13541e28d08828b08c40798a4d15862c1c53c827f0b222c5426a83c519a234243d984ab095e35bc58589a1043215c4451889900ea08341f1411f85260b5c17082e5061e05140648ae3023e29e20a2ca8d14ca047e2fe8df7193103fe4a58915126a255469d84a70f361e9467380ff05ca41844808591128903fe2f586710cd6136426586330c6e23244a9892d01cf39940948e59092502de118803b00a211e423d847508de117c27c8045052600e4290861b0bce3bb444c85110b62047c05b80e7025e053c48a893512aa34ec253879b0f4a339c0c4859101fe24040a28952831341844a2414f8b7604bc0a7818781922b3a0a7c45f094e03245158aa7057a061c3cd87a519ce418455e859101fe2994566814585ca132c31a866e825f2b44064895681cf00e4149803b008a08c4028846f08ea11ec23c861b0a42226405b84f91dda179c288811f0b0a0e4c70c817b0b6216ec22f84fd0c1e16740738591030a082c106830f055a04bc0a78189028a123c5934145894e061c06481450f4a2b040dcc4cf20bd062618782ad02e606240dc848f15d106e6253818701921e948308a888313032454241738be20b8413d80d9026a1c0c130414f829e05cc3cd8187091e25620c3c4a70cb905ce6738135091e24920a7c48f12b5052e39b83b0826b17c40e3412f861e0ab424e83e7025e04d40a58937124e251c2f8834118fd052e0a580c9155610cc55f414b81a6035c06c8163137904d656b80c912b904be26383e7093a064409a40e78b0a0e4c0bd845f0322166c03980ff01ce12741f384c7024a04bc09aceeb0f421e943a28409026a051434b836106d631f20a2caad019224e209ac4c70c6a320464b869706ce154477d8da2825f04bc0dc8d011c7904be06481b91a02032c45e4125855a0c3c1748125025e0ad41578a3a825f049451782b11539049615e82b905662882073c0e7024a0af415c8a2c824b295c15a8ad281cf039c5408959164e295c56982e5042209fc6f9870881cf129c32e879b0df2039c5338ad5145a0b9410881f5010233b2073c0c91206256c47782e5042207c205bc23109f2148477685e70a22047c70c85b10b76117c27e80b7030a062407f812301e6039c527894d163e2b145908a7b04fe134417282111ade33a43d3856b1eb634044d140f381e6294415a8ac881e70af415c8a2881cf039c4a880f3129d039e2dd812514a62c8c5658a7f1dd609fc10887a71ade0b5c171827101ce2712092c4c7046203cc5288ac914fa09fc17282110c7a2be4680814481e7131c2dd86351dd61e6c6738e150cde) (ReplayFast.packedGroup 6 0x3f43fa8d2517fa10ec644842301ba1f4c35e8cad070a321c03a82050ff617b43f080ab01d90e1618b86111c1632140c885310acd0e0618983171e0210dc633437f8c8624221becc89088231e21b7c6bb1aea40ba1b5c3191a310d9e0ea8d2886c3104403a43438a4616dc1d0840d090a366a1a0c4071eaa1512193c5b70a06122422283fc831f3c140c742eb8a623cd4175835a864339c46d943038c063b6a180c4b908310bfe28f81d285f713e426d839106a90be6203832685d70dfc281425b84b63cac31081ab1e71096e7a8867b0cfa3c1c12d830f05261b0a0cfc19f03420c3a0bbc19f034214a40bb8247061d0b9e1148ac685cb3ed46ba8ef483fb07f42248ce51c223a5a170c0471cbd02be18781f9004202bc7ec42dd9d420c3a16dc71d0e8236c419242d98eaa32b41b6819b1ef23c3a16bcd691ae10b56015850d0e4a1c7483c8344804b00940c542d3868615341d58796859b0c3c7958e42859700ac28780151c350af601582bc8593003468e42bf885210140da40e1829210ac07042bd888e156215cc6e10dd63e0a15bce991b01029601480a485670c6c682428d851a042a158c3dd016909462368456811f1464128408d8a52347a045c315011641240708e670d82023c345408b862a022c3938347012202347e9408b8d2639fc0458182855f17042fb42ad86ee10dc1ad402b8a4600aa152ce0b0f56362a150c4711c510a6e18b8c4a851f312c140c48118a509fe6fd8377020d09f62648fe5072d05767348e9102b909ee02a868a84f306544f242779f8a3fd2015c02b186d09c60c48c0a8227090470586e10d721d042028ff501a2044c7ca4269a0d606f2133c6111b5a35820fac4732009049626e81f5024a12cc3a840df81be33240c14261837e3a340fc425b8a263eb212cc50d0aad094e80480748493146c342403b891a00ea121c02d200d06e60dc8d2883173ab40c540398aba00e211cc00720ed08ce2089068844b14946aa415f85e6057a10ec0bd2095086628e8384842f009c46041df803a077a109c5371b5108462968716841b137460f41a3802a068a055c3bd0155082e2da902683ff12cc76341fd817e41ba0fac47320ad07c629c826683c7009c1c041c9862a3b7a0e3c37d0aa9071630584e50c11070e7688db5002106e600e852b1a2217742c241b5862e37b20d8c00b000e01462988050831f18343048fb1212e139c2378502831314e40058e871a39061e0da81af050a37820c2c3cb0a8e08743bc836e82e714dc20f4139849e04e20b1c2490bc9053e27184e50b3505162028407187105062018f72827306bc14b4129988e09045f14123989210ac62c412184be2e9207bc4891b1d01d677680750b5e148432f85df051e03da08fc4fd0a020ea207bc2c9039e0c3c152864f037e0be46e240758b5e148432f85df0b7618cc671857f07b6047c18d8319063a03dc03a81290b1a13b409186510cc20ea4281849100b6117c23d8479021a048409c81b110fe031c3fc41399016204440688071012129c32b84cf078a37d2094c65f0b5e193c32684b309c204a424840758b5e148432f85df19c615fc1ed811f06360c7407b800d001e3bb4147813900ea050432782f50c0209c20a0c2c105d23fec71f8d8c8273197c2d780f901e211ec09c864f0b4e118a09cc6010b46379a07bc46f01ee19342ff8d5081ef12cc7dc40759dda16bc290865f0bbe0a3c671857f023e01d409c80f680eb0c7432f85af028201d43278145024a169c1504145801a029405082251a9901d61ed831909660ea418e800d001e163426f864b0142124403a812a828300343268f330b1a0b0417780a5014208941874139863a0c6c22c846f1e7e17fc32640f78a42197c2bf81390b46047c00685130a42197c2bf85af0bbe3bb4147814101ee07f40c7858f0c9d05062d785210cbe177c671857f07b6047c18d8319029e00340048175028a050207bc0090a42197c2bf876d01ed053e23c838a828b013402783e308f6025a0a0c11f0632002467185210cbe15fc1ed85af0bbe3bb4147814109660b2c1d441418a42197c2d785df1dda0a3c7db8f328273047c28985210cbe16bc2ef8eed051e04e427c86770c1a18ba09cc11f0012148432f857f0b5e177c776828f0aba16ac0ba813909be3edc32741398c9a3ccc33c85d6826b1c5444a888d0122223a097c4291741047e29085af0a2e197c2d78123023e193a092c4b309ba1242091ceed0b5e148432f85df0afe0b0414785a710b5047e290865f0b0e15fa08dc53b088e0d5208ad08f01ff122c28140f39e5606fa073c0131951036e00580071d6e0d6a064c5b507f90316240811b1dfd02ee71c86891c6a343205bc52503a502ae0168dc2813700840568fd8813339e46678e0a80e714c41bc851d0ac2189430f8475196d01a60cc836908563ed46b3872104b6095c34d8cad0eaa010465d816f0a9a086469b82b50d2901461bc9086808b0c7478c403d8a4e345201dc31d20ee0aa44e080110266026c17b8e84807300e401d8045016e02ac101803d015605ec149862b01ce026426880ff0a6a17ac028847908f611d4237845f09f208c40398f0d0bfa04941348cd7061e15c405d80c501920b9416e8a1b14ba297c52d83c70bf60b1403489748193129c26886711a121eb43ce865b0c6e036c0648a9481b7))))) (q (q (q (ReplayFast.packedGroup 6 0x31cc1c9831300020644020806d0d3e1a8410d86a90d5a1dbc035854f09520aec0a68eb3075633ec04980950f921334171811109061d3c3a68d6f0e8a1854204414d832202d418b835f16b60e841c080410d421bac000839316ea01b40e08f85184904961d082b1016a0e043e58317190a018c18a8c7300ca38643df83950a8e1ef40d782930a56007469281b30bb208a40bc40ff83321ef205ac06500c60e7403280b5027e03fc20580db1c3203040488c0f0782045424584430a2231446fd841f029a2d248118ba301fa097c3f040ff81b603041fc833b0a22380206dc0c101220f64194837701fe0fda067c39d00c902d618a8c4100c601941d080b5019e036c25984dd19e60e1206dc5b50a760f442cf83f500560ca406d40cf80ca02d406783790709033e03280b5024a033c29b827f0709033e03280b5074204940ae8b81069e14dc1c28dfb06ee352c1cd8629019d0d3e1d08b93171e019427c84eb09ba0e6c3148b910c220eca0aec06502ba0d2e29b8dfa82bb02d41d08065024a0e5c1958329065a0d2c1a68cfb07ee05741cd8ff707960d3c5d183cf076218441ab43b1876222121e7c0fd16b90f2e18b87f50fa60f1c0a48bd717a618445ea43c797762edc3088bb8872f02d4032838587a214dc1dc835b0782002c0488750816b02d4791435781fa2d82067c3a1165a2e3c5c98b81019e2e4205ac065199a3acc09283d906560ca4196837b016a002c68940d981b2035c40a40b580ca0e847f7809107f20fdc3a885110b6a137c1399095074a02d42c9857506ae2e4c6488b61072e2dea1abc3a1070a313c3088331171e2d740538b76824b112405f8031024a33941ab851106520fe2092c0bf089205cc194812507ed0f0e0318d7a878312e476043b79b6634a21d9c8850fea0ec606b88228747007411243a1862a31041cfc0631ad9024625984b907ed022604880890f75021e3e38877010e207a1cdc4110b620fd21ccc3fd07ee16c42104397814e0cc21cac7cb0f7e150c3e64391800a35ea1c2c88b110a17c4432437f9a523b141cf437d8056145a1a9c3d9071506660cd819917fa049c61243518982416a13ec27d10350cc619887c48467149c2d88109097e12d4119434f977203f45af4333881a0e8a198c7cd0b7a1f3a13ec8230b7a2092117c37519ea0cd400283d11b090616003802b19e9052e1bc833281bb14c46c440678a62387a031c06300cb0c4c61b4063862e04fc0318065073a0e8428184411895019609f852300c634b4032833506f20dd414d84490882111c28180670b62198c0844067866a3fdc730833d00360d7c3bf8067030a052c0cd8c8d176e090407e80dd0fb9061659b8b6116be2d74120861110b1019e0338b3716c22d7c0a38b5c80cf019c0a5cc0117fe2e6460180cf8c2203f43fa4067819e019c5dc8bb7028f0dfc705406781fa3a943f387d50d3a08bc36e87b502da382c0338b78819f0c548398c91136e3a92032c523027e34b40318311062e051c19c834f06ea3f548468b5b00ca104c272844f0c9a2ed48118c8b01fa1fc43fd86350ba21fda032c06500b604fc291814706720dd47ea8379069e033c1888317190e06140a58f491df1052e02d8313062a222443c887309920f0c1cb814b0e59061609f8523028e0ce41bc8317190a34b45ad83751faa033c03183130c2618446448453089a2ed4281849b204603f43f587e70fe20f0c13e4065827e148c0a3833906ea3f541bc834f019e34b40318311062e06144af83310a06126c20684bd16ea2d6c6428c8706a218446448453204a2ed481181b901fa3cec3e880650fcd0d461898317111221e4439880f09920f0c1ca81370e961cb2198c13f06260c5c18a84c5089a13941be844116ea2d6c6428c870c22222443c8873093e0f0c7b3839510961cb46ec87370f9a029c1d94185827e148c0a3833906ea0de41a7835106be033c6968063062e0c542828185089a0df42208eb916ea2ff45ad8c85190e066c308854f10e620cc3b8822f0dc641c43e6418587fe0c4418b8503081a2dd45fe8b5b190a321c0cd82411c161b74370869d0d7201047528cb107022ed46908bd0828f033c00283311b8604fa067c523027e0d246a18d99066a033c1ea818507ae0f0427f835306260e143e087b9095a0e5439987a500c6051c20d83ef1b0d0e16291813f0692366419a80cf076e0d4c696831107020fbc28b4381862e2dd45ad80a71719051e2dd83111eb617443e740cf8a4604fc1a4833507fe378c6cc8d4309c60eac6968063062e3f542098503202e103425e8b7517fa2d6c6438241028e033c6864147800e000418b86dd0dc21aac35c8f8119622ed45e8812d0e46051c5c680a701250dfe308875c830b351467c8582827f0c54620406580ca1ed206ec77f049d018e1898317062a140422f846d08de11ac23883810a460cec6cc8d25066a005c06e8b7316ae31cc21c8bb101fa1fb43f1813f0b62177c2ba857b19f21fcc3ec87d1030a018c3ea822f0f6904fe3fa831518ee170412787dc81bb0e04235846d0a460cd419d8017000e3664238846f09f213f418b8437087a10ec5ad8c89176a03f43f687f501ba04fc2478dd5190e18442de8c8506fe1fda09fc147062e1fc46878bd1027e04443e840dd88de11c418b838108da11ac19d8523086e10f45da801716b6) (ReplayFast.packedGroup 6 0xdde371831686df06e422385b50b3e0fe42058de509be00ca1aec02119650d6e2da904086b31cfc1944357994e0c4a1aac31d0b6a3372067c4470b6a167c74b80cf07f10d3e15886ea819f1c146f28027019d0d36192825b0e3d07ee6c381fa86830c0c1d38312800300041a042b780020ada13dc00104f50d2e0008f4c8693000481a433b800238ea19cc0010d890cde000877a8667000420a43318002328a197c0011ead0cb6000875e86570004341432980021a2a18bc0010ecd0c560008cae862700042a2431180021422181c0010ec1096e0008dae82e300040b841fb9d1e00342d98519121219cc2d1872b1ea2082410381fb19da159412d838c85ff06ac02442fb9ad63e82106c1911c8d052e1bc851d1ffe10440a58d83041a0cd217bcf2719de01cc31642e3885240b2165c4111fde42441199082857b0e9419981db0db63d842c242bb802e009c6fd837b1e8a0d620e1c0011f3106e60dc81c28303097c0c042b180021a32157c0bf04e506060c1818103d606447a88f390cd2183c2fa419988920662152c0310892388c05f8e568537065c117428d8b4614643248645197a3d42044c2031ea20224722427d8a721e4a077c0ef1d9203d210cc5a304063c9413e8219077d0a26214836e84ff10a4675427d8cf63d42135c4050482382c1528def0dbe17bc7cf4259885a097c74d8cc91b9d094e216825f1b9e37bc37586e90e821e241578dd283ff1ddc2fb852d0c1e07fa117c0010dcd08b617f8ed10b4607546d28ee51a2e12fc1d4421b8a7a16d418e826b0a2d082e2708cfc83ff32742d083451e4206020fac00120e9070e7ff839b1b2a0ab40ff835c8373111c22084370a4e1044119822f0a0506662d880bf0062395c36c408d863a02320c3c2911ab638920adc52903a504fe28d8908827314bc70f85190b66197c30c879f04a614cc2b385ab08c60b0414586090cea0c3a08cc2110e56183c2f94111890a103a025c47708e6012a083c449017e0fda076c0ed01ef3c1430340d984be022a065c4db20cd014e00080528173330c0c040b5980e03c2044c4e90605021e29c8e94810b10b40058c9d0d7e16841a383ab15ed01b6000868e80cb0b2c0d140018626000461b406383ce023a019c6071fd61832000c13f053600cc0008375076a046a000c29b006616d4223800100da018c015859f04b20fe2031c29b0066082c22383bb000201b419e8339016a02e2019c001053601b4043904f1f92000414d806d010e413c0318eb31a2600cc002800b023100ce000829b00da018c0a68d950c5235b40198085020e021c29b83111a260d540058375065e03dc2818cdb07e6352413985a71da204e45d180650b1e13bc17b830f1e3e056a032c0650fb6211c74180d8810f000414d840d09fe01b40438307096a340c04485910a4615f2064c449017e00c404a40c78216041c14380c88113000414d8033010a01b403288451006032c0638843051a1f6a043c29b081a00040318d13000a3442019c0010536018c044814d030e021c0d780331d6603e46b683b919e61034088833c8173103405c41878536000403680631bc61dfc1ba840d0a063b440ae40b98a7616d430381f5017105761dc8d12822339dc088414d8722367a09ac527082236546a08334824b006c03f408580da005c6968dab06f6009c02690430a1a00ac1eb8085066d046619e850d07f10446002801d1af606ba07fc0bf088a00a40ac8cfc81f300ac2ac40658626019461b40cf89f60bea064c0bf1989024e0ea81b880cb04fc032829a811334b42858dfa80cb01940f580890126142c286802b065e0fe41a48596817314ec2da80c90c0e002c685409383d602240328092816b36541ba806d1fee18c429d820b0b6a0a2419e860d081a342c80280b8812700041ba806d016a024a05cc00b019102d6206850307723b32049c00100c601b46bc833d1b260014288835d09ba38cc2814089800201b429183350672001429b8213211a0d6a043c0631c3206ba042c40d211a03dc08a8e9706a901b62058377030a0cd419b8005023101961cf806d00ca14dc043808508823a42042c537010e084c044837b1a9e2e1c15680010a0610340318d951af2121c25a8093010a02fc04a905d180e0c140854095a08e03e2042cfa50109024e10582bd067902167fb8c4f0662021413e408980c60d6a043c53703d600040028031004e3ffc0198d4f00c6148c2d28d431a2201141af8377069a3fdc206859b2046140c13984ed0126021c5c08b2d17222e145c9825f1c0d021e0f58135010e022406c83c71141024e5c78bb7079e04d2036c1eb00ca0e7c0498005004e353c0dd822d062e32140f5831100da070c0c3409383d60e7c29b8317190a1674000821300c6169c6fd835b01722d6c1af806d0322061c049801d1a460e02036c31716b607ac0cc87bd1bf20e02032c0010a3a0de419c80050785000618b831500ca02d46398063019e00041bc8d7b199a00144fb84b90772140c23a82108003018c18b80b5062a31cc032834b00ca0e9418b80b516b63214031831518e601941d082b1070201b40c880010b3a08c42bc809306be38641db81ae81271534351804080db0c5c18a80b518e603fc032400187420ac403180b507021f1c032812506521f14230832d06560d7c3e5831716ea2d6c6428b8d062a)) (q (ReplayFast.packedGroup 6 0x3ac04d80c117860e541298fcd0d420304007800b000e034c0428b491f7e090c62040859d1a02b40578faf060a070473d8fd8807f03f401f406780ce01a406f80851f9a1a847df408581d2021406e80ea81d3021404d80fb00cf037c03480eb188202140cb806716da0ae4654801b0d423cf461b40858136037c01d839f178501a60348ff11746021404d80df01d203ac07d8c37210a2db207dc0eb0b6e0c745b6826119422d22074c31d01d6016c1cf8bc3091a09ac6ed409b80d2312a042c0df00d203ac0428bc318962e8c11c8c40810b3fc40868c4b174631042db81fd089214ec1fc8c5107fe2e5c7e6871f1ee20d24627806708220a4461b406981be01a4015800f010a2e5c72683e2810b01a407580e9188101a607580fb022e0214004809b063e02040348c4c8137016c04d40fb81d6021406f83951de62f0c02b8c3701f6044a034cb6d01ba006c0348ca91881044e7548066810b03ac04281171746421404d4085810a037c07dcc3701cf100c13a40df80123132042c0eb010a045c620802d196600b410483bd0426044a04dc009189a2db404d8b48810b31045d180eb005a0c6c00880090109026e7798bc300ae08ea042c02d041235b41de80ab087a028c02386cc80cf039c5a44009801200ac0078d2f18a2002407582a9010a3fc462782410056003c697817b00ce06c4620825f085e3f44625824f055e2d2454683f11afd019e015800f1a5e019c04d80de810b00ac0078d2f18a218cc07d81b1188210a46278d8b036a1cec0428fec836b09040da8d8a81f7000c61b40679882019c16d40df986e2d247f88c51085e071a04dc02b001e34bc7f4810d0016001c6258c371fe2314405f842f04be08fc02b8b6d1d1a02bc18281ab01362ca40f580fb01bd08fe11f89af065a02b477842db87aa319a154c6d50013002479480ea828b05142018c5684d7416425e8d5881cf2db40738c4080130ec400442618572071c38e834a847f16dc70f823f04a7015c5b6423f86561ad428c8b6d0742313c03a865f047e0ffc2a98d5f196100260048c4a847f01d432f83ff1fb615f20f7c2b1057104e61c98688822f0c6466541139cbe028a06ecc3716da0d745a4400980122f0c0758ba301ba30dc18c851d1a5e314408b86eb1b9e06546658b4881bb2e8c20180dd1882346c09c8fc306be015c5a48b6d1f423a340d580ae81bb0c6c06e8c4f02260e840ca8b6d03de2d2211dcf950571071e1db8cea836b1ce435a8cad0eae1e8a004c5411ff203ac5e18029001230dc18c8cb31a3234bc5b68b4918a20654777826b0e7e313c06e83a71881002620181c700120c6c620813900ae2db40da8f87169106d67468029015a3ebc0e681b502020bfa0dace8d10b6098209cc403036a39fc70e82b118a21c7c1c986e105720c945a4835f02720bec5b64139865e04e462741c7880634bc62881c7188232fc0da836500ae2d246508b6c838f100c29882db01ba1b843758783189e3e0c1208e0b0b922d240c8860f1b7d06d621481b481d72e1c0e38bc3047e071c0758fe9038e03ac001802b001e002c0038fed186e0144697823b0672314211fcef3189908ee1f18c40847311246e340eb81d6071c5e18b87189a38147e6821186762db20fdc319077d03ae0e38bc303f600ee18e848d1b8e08e4154803b01d600420fdcb870476071c5e181fb189506d620181b483f727041038e271c0a3c7c0fd8b6d0422314402a835f085226ba11dcb870a32312c0e38bc318820c6c2988e4d1cb63144627823b17460ce412f842d04a61d0c3c685f7032206543c3860f169230dc1c190208477310418d8e5b189e393462885311c4e0704620831b04d610141208d0d032a0cc43708b4900aa0b6c68c823e838f071c11d43a98a6e0aea11dc23b170d071e0e383a9038e0f745c38c4b00b2096c015800f1a5e0f8e00187430e4e00ac0038c37076631421eec1c707aa002c0038c3700a231021eac00318950f462db839786ca096c4d7871f0697108c6e58f9683db0d3c6e741c783da2e1a08dc1c702350a36827811a83db08ec1d881ec847f31845b881ef16a507b662581ed170d050e0a1807c83db07b411f828c85cf148c19a428d9bfa3f34626423f847e07b20fdc52f0b6614640fd423f8a3208fc14685b30a5e07ee0fd8d2e851b016462882bf189d08fe28c85af00ea08fc29781fb1a4d08fe6b1874307fe3cb462841ed83da2e1a0f7c31b1c0507b60f681ef04770e5c62641ef98821464484828d0db507b65b68b8705ce0f3c620863307a2326c19d86eb04b6313c62681971c1e0c5c1a581ef03da15b411d823f0d210f4629183190a62037469785a305ed0b9e1e88c3684231b0c173821087a3312c6208b6d08060cbc64d8c4e879f01645b141198f1204621e5cef706550f1e0ca8df0878716041af8db8877f02f468c40b984be10bc05c43b78e4a0ae21dac30502c10ece7968d751b6d0ec628c8dc8875300ac6e443a780ea0ffc796435986b20faa1bbc37702d902be05781f91fcd0e86203832e873f015c1ca433784be0cda1cbc059072b0ac47e64327817e0c9a10cc57b04d102267458d77043200140444391840639147a88ed91cd50e161c283ec871b18440cd854e85af0b5c65d43858e7e0c521c0c3ab1e4904fe2d8813e86f71e441814089811234721bcc2410661) (q (ReplayFast.packedGroup 6 0x314412f8ba2837306545ae41b595362e1a0ccce4509d23d420bdc5230786350a018c0310a6e084c0f68efd1e5d057618183150e7e32741724149803a071a012c0250401051e2d881b4804300840a341439d160092092c20703b20b3208ec4030285046e14e8e8081c3148c00d83a50db6076c19e81250b0a12f41628666811b10bc0468370804b00945f240c98e3e1c9c84440899f12300a02ac25b018d00960128b8700aa06e40648089010e2d2461b8365189e03840228ff903360b54370876f1ef215346f4859d070103860438c4f06ca31440708c511c962db4116823881c305ec6ed8ff907fe3ea2044c05503722d2461b8c4b06ca392c0c58a9b005e327c5d1405581120c6408d81b9011209f45a480e907220152063c727018d02260648089037200ec5a485231d3a062c02281c1005e0e446288ba3189a10bc16b4089819206e47498b49067e03a429c90410b72022402acc4d00aa2db2064cbc3170e06e4064811d01c201642d88b49186e06241cb40e180b2358c19487270d82312c5a48c3704fe31447ce8ba31fc203846268255059234c208ec11d1ffe062a08ec059189609f4814815c819306e4064819900b20ca43678d630e3e0cac5a48c4f186e06247cb83ff046608ec10d85b517460fec0a4847d1fc6047211dcc5105b208e61c88c4c846706241e84199819206e46b187711692313c29c835b18a20664626851d02f60e420ccc369071903260dc80c91896358c3a18199085210ac6288f9d1745032662581b900b2313c1198f9d01920a0481c8ba281930c64064423380b20afc628422d83363af43518dc080ab0da402a421f863a3a52106cda5004d06e673b8c4080ab066c02a81b883db413c22541b9814e0f2a0ccc3e9189e100461b41818d3a00fa0bdc5391c2105ce21583110d761c941ff8f77030901ee259807a82bb0a041718c50828f02b4009804882870ccc7b2413f802e00f208dc5211e6d045625b848e8217055c15540fb87ae397a07cc1cd037503a600d83a51b32076c0a18df8819f0d8c1818c9d068a37340dc40c98a46337a063c743076502be1b18403197d02ae02b83288123066c1b68cbb1d8601042a68f5d0de2087a013c5a3179e023a008c181006a312c008802b00060ea461b4011804e0c6c69a8b6d006a312c0088017186e100c73b8c0f015631347be842307d21cfc13d809081572f945b6809100aa0e5204dc00304e102460238b86811b0d7c04240018482000201ac0470069021618b869304be373c106837a80e739146c8872a806b2e1c0398085006a02bc73b811a810b00d4039852b207901ce01a822d0a6e00d4039831b02163142039c03500e605745d140738a6e024401a825f011a30dc6268c4f0dee2d2400a80b7201e2a6c0c881ec80e300545a4403597ca0244004807101363144048800900e2026c0bd80c7010a01cc05780fb019216a400284370882140c6c180ab0069031e0488071010a2e8c00480af0a6e097c0678dfb018e313a067c009015e108c6268dbb189d024673b8c0e80e339dc0388c0f0a6e0664627844902e62f940048091017e00c40748c5106be303c5f28c4d032e051a038ce77181e2f9461b8537006a03040388c51088e16d407483f9004e03e41ff8b491a663132038ce77181e2e8c12f8be5186e14dc0678c4d027e313c0388027018f2d241208fd080e314dc61b8be51cee303c5c38ba3006a033c62680c1063604546d280711a6a2a6c15880c6819f097c18d8197172e32d43b8878d0dca3a5462782d904ce009c5a4403597462f946078009170e2f0c1198c510b6a384c29b802b006a033a119c05905621bac19b825f1b9e108c65a8195189a3df45a442178a623132100cb8500122e0a04dc5b50a760c6c1dd809b06fa033a04dc53b088e16d415280c10b3e0fe4243848b0816026c1ba828c83030054112415d83023f22042c537089200c40ae808483730d5c19241818a4a3b9c0a5c1d5016e4044772411b83aa3b44292853706ce0aec10083211ab902be2d88537015e06e2085c5b51bed041e12e81eb1d7d02be298814b1ffe0ab4057409199ca3e4c05f84490a320c6c2d1904f0122023c7f9857d05a2390408340c78dd61e2c0c0408599ca3eac01880bf0892085c1568085016a031c1da810a81f316d418d8cd7006b111c7be85b5005603e42cf83f90962046c01a904f0c3e31ec82282f50b1a15a208dc02b0b3e16d422383f90962046a08ac4fd09f210dc17540fb822a27dc06485a901f5032608a85a9019102be10980ae819f0dbc0674201803a01420fec6a50655071e295837e828b0c7c0a241b58a1a0af20a6c4110465045629882f682270f8417040fb88164232075c5210ee903a62da8eca81bf14bc1aa4087863a021a06ec31b0d5d00260b4800881b7313c2d68c508177101405d40af818202ba039c1b1077614c403982f71ffe052c2d88da5015d03266bd8ccd029a00141dc83c113ed01c618e80c1002201c4220848b073101c62818071003d02be08a8487211d02160188449042e0ab406d80c909d60212055c48701820d44183409b8a06030424383f7097a416a042ccf3090e0c1a038c0c109ee04f4243905a808f14dc18d8243077a02ac104802d0b2e028c0dd83df008e01c479d406980122f92033c3ff040100ee060803a80130024626806700d2) (ReplayFast.packedGroup 6 0x2ec044852308223524205840d017e00d405d8511002a00dc29685a5071e140c6a18445000a082c1fe40bb802a009c05d85230632145c2db840d081616c46a48be5028e0ae40208015006e169428180ff040102ee05d80e1804e01a205dc02700822f0c1ff811901760384099c0c717f903860138359018e301205dc0270a46038402b804116fa2dd45b38b79026602ea092c041002a00dc07481148233148c18c802700822f0c00a85d10b0a15f40e08be5056e03240f581db079e010400a803703b606fc0ec8e51007700ec15540f38a4a00bc80581e51e2103be0a1802f0a4a07942c240c99b2e0052063c1ef002900be0178cf703e20c3c131853903e2067c0c64091878e0052020c041039e023c00a8029032a07046c086dd0b4205fc0f581db006e032415c8211170d00a60148be4811f00a407540418052005478f81431c4e03bc5f280910a32168c29680c7011e189c2b18561072606441af8c0f05721a8438e8041064603ca048c1bb17ca07ac0a180151686046400a8c0f20060ae40bf86a10e3a1b9465687551b020ad40488c4c823300540dd8209181e0ae400a8037170e30dc074821081e706ec1048015006e2e1c0538c3701d22db2077c1bb1e3e3caa064cd571dd20a9a014cecf004e303a00cc0190a5209140bb8174802b02f46078015004e00a45f28b4901de06ec0f58011170e310462681971c1e1bac3728725195a1d540648c37002e05ec1d282108193065c13a836302da0f240648d7308c212942a683af075a1a5c3be8e5481df009c0ed801500522f9462681b5072900565a480150a3203bc07980d903b20b1c76940d99e560362079c1bd024a06fa077c015004e2d240d58f390c4e146418480c703b607040148be5189e06d41bc40d980b606fa05ececf028502be21780d88053082400a80291f7607047508f1d008e050c5a48be5181e31045d1805b189a065c78d8b9704be1c9c3a1877118a214d41698363186e148c00b82e5008a312a02dcf5105de0b340d58f390c4202ba014cfbb04123a8478e80470286005401480f305460a9c05e815104560c3c02d80a503f6040410e8bd90846181412a8f5117ca31346078c411dc230da02dc05b015a03ba079c2091d423c7400a82ab02ae03cc077805b014903ce78e801504123a8415582ef007602b47a88143181e2f946268bc3073e2db2077cdf91655005607980ef023200540d3900e823304640778027167d03ce07781491d6203ca0a4c0ef053e04440e5907c82333b3c0774111853e216a077c06901d5008e011826501dd03ae0a18c0e81cf090413b8e0b0c723dd2064cfdd1f99031e7698e6f011d02be0cc86811ea10226057802717ca03240578c4b01ce022429a850b18a210a45cb8727018e35c400b8b4881cf14dc62040db832e0442057c539181d022661b852d01ce315406d80af0a6a14dc073808918e60d8c0cb8275172e0ffc3b8854f01d6322473186dc820f009c5fe40e7815e009c5f280af0232041c29a852d01ce323a08cc1070a6e14d463c41078a6e041c6204111832a2d62083c0af011210a40648363210234f439083ff195a1d5406d80eb9f9e065c11b854f0c1e422a06dc0af004e2f92064c52d189902e635082b8811314e429685350a6e022405c8027183a03246188c33185e3e2461140c98a7202240138c110a7214dc04480b9004e307460680270a5a14e461380270a6a14e4751871b0e7e3cb460a40b9804e302a044c0b9015e032406d808901d6101c29b8535020e3dc463c41078a6e14b463a40eb81120904203852d1eda3132044c52d17fe101c29b853501122fe206dc0c917fa14dc29a80db0a5a315206dc241080e3dc47b68c7e8193315c2968c8d0a6e14d4623840306c632fc64840b9987a02bc61c8be50a6a14b46348241001210140cb8f711c1609dc63886df195a1d9484986390b9502be29c8537184214d429685391816304460a80af182502de18582291f5d02ae1628d38812b10bc6e78e7301721ba41af83ab023100ee10782ed1a7d009e05b8ed1007614a40ea80270746083401383a3186e00d4625840303ba07546268e21030d01d612c8ba280e7314406d8cd680e33dcc2018c36804f009c0ad803a804f31041d1803b00e230dc01d802703aa36d46268fbb06c606d481d871f064a100c62585b10191009e0ea85290b46023c013814b09f60f643cf807280e3075403a81ed1b6a075407581111e2a338a037c05703fa01ba01dc0b7189e00ec03880ab186e31046258ed1012a077412d8167042e2e72055c071186e075411281bb002a2d241048e79036a405204ac047036901c600e852b029100ee05b8c4f074600d429281d518822db461b840700762f0c02b903b01561c7c11b8e7900e205e201dc407006a31047688db503aa1494112803b037600540f58b491cf23f040c387190756313402285a1012a31440838ba2829307541b381491d8a3ac41264201822a0ac20d9c3d5186d05d600c8174826712045e140958e5601cc10284e509f20252055c1330155018e00c8063036507b608f8ce283cf13e42368495073500f600e803c823f047c18041338d6e32c208ac3cf178503ee17e8133025619fc08a40a5814a03ec69f41df8cce15fa0eec011169105d60ee8174836714ac1d281e71c2e3b142c081df0365018e1d28062838f)))) (q (q (ReplayFast.packedGroup 6 0x14a022c0050026015402e806b008a2f9400685150a1e09541418287050a013c0368069071211cc23685e500de01de14d904c80d30154009800d050e0a14027835f04aa01a418e831b0a2601dc2118457206207ac0a740778632003402a828700260a14027804901660c6c1c5805d008a01ac036828304aa01a40378be5063a0c641248b8b011610ac625406d8a2a144c07640698026015402e806b008a03845f28309001a1454289806904aa0a0c14382850092013c059807b00da03dc03b407b800a0c7418c85150636143c1c484730bca04a4621829b20fe214a03bc013008a01a4143800d050a0124059804f050601ac184831d06320c6c1c5806d049204a4037c8551026035c3ef406d86320c6c1c5831d0c0a3ec4065831d06320c6c7d982490cce04a442e885710be16fc31a8c8280d301ac18e85150636144c0c7806880d7003418c831b05260a54311862120f501a61868305063a003428a831b0a26182c0e28fb108ae11c42358f0908ba0a2c094884d102603543ef4045863a145418d851300c6011430581c508ae0944150406385260a54010405d863a00fc18d845904e631445d1831d0636097c031886080ab001402e831d00aa038401f8273063611645f281c710c20a6c18d806900d604bc18e8bbf02360362035c31d0636018e217842d18e5017618e805501c200fc139831b08b22f0c24b805d17ca0164031886311060484034c31d0636048c5d5405d801a02b40358bc480ab2f940368069007e0034007801300120154056809f02aa09b403d805d106a0c3a02ac06900aa00240368069063a145418d85130026063c037807701f20c3a03dc075027a01ea03ac31d0a2a144c03a4077863a003c28a8513027604ac09682c300fe12cc03ac48f20c6136c306406f863a145418d8513031e00240368069001e0a8c07d406d81c201a418e84970a262f0c28a828f109201540df8ea10376218c15581cd02fa0bbc418860900ee15742ca406980d60384034811b1e5501ae00981f903ae02ac0de406983d601a40eb8f2a80d32f0c02c81bd04d20b04034405980b22e1a034c34f17ca2f0c18e849700c636f40234063800a0c7418c8e2f18d9017609d8d2b1a7101560df8ea103760ba40f0404790ae20c40b588408087010c022c287050a0082021c2e90026340418782c31a71010600682f105e6027a01fc50f0a26068c0a1403b800a0c0a01cccad006f00141894031800a0c42017c005038500960028170803f00145bf401d8056011200dc005080e059200cc005019d00560368005817a303c0138be5000a2e8c00a819501fa006404082b9018e1a8435c8ea5007e0f347dd81c10192024416f821504ae07cc37d86f90d6202a402e80cd047a1c2200cc01d018e00540ca82b90d4200fc392801918822e1c0418fbc8033006400a8195000a00dc00d801f176a011c0748b8d16ea141c0538180803f00145d18015032a002400d8c53003e148c18d825900e5006e00d801d8032312a00dc015032a001400d801f00ea007200fc40501cd007618d8005003e037400e8bb8803f32442908072803b0c6c00a80dd18d63aa47eb8072803700540ca8009000a2ef412c80fd192a3e4406e8c92803300d462080190a4600540ca8045000a00545d18c51201a02546264019803200540ca8005186e02645d480b91f35006601a831d002a065400285bb0a42087c7a7852d186a00645cf8e73187d006600a819500321bb40394019974600160028c37003a00540138be50036006401a80431881006e00e80150036009c5f2819500822f0c372832b02fe3dec1e7401d8036006405f8035017a001402080151786306c6108b8506ca01641a689af07fe101c21190331851006e00c80bf063a001400a80371f7632940ea81db003d006600c80e1011d006600c80bd184a01045e180190036009c099401b80ae3a247ef8b748033001461b84030036009c00e8be5002a00640208bc3004a010400a825b06b21c7c7cb875a803b010400a80371f763c7410481db03b2042c052401b80822f0c002801b1d163eec78e8c1b185a076c14c8403018a2daa00dc0bd005d0066023801d005e006c7ce80190b723dba017c00500822f0c60d8c2d023a2e1200ec005186e011c0138be500822f0c00a8403003a009602c82b91bd62e5200ec027006100660a1802f03ca07c400d8005010e006433282471ed603bc2bf83db023e00e42f1401b8a4a050a002c3a3003a001400d83a50726010400a8bc302862dac02b8137065601bc35281c100d6029c7dd8024803b038400dc015006e00141d2839d0082397c00d801d004e00141d2804117ca04540634031818e2f9200ec01d000a0e941c98b6b006201045e1403180ae00540378137065607043528fbb00d6029c5c2401d8286148c00e802f03ca05e416082031eb10016018877f02862f940028c0e80373c747dd82c30075001600a852300620cf400d82e7022601045e1800506be0ae439280c700ae04941048047014638c45b9403180d203ac04983190176148c72680690082005401b8bc301fe00740798c2500c630ac5b5805700aa308401884bb1dad03fe03480ea8177102c1a183270b6e41041b08523006a01a400a85390a5a01142d28f410b02195405d8c29184e3084615819b06d209042e340bb83aa2f92034c02700d2) (q (ReplayFast.packedGroup 6 0x1547fc8138801f023c0148c4f186e00ec2d0801900ce07040cb8195037631345a481eb01be003c0e38182806b00d4620402b805e023a012c0591785006601c8d0c8007000c00c401d800632ca008c003022d003e001836a801b000c842400b80060032003c05f1f95000e0078003186e002c008800700a200dc6204011808e0074012801118890096023800f0006009461d401d808e003c0018c3b008600ac0038049008e003c0c48c131b6a2fa400e8043169a03f47c88c5b04b2037462e404980423112023c00b0316011c0248063001e010c0268c0c808f018c6078049001e0f94023404980c6026c0074037808601340074025809a010a00ec19520a5003e012802717ca00940078043006a00ac00e8c4118a2097c217804b007607fc626401d803a003a012c189181d003e0c4800f020e3042007c189182205a4012800f0312002c621804f00ca0374127841d18ae0514120803703c62e240d78279169500de0218eb500222d2a012c00f0312010c0158c4318223164013825f17ce00bc0258b4b18aa3df41c1853108460122007c0430056003c034806b17ce00940448ee318b200140298c54804b01a45f3806518ae0514120801500aa00dc73a802500c22dba035c189182101a60c480271821011e0a1804301a6030c09381a1008d019e7c5803680cb30e4027c16902863044027800518a9013e0d88c4302d2050c6088043005602246bb804f0482315c2d6805318b1013e0b48143182200c401b802f0d7232b45a5816f0322002c00383871afe019c02740439fe20624607802700862f9401781dc80c7009c0028be480870624607802717ca3fb4620806300120a04015800f0082010c0394063974602fc0d940479dba07440fb4043800e00ac021403f88561204023403d885600fa019c0331ffe062c6074033a05200f431985b10a4e10446bb803309323fbc6c9876b0182018a019c033205216c46bb85270822042403280c12122136c09f8027007a18cc332814d006a2f9406d806b0a060e742d282e7026a160403481c1060a1a042cc81eb1c123112035c52708da11bc19a85e50af608dc0dd81eb198d00ce81485b11aee149c208810900ca0304848847d027e009c32a803d00da15ec0dd81bd17ca07ac14c80330f2a1e642d08b9700d501b681485b11aee149c208810900ca030484884db027e009c01e86330cca0534211803505ce04d41af846d071e0d142d2872717ca1a4c5cb8069060a1a042cc81eb00d706e40bf40698e7a058a032c03d0c6616c46bb90290596018c0038d9c80c7199410c403d80c600f403185b108223ffc01a8007030a3674034814307b2149c0d28245071e0194706853d0af6407c2ef406988220614060836109fa079a01ec03d0285018e0318361182d018e1b0801300c616c46bb40638dc61a4c0138c5f174e2fb2002c005068101760028140800300140004055800a0be2029c0050119013600281728097001414d4049800a0212023c0050709011600281f4808700141444041800a1d8a01fc0050d7500ce002863e801b003465c4021800a0572009c005062d003628781d3001a00fc607400d808a004c0198f1d106a0444021810100c600343538020806708240568cab013a34fa011c005039100860108e290632145418d85130ce60f4c2af8608801b02b401f800d001e0084714803308aa03d4011804104dd00ce006815910fa0282009c013000a0c7418c831b18a231040388c4a804700340078101050a03d2009c01303b63922009c0450026008c02380330096012416e404b804606ec0e08237004a2f92024c265020201ac7e34033804606ec023804500260124025803308a210fc0b0804d0202075c187404d807e00340078319063641ec8098265035900ce006800f0a2a144c02680b501e213e42768032809b0014070831d092e144c5e18be50a2a04040818961061e092c019860b059e0b0c0af825500ee043a025c0490382011c0708045063a00fc006800f0632145418d85130026012c18781ad059e0b0c095819d0262123c27e863120f6038c072860a80970c64022800d0a2a0c6c289801304ca0404035860b087e41ec0c8800506ee2f92024c047008a003418c85150636144c00981d7061e0994080806b0c1610fc02a907a808f0c340f4804901620c341858023001a004c02580530352011c026404b801a145428780130096186c0b14053802602c403e8045001a003c18c831b06a601340c880b7012e054c2288f0304aa0014117404981620c2c070850f00260124114823100fa39bc2bf40498026008c058800d009a01140248103039a011e18c831b046a01f42d5835280470384022800d06320c6c287801300460c2c05882210446089c024804d00fa01e40818353098219640ef4023804607ac0708be5063a0c3c08d81d71d022f0c24b82c100ba014c023405d81c20c741474055861a0c7418c85150a1e0a2c22e85e109763eca011c0450a261454009806b04ca182c21f80e1001e040401181c503d6143c02e8075096a12c402a405d808a04040f5800d00260174029804880bb011408081eb001e145428780130166140c09e8131036e01fc25c84bf00ab3cc4127829700a706440028052808b2e8c002801300aa0174035831d001a145418d8513008a182c0e28fb10566041478481911ef6) (ReplayFast.packedGroup 3 0xa4017800e8023002c61b40078046004c37180310e821ae412080191c1601042028f431b16064c23f804501a2109430b878f000d002e00d808f004e2f940478013172e002c7dd8f1d0586082404780091692016c626400b970e004401981dd18822d2454d800b1746100c01e4011811e077400840338002312a00dc02b005100460118c40801f0004625802718a2006c0088c61001e2fc2008c02700222d5c59b800f80620014007401b98a20174620400f88521c943a08db7068e3cb41f68465078a132424e8372800700ac5a44001806a0c7400080330b6230dc0018f0b1899000601a8029001e313c00d80010032))) (q (ReplayFast.packedGroup 2 0x34c45e440138026023c0088c4100520024001902900562d2400b8019175a2ea400280068033008428e808f000a3132009c08f002231040148009000607ec814801300562e5c5a88007169d00460078028800731440148003001f00ac0ee4003978600a40088c41001e023c5c380af174607ec001400f811e) (q (ReplayFast.packedGroup 1 0x30dc00a808f001200cc000805718a62db400e800d005a2e8c01f8c408003002c61b800118960044620808f063200a4004800300262f2c0028007178e) (ReplayFast.packedGroup 0 0x23c0138be5000600040868025001e007c62040038016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19774 : (runProg 6 (evenMask 217) (s19774,get4 s19774 0) p19774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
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
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h57 h69 h74 h85 h89 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u55 := (R u119 Z2787 119)
  have u16 := (R (R (R (R Z6501 u25 25) u37 37) u89 89) u101 101)
  have u80 := (R (R (R (R Z6502 u25 25) u37 37) u89 89) u101 101)
  have u64 := (R (R (R (R Z6503 u25 25) u37 37) u89 89) u101 101)
  have u128 := (R (R (R (R Z6504 u25 25) u37 37) u89 89) u101 101)
  have u10 := (R (R (R (R (R Z7240 u25 25) u37 37) u74 74) u89 89) u101 101)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s19774 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4132,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 Z1186 85),Z5381,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2144,(R (R Z7543 u37 37) u101 101),Z2144,Z2144⟩,Z3032⟩,⟨⟨Z300,Z4672,Z300,Z300⟩,⟨(R u32 Z1430 32),Z5579,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2314,Z7781,Z2314,Z2314⟩,(R Z3260 u128 128)⟩,⟨⟨Z599,Z4973,Z599,Z599⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z5754,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R u112 Z2481 112),Z3575⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5118,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1853,(R (R Z7060 u37 37) u101 101),Z1853,Z1853⟩,(R u118 (R Z2783 u117 117) 118),Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4232,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1229 96),Z5432,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2188 u74 74),(R (R Z7597 u37 37) u101 101),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3087⟩,⟨⟨(R Z348 u69 69),Z4880,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1502,Z5608,Z1502,Z1502⟩,(R u48 Z2351 48),Z3357⟩,⟨⟨Z648,Z4994,Z648,Z648⟩,⟨Z1723,Z5846,Z1723,Z1723⟩,(R u118 (R u113 Z2553 113) 118),Z3642⟩,⟨⟨Z1017,Z5172,Z1017,Z1017⟩,⟨(R u118 Z1967 118),(R (R Z7344 u25 25) u89 89),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R (R Z2865 u55 55) u64 64),Z3876⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4352,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u10 Z1327 10),Z5468,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2226,(R (R (R (R Z7697 u25 25) u37 37) u89 89) u101 101),Z2226,Z2226⟩,Z3132⟩,⟨⟨(R u65 Z450 65),Z4923,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1546 96),Z5631,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2389 112),Z3427⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5028,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1770,Z6808,Z1770,Z1770⟩,Z2628,Z3704⟩,⟨⟨Z1095,Z5289,Z1095,Z1095⟩,⟨Z2030,(R (R Z7403 u37 37) u101 101),Z2030,Z2030⟩,Z2962,Z4015⟩⟩,⟨⟨⟨Z257,Z4492,Z257,Z257⟩,⟨Z1385,Z5513,Z1385,Z1385⟩,⟨(R u48 Z2243 48),(R (R Z7733 u37 37) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3190⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4953,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),Z5673,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2431 112),Z3495⟩,⟨⟨(R Z774 u80 80),Z5075,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1819,(R (R Z6861 u37 37) u101 101),Z1819,Z1819⟩,Z2675,Z3767⟩,⟨⟨(R u118 Z1137 118),Z5343,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2074 112),(R (R Z7512 u25 25) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2994,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5385,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z2157,Z7550,Z2157,Z2157⟩,Z3047⟩,⟨⟨Z310,Z4699,Z310,Z310⟩,⟨(R u96 Z1446 96),Z5590,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2333,(R (R Z7801 u37 37) u101 101),Z2333,Z2333⟩,Z3320⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z4979,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u96 Z1648 96),Z5773,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3614⟩,⟨⟨Z970,Z5122,Z970,Z970⟩,⟨Z1864,(R (R Z7121 u25 25) u89 89),Z1864,Z1864⟩,(R u119 Z2819 119),Z3855⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4268,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 Z1238 96),Z5436,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2203,(R (R Z7609 u37 37) u101 101),Z2203,Z2203⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z377 u16 16),Z4906,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u85 Z1512 85),Z5612,(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u48 Z2361 48),Z3375⟩,⟨⟨Z660,Z5001,Z660,Z660⟩,⟨Z1749,(R (R Z6720 u25 25) u89 89),Z1749,Z1749⟩,(R u113 Z2557 113),Z3654⟩,⟨⟨Z1034,Z5215,Z1034,Z1034⟩,⟨(R Z1972 u101 101),(R (R Z7350 u25 25) u89 89),(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R u119 Z2872 119),Z3880⟩⟩,⟨⟨⟨Z188,Z4404,Z188,Z188⟩,⟨(R (R Z1354 u74 74) u89 89),Z5480,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2230,(R (R Z7703 u25 25) u89 89),Z2230,Z2230⟩,Z3144⟩,⟨⟨(R u10 Z475 10),Z4931,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1556 96),Z5636,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2403 48),Z3434⟩,⟨⟨Z735,Z5035,Z735,Z735⟩,⟨Z1796,(R (R (R (R Z6831 u25 25) u37 37) u89 89) u101 101),Z1796,Z1796⟩,(R (R Z2649 u50 50) u51 51),Z3719⟩,⟨⟨(R Z1121 u54 54),Z5318,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2044 48),(R (R Z7441 u25 25) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z2970 u50 50) u57 57),Z4031⟩⟩,⟨⟨⟨Z267,Z4568,Z267,Z267⟩,⟨Z1404,Z5519,Z1404,Z1404⟩,⟨(R u48 Z2260 48),(R (R Z7742 u37 37) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3211⟩,⟨⟨Z551,Z4958,Z551,Z551⟩,⟨(R u96 Z1599 96),Z5700,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2435 112),Z3503⟩,⟨⟨Z883,Z5090,Z883,Z883⟩,⟨Z1828,Z6953,Z1828,Z1828⟩,Z2679,Z3793⟩,⟨⟨(R u118 Z1141 118),Z5347,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7516 u25 25) u89 89),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z2998,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4184,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u32 Z1203 32),Z5397,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2170,(R (R Z7581 u25 25) u89 89),Z2170,Z2170⟩,Z3054⟩,⟨⟨Z320,Z4738,Z320,Z320⟩,⟨(R u96 Z1456 96),Z5597,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2343 u101 101),(R (R Z7815 u37 37) u101 101),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3327⟩,⟨⟨Z622,Z4983,Z622,Z622⟩,⟨Z1659,Z5801,Z1659,Z1659⟩,(R u113 Z2512 113),Z3618⟩,⟨⟨Z989,Z5131,Z989,Z989⟩,⟨Z1870,(R (R Z7149 u37 37) u101 101),Z1870,Z1870⟩,(R u119 Z2823 119),Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4296,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 Z1245 96),Z5442,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2210,Z7620,Z2210,Z2210⟩,(R Z3104 u128 128)⟩,⟨⟨Z391,Z4910,Z391,Z391⟩,⟨(R u32 Z1521 32),Z5618,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2375 112),Z3397⟩,⟨⟨(R Z669 u69 69),Z5013,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1753,(R (R Z6795 u25 25) u89 89),Z1753,Z1753⟩,(R u113 Z2604 113),Z3675⟩,⟨⟨Z1039,Z5238,Z1039,Z1039⟩,⟨(R (R Z1998 u37 37) u55 55),(R (R Z7362 u37 37) u101 101),(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,(R u113 Z2927 113),Z3885⟩⟩,⟨⟨⟨Z192,Z4436,Z192,Z192⟩,⟨(R (R Z1358 u74 74) u89 89),Z5492,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2234,(R (R (R (R Z7710 u25 25) u37 37) u89 89) u101 101),Z2234,Z2234⟩,(R Z3156 u117 117)⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4939,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1560 96),Z5642,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2407 48),Z3452⟩,⟨⟨Z761,Z5041,Z761,Z761⟩,⟨Z1800,(R (R Z6838 u25 25) u89 89),Z1800,Z1800⟩,(R Z2653 u51 51),Z3756⟩,⟨⟨(R u85 Z1126 85),Z5328,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2058 112),(R (R Z7461 u37 37) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2978,Z4051⟩⟩,⟨⟨⟨Z285,Z4600,Z285,Z285⟩,⟨(R Z1409 u89 89),Z5543,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2275 112),Z7768,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨Z560,Z4965,Z560,Z560⟩,⟨(R u96 Z1603 96),Z5724,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2456 48),Z3528⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5096,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1840,(R (R Z6993 u37 37) u101 101),Z1840,Z1840⟩,(R u118 Z2772 118),Z3800⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5354,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2113,(R (R Z7523 u37 37) u101 101),Z2113,Z2113⟩,Z3018,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4220,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1215 32),Z5407,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2184 u74 74),Z7588,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3080⟩,⟨⟨Z335,Z4763,Z335,Z335⟩,⟨Z1466,Z5602,Z1466,Z1466⟩,(R Z2347 u101 101),Z3339⟩,⟨⟨Z634,Z4989,Z634,Z634⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5838,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u118 (R u113 Z2549 113) 118),Z3633⟩,⟨⟨Z999,Z5159,Z999,Z999⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R Z7312 u37 37) u101 101),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,(R u119 (R Z2837 u117 117) 119),Z3872⟩⟩,⟨⟨⟨Z158,Z4320,Z158,Z158⟩,⟨(R u10 Z1321 10),Z5457,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2219,(R (R Z7690 u25 25) u89 89),Z2219,Z2219⟩,Z3113⟩,⟨⟨(R Z404 u80 80),Z4915,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u32 Z1532 32),Z5624,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2385 112),Z3418⟩,⟨⟨(R Z695 u16 16),Z5020,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1761,Z6799,Z1761,Z1761⟩,(R u119 (R u113 Z2614 113) 119),Z3697⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5246,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u119 Z2020 119),(R (R Z7374 u37 37) u101 101),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R Z2942 u89 89),Z3979⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4459,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1369,Z5502,Z1369,Z1369⟩,⟨Z2239,(R (R Z7716 u25 25) u89 89),Z2239,Z2239⟩,(R Z3181 u64 64)⟩,⟨⟨Z522,Z4945,Z522,Z522⟩,⟨(R u32 Z1573 32),Z5653,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2411 48),Z3467⟩,⟨⟨Z768,Z5049,Z768,Z768⟩,⟨Z1814,Z6850,Z1814,Z1814⟩,Z2669,Z3762⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5333,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u112 Z2067 112),(R (R Z7490 u25 25) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2988,Z4063⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4639,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1414 32),Z5566,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2285 112),(R (R Z7774 u37 37) u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3253⟩,⟨⟨Z564,Z4969,Z564,Z564⟩,⟨(R u96 Z1607 96),Z5736,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2473 112),Z3536⟩,⟨⟨(R Z934 u81 81),Z5108,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1847,(R (R Z7013 u37 37) u101 101),Z1847,Z1847⟩,(R u118 Z2776 118),Z3828⟩,⟨⟨(R u85 Z1177 85),Z5373,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2133,(R (R Z7531 u37 37) u101 101),Z2133,Z2133⟩,Z3026,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4135,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5382,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u10 Z2145 10),(R (R Z7544 u37 37) u101 101),(R u10 Z2145 10),(R u10 Z2145 10)⟩,Z3038⟩,⟨⟨Z304,Z4676,Z304,Z304⟩,⟨(R u96 Z1440 96),Z5587,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2317 u37 37),Z7795,(R Z2317 u37 37),(R Z2317 u37 37)⟩,Z3317⟩,⟨⟨Z600,Z4974,Z600,Z600⟩,⟨(R u96 Z1643 96),Z5760,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3579⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5119,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1854,(R (R Z7087 u37 37) u101 101),Z1854,Z1854⟩,(R u118 (R Z2784 u117 117) 118),Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4243,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 Z1232 96),Z5433,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2189,Z7602,Z2189,Z2189⟩,Z3088⟩,⟨⟨(R Z349 u69 69),Z4883,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1506 85),Z5609,(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u48 Z2352 48),Z3359⟩,⟨⟨Z650,Z4995,Z650,Z650⟩,⟨(R (R Z1735 u2 2) u50 50),Z5852,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R u118 (R u113 Z2554 113) 118),Z3644⟩,⟨⟨Z1018,Z5173,Z1018,Z1018⟩,⟨Z1968,(R (R (R (R Z7345 u25 25) u37 37) u89 89) u101 101),Z1968,Z1968⟩,(R u119 (R u118 Z2867 118) 119),Z3877⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4371,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1329 u25 25),Z5472,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2227,(R (R Z7698 u25 25) u89 89),Z2227,Z2227⟩,Z3137⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4924,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1547 96),Z5632,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2390 112),Z3428⟩,⟨⟨(R Z721 u80 80),Z5029,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1788 u3 3) u51 51),Z6809,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2645,Z3706⟩,⟨⟨Z1107,Z5292,Z1107,Z1107⟩,⟨(R u48 Z2032 48),(R (R (R (R Z7436 u25 25) u37 37) u89 89) u101 101),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2965,Z4016⟩⟩,⟨⟨⟨Z261,Z4496,Z261,Z261⟩,⟨Z1394,Z5514,Z1394,Z1394⟩,⟨(R u48 Z2249 48),Z7735,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u118 Z3201 118)⟩,⟨⟨Z544,Z4955,Z544,Z544⟩,⟨(R u32 Z1580 32),Z5687,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2432 112),Z3496⟩,⟨⟨(R Z775 u80 80),Z5079,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1821,(R (R Z6893 u37 37) u101 101),Z1821,Z1821⟩,Z2676,Z3771⟩,⟨⟨Z1138,Z5344,Z1138,Z1138⟩,⟨(R u112 Z2076 112),(R (R Z7513 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2995,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u119 Z1192 119),Z5389,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2164,(R (R Z7578 u25 25) u89 89),Z2164,Z2164⟩,Z3049⟩,⟨⟨Z314,Z4727,Z314,Z314⟩,⟨(R u96 Z1450 96),Z5591,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2334,(R (R Z7802 u37 37) u101 101),Z2334,Z2334⟩,Z3323⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4980,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u96 Z1649 96),Z5796,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2506 113),Z3615⟩,⟨⟨(R Z985 u81 81),Z5125,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1865,(R (R Z7125 u25 25) u89 89),Z1865,Z1865⟩,(R u119 Z2820 119),Z3856⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4276,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1241 96),Z5437,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2204,(R (R Z7610 u37 37) u101 101),Z2204,Z2204⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z378 u16 16),Z4907,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1515 u89 89),Z5615,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u48 Z2362 48),Z3384⟩,⟨⟨(R Z665 u69 69),Z5005,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1750,(R (R Z6723 u37 37) u101 101),Z1750,Z1750⟩,(R u113 Z2558 113),Z3656⟩,⟨⟨Z1035,Z5228,Z1035,Z1035⟩,⟨Z1977,(R (R Z7351 u25 25) u89 89),Z1977,Z1977⟩,(R u118 Z2879 118),Z3881⟩⟩,⟨⟨⟨Z189,Z4411,Z189,Z189⟩,⟨(R Z1355 u89 89),Z5481,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2231,(R (R (R (R Z7705 u25 25) u37 37) u89 89) u101 101),Z2231,Z2231⟩,Z3147⟩,⟨⟨(R u10 Z478 10),Z4935,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1557 96),Z5637,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2404 48),Z3439⟩,⟨⟨(R Z746 u16 16),Z5036,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1797,(R (R Z6832 u25 25) u89 89),Z1797,Z1797⟩,(R (R Z2650 u50 50) u51 51),Z3733⟩,⟨⟨(R u85 Z1122 85),Z5319,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2047 48),(R (R Z7443 u25 25) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z2971 u50 50) u57 57),Z4035⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4572,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1406,Z5520,Z1406,Z1406⟩,⟨(R u112 Z2269 112),(R (R Z7745 u37 37) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨Z556,Z4959,Z556,Z556⟩,⟨(R u96 Z1600 96),Z5710,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2436 112),Z3505⟩,⟨⟨Z894,Z5092,Z894,Z894⟩,⟨Z1830,(R (R Z6963 u37 37) u101 101),Z1830,Z1830⟩,Z2680,Z3794⟩,⟨⟨Z1148,Z5351,Z1148,Z1148⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7519 u25 25) u89 89),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z2999,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4204,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1206 32),Z5398,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2176,(R (R Z7582 u25 25) u89 89),Z2176,Z2176⟩,Z3066⟩,⟨⟨(R Z322 u3 3),Z4741,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1457 96),Z5598,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2344,(R (R Z7816 u37 37) u101 101),Z2344,Z2344⟩,Z3328⟩,⟨⟨Z627,Z4984,Z627,Z627⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5809,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2513 113),Z3619⟩,⟨⟨Z991,Z5141,Z991,Z991⟩,⟨Z1924,(R (R Z7150 u37 37) u101 101),Z1924,Z1924⟩,(R u119 (R Z2834 u117 117) 119),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4301,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1247 96),Z5444,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2211,Z7630,Z2211,Z2211⟩,Z3105⟩,⟨⟨Z392,Z4911,Z392,Z392⟩,⟨(R u32 Z1523 32),Z5619,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2376 112),Z3399⟩,⟨⟨(R Z670 u69 69),Z5014,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1756,Z6796,Z1756,Z1756⟩,(R u113 Z2605 113),Z3677⟩,⟨⟨Z1040,Z5240,Z1040,Z1040⟩,⟨(R Z1999 u37 37),Z7368,(R Z1999 u37 37),(R Z1999 u37 37)⟩,(R u113 Z2930 113),Z3886⟩⟩,⟨⟨⟨Z193,Z4444,Z193,Z193⟩,⟨(R Z1359 u74 74),Z5493,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2235,(R (R (R (R Z7711 u25 25) u37 37) u89 89) u101 101),Z2235,Z2235⟩,(R Z3157 u117 117)⟩,⟨⟨Z512,Z4942,Z512,Z512⟩,⟨(R u96 Z1561 96),Z5645,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2408 48),Z3455⟩,⟨⟨Z763,Z5042,Z763,Z763⟩,⟨Z1808,(R (R Z6840 u37 37) u101 101),Z1808,Z1808⟩,Z2659,Z3758⟩,⟨⟨(R u85 Z1127 85),Z5330,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2061 112),(R (R Z7462 u37 37) u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2984,Z4055⟩⟩,⟨⟨⟨Z287,Z4611,Z287,Z287⟩,⟨(R Z1410 u89 89),Z5544,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z7769 u37 37) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u119 Z3248 119)⟩,⟨⟨Z561,Z4966,Z561,Z561⟩,⟨(R u96 Z1604 96),Z5725,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2458 48),Z3531⟩,⟨⟨(R Z931 u81 81),Z5101,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1844,(R (R Z7001 u37 37) u101 101),Z1844,Z1844⟩,(R u118 Z2773 118),Z3806⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5356,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z2115,Z7524,Z2115,Z2115⟩,(R (R Z3020 u51 51) u57 57),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4227,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1216 32),Z5418,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2185 u74 74),(R (R Z7589 u37 37) u101 101),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3081⟩,⟨⟨Z343,Z4828,Z343,Z343⟩,⟨(R Z1489 u25 25),Z5603,(R Z1489 u25 25),(R Z1489 u25 25)⟩,Z2348,Z3351⟩,⟨⟨(R Z643 u9 9),Z4990,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5841,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2550 113),Z3637⟩,⟨⟨Z1005,Z5160,Z1005,Z1005⟩,⟨(R Z1950 u54 54),Z7313,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u119 (R Z2839 u117 117) 119),Z3873⟩⟩,⟨⟨⟨Z160,Z4332,Z160,Z160⟩,⟨Z1322,Z5462,Z1322,Z1322⟩,⟨Z2223,(R (R Z7691 u25 25) u89 89),Z2223,Z2223⟩,Z3115⟩,⟨⟨(R Z405 u80 80),Z4916,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u32 Z1533 32),Z5625,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2386 112),Z3420⟩,⟨⟨Z705,Z5022,Z705,Z705⟩,⟨Z1762,Z6800,Z1762,Z1762⟩,(R u113 Z2615 113),Z3699⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5251,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2021,(R (R Z7375 u37 37) u101 101),Z2021,Z2021⟩,Z2946,Z3983⟩⟩,⟨⟨⟨Z247,Z4460,Z247,Z247⟩,⟨Z1377,Z5510,Z1377,Z1377⟩,⟨Z2240,(R (R Z7720 u25 25) u89 89),Z2240,Z2240⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨Z531,Z4946,Z531,Z531⟩,⟨(R u32 Z1574 32),Z5656,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2428 112),Z3488⟩,⟨⟨(R Z771 u80 80),Z5050,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1815,(R (R Z6856 u37 37) u101 101),Z1815,Z1815⟩,Z2671,Z3763⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z5334,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u112 Z2070 112),Z7491,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2989,Z4067⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4652,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1419 32),Z5567,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),(R (R Z7775 u37 37) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u119 Z3254 119)⟩,⟨⟨Z565,Z4970,Z565,Z565⟩,⟨(R u96 Z1608 96),Z5737,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2474 112),Z3542⟩,⟨⟨Z936,Z5115,Z936,Z936⟩,⟨Z1848,(R (R Z7014 u37 37) u101 101),Z1848,Z1848⟩,(R u118 Z2780 118),Z3830⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z5374,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2134,Z7533,Z2134,Z2134⟩,Z3028,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1188 85),Z5383,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u10 Z2146 10),(R (R Z7545 u37 37) u101 101),(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3044⟩,⟨⟨Z308,Z4683,Z308,Z308⟩,⟨(R u96 Z1444 96),Z5588,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2327,(R (R Z7797 u37 37) u101 101),Z2327,Z2327⟩,Z3318⟩,⟨⟨Z611,Z4977,Z611,Z611⟩,⟨(R u96 Z1644 96),Z5767,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u49 Z2500 49),Z3591⟩,⟨⟨Z967,Z5120,Z967,Z967⟩,⟨Z1856,(R (R Z7099 u37 37) u101 101),Z1856,Z1856⟩,(R u118 (R Z2785 u117 117) 118),Z3852⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4247,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1235 96),Z5434,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2191,(R (R Z7605 u37 37) u101 101),Z2191,Z2191⟩,Z3092⟩,⟨⟨(R Z352 u69 69),Z4904,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1507 85),Z5610,(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u48 Z2359 48),Z3372⟩,⟨⟨Z654,Z4997,Z654,Z654⟩,⟨(R (R Z1736 u2 2) u50 50),Z5855,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R u118 (R u113 Z2555 113) 118),Z3649⟩,⟨⟨Z1019,Z5176,Z1019,Z1019⟩,⟨(R u118 Z1969 118),(R (R Z7346 u25 25) u89 89),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u119 (R u118 Z2869 118) 119),Z3878⟩⟩,⟨⟨⟨Z173,Z4395,Z173,Z173⟩,⟨Z1348,Z5474,Z1348,Z1348⟩,⟨Z2228,(R (R Z7699 u25 25) u89 89),Z2228,Z2228⟩,Z3138⟩,⟨⟨(R u10 Z471 10),Z4929,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1548 96),Z5633,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2401,Z3430⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5030,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z6829 u25 25) u89 89),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z2646,Z3710⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z5297,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u48 Z2035 48),(R (R Z7437 u25 25) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z2967 u50 50) u57 57),Z4023⟩⟩,⟨⟨⟨Z262,Z4503,Z262,Z262⟩,⟨Z1396,Z5515,Z1396,Z1396⟩,⟨(R u48 Z2253 48),Z7739,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u118 Z3202 118)⟩,⟨⟨Z545,Z4956,Z545,Z545⟩,⟨(R u32 Z1581 32),Z5691,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2433 112),Z3498⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5081,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,Z6946,Z1822,Z1822⟩,Z2677,Z3773⟩,⟨⟨(R u118 Z1139 118),Z5345,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2083,(R (R (R (R Z7514 u25 25) u37 37) u89 89) u101 101),Z2083,Z2083⟩,Z2996,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4168,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u119 Z1193 119),Z5391,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2167,(R (R Z7579 u25 25) u89 89),Z2167,Z2167⟩,Z3051⟩,⟨⟨Z315,Z4734,Z315,Z315⟩,⟨(R u96 Z1451 96),Z5592,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2340,(R (R Z7805 u37 37) u101 101),Z2340,Z2340⟩,Z3325⟩,⟨⟨Z618,Z4981,Z618,Z618⟩,⟨(R u96 Z1652 96),Z5797,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2508 113),Z3616⟩,⟨⟨(R Z986 u81 81),Z5126,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1866,(R (R Z7145 u37 37) u101 101),Z1866,Z1866⟩,(R u119 Z2821 119),Z3857⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4280,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1242 96),Z5438,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2205,(R (R Z7611 u37 37) u101 101),Z2205,Z2205⟩,(R Z3101 u128 128)⟩,⟨⟨Z380,Z4908,Z380,Z380⟩,⟨Z1519,Z5616,Z1519,Z1519⟩,(R u48 Z2363 48),Z3385⟩,⟨⟨(R Z666 u69 69),Z5006,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1751,(R (R Z6740 u37 37) u101 101),Z1751,Z1751⟩,(R u119 (R u113 Z2602 113) 119),Z3671⟩,⟨⟨Z1037,Z5235,Z1037,Z1037⟩,⟨Z1984,(R (R Z7352 u25 25) u89 89),Z1984,Z1984⟩,(R u113 Z2921 113),Z3882⟩⟩,⟨⟨⟨Z190,Z4424,Z190,Z190⟩,⟨(R (R Z1356 u74 74) u89 89),Z5488,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2232,(R (R (R (R Z7706 u25 25) u37 37) u89 89) u101 101),Z2232,Z2232⟩,(R Z3152 u117 117)⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4937,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1558 96),Z5638,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2405 48),Z3445⟩,⟨⟨(R Z748 u16 16),Z5037,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1798,(R (R Z6833 u25 25) u89 89),Z1798,Z1798⟩,(R (R Z2651 u50 50) u51 51),Z3737⟩,⟨⟨(R u85 Z1124 85),Z5320,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2048 48),(R (R Z7445 u37 37) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2973,Z4039⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4588,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1407 u89 89),Z5535,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z7747 u37 37) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3234 u64 64)⟩,⟨⟨Z557,Z4960,Z557,Z557⟩,⟨(R u96 Z1601 96),Z5716,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2437 112),Z3506⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5093,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1834,(R (R (R (R Z6984 u25 25) u37 37) u89 89) u101 101),Z1834,Z1834⟩,(R (R (R (R Z2705 u21 21) u37 37) u54 54) u55 55),Z3797⟩,⟨⟨Z1154,Z5352,Z1154,Z1154⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7521 u25 25) u89 89),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3006,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4207,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1209 32),Z5402,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2179,(R (R Z7586 u25 25) u89 89),Z2179,Z2179⟩,Z3067⟩,⟨⟨(R Z323 u3 3),Z4743,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1458 96),Z5599,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2345 u101 101),(R (R Z7817 u37 37) u101 101),(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3335⟩,⟨⟨Z628,Z4985,Z628,Z628⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5817,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2518 113),Z3620⟩,⟨⟨Z992,Z5150,Z992,Z992⟩,⟨(R (R Z1945 u37 37) u54 54),(R (R Z7151 u37 37) u101 101),(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,(R u119 (R Z2835 u117 117) 119),Z3867⟩⟩,⟨⟨⟨Z139,Z4303,Z139,Z139⟩,⟨Z1250,Z5445,Z1250,Z1250⟩,⟨Z2212,(R (R Z7688 u25 25) u89 89),Z2212,Z2212⟩,Z3108⟩,⟨⟨(R Z401 u80 80),Z4912,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u32 Z1530 32),Z5620,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2377 112),Z3412⟩,⟨⟨Z671,Z5015,Z671,Z671⟩,⟨Z1759,Z6797,Z1759,Z1759⟩,(R u119 (R u113 Z2612 113) 119),Z3679⟩,⟨⟨Z1041,Z5241,Z1041,Z1041⟩,⟨(R u119 Z2009 119),(R (R Z7370 u37 37) u101 101),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u113 Z2933 113),Z3975⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4448,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z5498,Z1360,Z1360⟩,⟨Z2236,(R (R Z7712 u25 25) u89 89),Z2236,Z2236⟩,Z3158⟩,⟨⟨Z518,Z4943,Z518,Z518⟩,⟨Z1570,Z5646,Z1570,Z1570⟩,(R u48 Z2409 48),Z3456⟩,⟨⟨Z764,Z5045,Z764,Z764⟩,⟨Z1812,Z6842,Z1812,Z1812⟩,Z2666,Z3759⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5331,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u112 Z2064 112),(R (R Z7465 u37 37) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2985,Z4059⟩⟩,⟨⟨⟨Z288,Z4620,Z288,Z288⟩,⟨(R Z1412 u89 89),Z5552,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2280 112),(R (R Z7770 u37 37) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3250⟩,⟨⟨Z562,Z4967,Z562,Z562⟩,⟨(R u96 Z1605 96),Z5732,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3533⟩,⟨⟨(R Z932 u81 81),Z5102,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1845,(R (R Z7009 u37 37) u101 101),Z1845,Z1845⟩,(R u118 Z2774 118),Z3823⟩,⟨⟨(R Z1173 u55 55),Z5357,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2130,Z7525,Z2130,Z2130⟩,(R (R Z3021 u51 51) u57 57),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4228,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1219 32),Z5421,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2186 u74 74),Z7590,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3082⟩,⟨⟨Z346,Z4837,Z346,Z346⟩,⟨(R u85 Z1500 85),Z5606,(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u48 Z2349 48),Z3352⟩,⟨⟨(R Z644 u9 9),Z4991,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5842,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2551 113),Z3639⟩,⟨⟨Z1010,Z5163,Z1010,Z1010⟩,⟨(R u118 Z1962 118),(R (R Z7321 u25 25) u89 89),(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z2840,Z3874⟩⟩,⟨⟨⟨Z161,Z4336,Z161,Z161⟩,⟨(R u10 Z1324 10),Z5466,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2224,(R (R Z7694 u25 25) u89 89),Z2224,Z2224⟩,Z3121⟩,⟨⟨(R u65 Z443 65),Z4919,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1534 32),Z5626,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2387 112),Z3422⟩,⟨⟨Z706,Z5024,Z706,Z706⟩,⟨Z1763,Z6804,Z1763,Z1763⟩,(R u113 Z2616 113),Z3701⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5256,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u119 Z2022 119),(R (R Z7376 u37 37) u101 101),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z2958,Z3987⟩⟩,⟨⟨⟨Z249,Z4464,Z249,Z249⟩,⟨Z1378,Z5511,Z1378,Z1378⟩,⟨Z2241,(R (R Z7721 u25 25) u89 89),Z2241,Z2241⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4951,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z5665,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2429 112),Z3489⟩,⟨⟨(R Z772 u80 80),Z5056,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1817,(R (R Z6857 u37 37) u101 101),Z1817,Z1817⟩,Z2672,Z3764⟩,⟨⟨Z1133,Z5339,Z1133,Z1133⟩,⟨(R u112 Z2071 112),Z7492,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2991,Z4071⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4664,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1424 32),Z5570,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2295,Z7776,Z2295,Z2295⟩,(R u119 Z3255 119)⟩,⟨⟨(R u10 Z567 10),Z4971,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1624,Z5742,Z1624,Z1624⟩,(R u112 Z2477 112),Z3543⟩,⟨⟨Z941,Z5116,Z941,Z941⟩,⟨Z1850,(R (R Z7015 u37 37) u101 101),Z1850,Z1850⟩,(R u118 (R Z2781 u117 117) 118),Z3831⟩,⟨⟨(R u119 Z1181 119),Z5375,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2135,(R (R Z7539 u37 37) u101 101),Z2135,Z2135⟩,Z3029,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4152,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5384,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u10 Z2156 10),Z7549,(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z3046⟩,⟨⟨Z309,Z4692,Z309,Z309⟩,⟨(R u96 Z1445 96),Z5589,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2328,(R (R Z7800 u37 37) u101 101),Z2328,Z2328⟩,Z3319⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4978,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R u96 Z1645 96),Z5768,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2501 49),Z3613⟩,⟨⟨Z968,Z5121,Z968,Z968⟩,⟨Z1860,(R (R (R (R Z7120 u25 25) u37 37) u89 89) u101 101),Z1860,Z1860⟩,(R u119 Z2818 119),Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4252,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1236 96),Z5435,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2201,(R (R Z7606 u37 37) u101 101),Z2201,Z2201⟩,Z3093⟩,⟨⟨Z354,Z4905,Z354,Z354⟩,⟨Z1508,Z5611,Z1508,Z1508⟩,(R u48 Z2360 48),Z3373⟩,⟨⟨Z656,Z5000,Z656,Z656⟩,⟨(R (R Z1737 u2 2) u50 50),Z5868,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R u113 Z2556 113),Z3651⟩,⟨⟨Z1029,Z5177,Z1029,Z1029⟩,⟨(R u118 Z1970 118),(R (R Z7347 u25 25) u89 89),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u119 (R u118 Z2870 118) 119),Z3879⟩⟩,⟨⟨⟨Z180,Z4399,Z180,Z180⟩,⟨Z1351,Z5476,Z1351,Z1351⟩,⟨Z2229,(R (R Z7702 u25 25) u89 89),Z2229,Z2229⟩,Z3141⟩,⟨⟨(R u10 Z472 10),Z4930,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1549 96),Z5634,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2402 48),Z3433⟩,⟨⟨Z724,Z5034,Z724,Z724⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6830 u25 25) u89 89),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z2647,Z3716⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5317,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u48 Z2041 48),(R (R Z7438 u25 25) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z2968 u50 50) u57 57),Z4027⟩⟩,⟨⟨⟨Z263,Z4564,Z263,Z263⟩,⟨Z1403,Z5516,Z1403,Z1403⟩,⟨(R u48 Z2255 48),(R (R Z7741 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3207 u128 128)⟩,⟨⟨Z550,Z4957,Z550,Z550⟩,⟨(R u32 Z1582 32),Z5692,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2434 112),Z3500⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5089,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1824,(R (R Z6951 u37 37) u101 101),Z1824,Z1824⟩,Z2678,Z3774⟩,⟨⟨(R u118 Z1140 118),Z5346,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2084,(R (R Z7515 u25 25) u89 89),Z2084,Z2084⟩,Z2997,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4179,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u119 Z1194 119),Z5396,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2168,(R (R (R (R Z7580 u25 25) u37 37) u89 89) u101 101),Z2168,Z2168⟩,Z3052⟩,⟨⟨Z316,Z4737,Z316,Z316⟩,⟨(R u96 Z1452 96),Z5596,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2342 u101 101),(R (R Z7806 u37 37) u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3326⟩,⟨⟨Z621,Z4982,Z621,Z621⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5800,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u113 Z2509 113),Z3617⟩,⟨⟨(R Z988 u81 81),Z5129,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1869,(R (R Z7146 u37 37) u101 101),Z1869,Z1869⟩,(R u119 Z2822 119),Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4288,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1244 96),Z5441,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2209,Z7615,Z2209,Z2209⟩,(R Z3103 u128 128)⟩,⟨⟨Z385,Z4909,Z385,Z385⟩,⟨(R u32 Z1520 32),Z5617,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2364 48),Z3395⟩,⟨⟨(R Z668 u69 69),Z5012,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1752,Z6765,Z1752,Z1752⟩,(R u113 Z2603 113),Z3672⟩,⟨⟨Z1038,Z5236,Z1038,Z1038⟩,⟨Z1995,Z7359,Z1995,Z1995⟩,(R u113 Z2924 113),Z3883⟩⟩,⟨⟨⟨Z191,Z4432,Z191,Z191⟩,⟨(R (R Z1357 u74 74) u89 89),Z5489,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2233,(R (R (R (R Z7709 u25 25) u37 37) u89 89) u101 101),Z2233,Z2233⟩,(R Z3153 u117 117)⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4938,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1559 96),Z5641,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2406 48),Z3446⟩,⟨⟨(R Z749 u16 16),Z5040,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1799,(R (R Z6836 u25 25) u89 89),Z1799,Z1799⟩,(R (R Z2652 u50 50) u51 51),Z3741⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5321,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u48 Z2050 48),(R (R Z7453 u37 37) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2975,Z4043⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4596,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R Z1408 u89 89),Z5542,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2274 112),Z7752,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R (R Z3235 u55 55) u64 64)⟩,⟨⟨Z559,Z4961,Z559,Z559⟩,⟨(R u96 Z1602 96),Z5718,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2453,Z3510⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5095,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1839,(R (R Z6985 u25 25) u89 89),Z1839,Z1839⟩,(R u118 Z2771 118),Z3799⟩,⟨⟨Z1165,Z5353,Z1165,Z1165⟩,⟨Z2112,Z7522,Z2112,Z2112⟩,Z3009,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4216,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1212 32),Z5403,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2183,(R (R Z7587 u25 25) u89 89),Z2183,Z2183⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z326 u3 3),Z4744,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1463,Z5601,Z1463,Z1463⟩,⟨(R Z2346 u101 101),Z7822,(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3337⟩,⟨⟨Z633,Z4986,Z633,Z633⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5822,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R u113 (R Z2521 u81 81) 113) u117 117),Z3632⟩,⟨⟨Z993,Z5158,Z993,Z993⟩,⟨(R Z1946 u37 37),(R (R Z7296 u25 25) u89 89),(R Z1946 u37 37),(R Z1946 u37 37)⟩,(R u119 (R Z2836 u117 117) 119),Z3868⟩⟩,⟨⟨⟨Z141,Z4312,Z141,Z141⟩,⟨Z1307,Z5447,Z1307,Z1307⟩,⟨Z2217,(R (R (R (R Z7689 u25 25) u37 37) u89 89) u101 101),Z2217,Z2217⟩,Z3109⟩,⟨⟨(R Z403 u80 80),Z4914,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u32 Z1531 32),Z5623,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2378 112),Z3417⟩,⟨⟨(R u10 Z676 10),Z5019,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1760,(R (R Z6798 u37 37) u101 101),Z1760,Z1760⟩,(R u119 (R u113 Z2613 113) 119),Z3680⟩,⟨⟨(R u85 Z1070 85),Z5242,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2010,(R (R Z7371 u37 37) u101 101),Z2010,Z2010⟩,(R u113 Z2936 113),Z3976⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4452,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1368,Z5501,Z1368,Z1368⟩,⟨Z2237,(R (R Z7715 u25 25) u89 89),Z2237,Z2237⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z519,Z4944,Z519,Z519⟩,⟨Z1572,Z5652,Z1572,Z1572⟩,(R u48 Z2410 48),Z3460⟩,⟨⟨Z767,Z5046,Z767,Z767⟩,⟨Z1813,(R (R Z6848 u37 37) u101 101),Z1813,Z1813⟩,Z2668,Z3761⟩,⟨⟨(R u85 Z1129 85),Z5332,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2065 112),(R (R Z7466 u37 37) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2986,Z4060⟩⟩,⟨⟨⟨Z290,Z4627,Z290,Z290⟩,⟨Z1413,Z5559,Z1413,Z1413⟩,⟨(R u112 Z2281 112),(R (R Z7773 u37 37) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u119 Z3251 119)⟩,⟨⟨Z563,Z4968,Z563,Z563⟩,⟨(R u96 Z1606 96),Z5733,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2472 112),Z3534⟩,⟨⟨(R Z933 u81 81),Z5104,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1846,(R (R Z7010 u37 37) u101 101),Z1846,Z1846⟩,(R u118 Z2775 118),Z3827⟩,⟨⟨(R u85 Z1175 85),Z5362,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2131,Z7528,Z2131,Z2131⟩,(R (R Z3023 u51 51) u57 57),Z4115⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4231,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u32 Z1221 32),Z5424,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2187 u74 74),Z7594,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3086⟩,⟨⟨(R Z347 u69 69),Z4861,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1501 85),Z5607,(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u48 Z2350 48),Z3353⟩,⟨⟨Z647,Z4992,Z647,Z647⟩,⟨Z1712,Z5845,Z1712,Z1712⟩,(R u113 Z2552 113),Z3641⟩,⟨⟨Z1016,Z5164,Z1016,Z1016⟩,⟨(R u118 Z1966 118),(R (R Z7343 u25 25) u89 89),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R (R (R Z2864 u54 54) u55 55) u64 64),Z3875⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4344,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1325,Z5467,Z1325,Z1325⟩,⟨Z2225,(R (R Z7695 u25 25) u89 89),Z2225,Z2225⟩,(R Z3130 u57 57)⟩,⟨⟨(R u65 Z447 65),Z4920,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1535 32),Z5630,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2388 112),Z3424⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5027,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1765,(R (R Z6807 u25 25) u89 89),Z1765,Z1765⟩,(R u113 Z2617 113),Z3703⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5261,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2025 u101 101),Z7377,(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z2959,Z4011⟩⟩,⟨⟨⟨Z255,Z4468,Z255,Z255⟩,⟨Z1380,Z5512,Z1380,Z1380⟩,⟨Z2242,(R (R Z7722 u25 25) u89 89),Z2242,Z2242⟩,(R u118 Z3189 118)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4952,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),Z5667,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2430 112),Z3493⟩,⟨⟨(R Z773 u80 80),Z5060,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1818,(R (R Z6860 u37 37) u101 101),Z1818,Z1818⟩,Z2674,Z3765⟩,⟨⟨(R u118 Z1134 118),Z5342,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2073 112),Z7495,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2993,Z4072⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4668,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1425 32),Z5571,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2301,Z7780,Z2301,Z2301⟩,Z3256⟩,⟨⟨(R Z590 u16 16),Z4972,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u32 Z1632 32),Z5746,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2478 112),Z3566⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5117,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1852,(R (R Z7057 u25 25) u89 89),Z1852,Z1852⟩,(R u118 (R Z2782 u117 117) 118),Z3842⟩,⟨⟨(R u85 Z1185 85),Z5377,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2136,(R (R Z7540 u37 37) u101 101),Z2136,Z2136⟩,Z3031,Z4128⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19774 ok19774)
