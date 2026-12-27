import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s33594 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244397) (lf 286725) (lf 286725)) (node (lf 11363716799950966136882) (lf 8043537107742221467678) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948553) (lf 738678859641421846) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 9002893895968383074326) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14228357272) (lf 981868287690563608) (lf 14228357272) (lf 14228357272)) (node (lf 16711622825) (lf 8043744278822639026216) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 891802890870751265) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084845) (lf 1126015363751493658) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270361) (lf 1144031961552699427) (lf 270361) (lf 270361)) (node (lf 516145) (lf 7896125297933001785398) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 945864784204152902) (lf 14967070927) (lf 14967070927)) (node (lf 3293449) (lf 7231925408891845099558) (lf 3293449) (lf 3293449))) (node (node (lf 1925295) (lf 8043537104443686584344) (lf 1925295) (lf 1925295)) (node (lf 7969930299079227113608) (lf 9298239989218691383372) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057873101) (lf 7305649318299359805448) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473723) (lf 8781596042767016542276) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 40134926016521) (lf 40134926016521)) (node (lf 9002857885867424759972) (lf 7527109338470707314718) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327672045651) (lf 1157555956185153558) (lf 64327672045651) (lf 64327672045651)) (node (lf 1684415537923154006) (lf 882795691481792538) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 118209782210711) (lf 1134993975837745182) (lf 118209782210711) (lf 118209782210711)) (node (lf 16845889723) (lf 8043699245025388494892) (lf 16845889723) (lf 16845889723)) (node (lf 6241869907) (lf 801732001794506790) (lf 6241869907) (lf 6241869907)) (node (lf 9445872513899808129212) (lf 6567788577942053109796) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125905692598437) (lf 6198808649475800924176) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515681) (lf 7896134307331279798330) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 1071972170840522834) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490073) (lf 9076689888258703278118) (lf 3490073) (lf 3490073))) (node (node (lf 11142328850567662002214) (lf 7526983236581629083676) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7315628109) (lf 9298276019115222040654) (lf 7315628109) (lf 7315628109)) (node (lf 9298226494919463764140) (lf 8707664918298619166728) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3162439) (lf 8781713137456840015942) (lf 3162439) (lf 3162439)))) (node (node (node (lf 3020136465) (lf 3187075) (lf 3020136465) (lf 3020136465)) (node (lf 105015642841255) (lf 8855364983772758523934) (lf 105015642841255) (lf 105015642841255)) (node (lf 65426915254343) (lf 97867339808794) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077785) (lf 1098969576328445978) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 50029859676187) (lf 1080959575597105187) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 7600959373956556062766) (lf 12685107357) (lf 12685107357)) (node (lf 137453853442267) (lf 1157560355305472038) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445881521099734106302) (lf 9002812838871671652388) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12215189671) (lf 8043537100045640073232) (lf 12215189671) (lf 12215189671)) (node (lf 125908377215173) (lf 9298276008120105762874) (lf 125908377215173) (lf 125908377215173)) (node (lf 2900002) (lf 1157559260491448428) (lf 2900002) (lf 2900002)) (node (lf 3309861) (lf 9002893911361545863218) (lf 3309861) (lf 3309861))) (node (node (lf 3288670225) (lf 8043564128240474112028) (lf 3288670225) (lf 3288670225)) (node (lf 647239) (lf 9372063002007264231514) (lf 647239) (lf 647239)) (node (lf 140203773255855) (lf 9224479997138087886856) (lf 140203773255855) (lf 140203773255855)) (node (lf 3162451) (lf 1099008059235991656) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 7527109343968265453608) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 134151224066074) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702429936701104186) (lf 1071964470836232218) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 52228882915351) (lf 1135017065582231587) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341879) (lf 7600896326860307644468) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 1157560356110778418) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 9224263839749136498724) (lf 3219847) (lf 3219847))) (node (node (lf 101716168335497) (lf 9298077826646756917264) (lf 101716168335497) (lf 101716168335497)) (node (lf 14362984647) (lf 9372026963314640552008) (lf 14362984647) (lf 14362984647)) (node (lf 1621361843598065704) (lf 9224047651573859532808) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3408175) (lf 1062947375842918450) (lf 3408175) (lf 3408175))) (node (node (lf 1378131176279400482) (lf 9371783744745506291740) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436465225) (lf 882794046778015752) (lf 5436465225) (lf 5436465225)) (node (lf 9445818464107209818288) (lf 7305649325995941199894) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3473761)))) (node (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (node (lf 12416622771) (lf 6862972508620426952734) (lf 12416622771) (lf 12416622771)) (node (lf 1728595) (lf 801729254424723478) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 8781596017478249103382) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237015) (lf 981870486713819164) (lf 1237015) (lf 1237015)) (node (lf 67624059232307) (lf 9298140890235679752232) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901657) (lf 945846092506480676) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419804) (lf 135247849914394) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319065) (lf 1144034160575987747) (lf 1319065) (lf 1319065)) (node (lf 1056825) (lf 8855364996966898057270) (lf 1056825) (lf 1056825)) (node (lf 17114587351) (lf 1062958374515998790) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 8707664934791293583398) (lf 3211535) (lf 3211535))) (node (node (lf 7315234853) (lf 8043699234030272217112) (lf 7315234853) (lf 7315234853)) (node (lf 972891882211803272) (lf 9372081008709192351820) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 139104396091621) (lf 8781388844198808289288) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375425) (lf 1062957271447568452) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152083657170948) (lf 3162487) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 65424633258023) (lf 8043618172535514284062) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307530437) (lf 1157560354231730198) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672215) (lf 1062939679260966938) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117659959230615) (lf 954855485616750627) (lf 117659959230615) (lf 117659959230615)) (node (lf 4094124085) (lf 8043708252224643252268) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978075) (lf 891803996489564198) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243728991) (lf 747687705076613156) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1026919682631073957) (lf 8043483056850111528976) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105505) (lf 9371873833230728282170) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 1108000967859552338) (lf 2105567) (lf 2105567)) (node (lf 3277083) (lf 8781596026274342125606) (lf 3277083) (lf 3277083))) (node (node (lf 12819226791) (lf 8043492070646436053020) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629957) (lf 9372081013107238862932) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574767) (lf 7748515291257270468616) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293511) (lf 1071972167417921618) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5167751173) (lf 3309947) (lf 5167751173) (lf 5167751173)) (node (lf 135801968418967) (lf 8855419026968287068190) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003799) (lf 107762944606234) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955257345633878072) (lf 891810587452260378) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1270064574955225115) (lf 981883680853491747) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091061) (lf 8855364992568851546158) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 891810593559330866) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 7748515306650433257508) (lf 2105473) (lf 2105473))) (node (node (lf 57727112241189) (lf 8043591143241168617488) (lf 57727112241189) (lf 57727112241189)) (node (lf 125358554284229) (lf 9371864833728054919240) (lf 125358554284229) (lf 125358554284229)) (node (lf 15906676933) (lf 1157559260625666158) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 891810589734125618) (lf 3227943) (lf 3227943))) (node (node (lf 11879702697) (lf 8043591149838238384156) (lf 11879702697) (lf 11879702697)) (node (lf 7449731143) (lf 9372081032898448162936) (lf 7449731143) (lf 7449731143)) (node (lf 1144046262788145326) (lf 882787994900316182) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3293523) (lf 9224480052113669275756) (lf 3293523) (lf 3293523)))) (node (node (node (lf 5435957257) (lf 756683904920084496) (lf 5435957257) (lf 5435957257)) (node (lf 8120639541) (lf 9297996775047603634216) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 137449758998554) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204713140411) (lf 945864778902454298) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 4228112407) (lf 1080976068271767587) (lf 4228112407) (lf 4228112407)) (node (lf 12819325111) (lf 9371864822732938641460) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 107759119400993) (lf 16980353229) (lf 16980353229)) (node (lf 3285391) (lf 9002956954059747770404) (lf 3285391) (lf 3285391))) (node (node (lf 828759099802173604) (lf 9372026932528314974224) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 57729259986953) (lf 8043708269816829296716) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846282987) (lf 882780298318921736) (lf 16846282987) (lf 16846282987)) (node (lf 3277107) (lf 9224434984231558283314) (lf 3277107) (lf 3277107))) (node (node (lf 102266796671155) (lf 9371864809538799108124) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965261) (lf 945844441561317384) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 9002749780780306956310) (lf 68727597867093) (lf 68727597867093)) (lf 3162467)))) (node (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 134702859460787) (lf 8043564129339985739806) (lf 134702859460787) (lf 134702859460787)) (node (lf 185823505596499) (lf 1157533965952270358) (lf 185823505596499) (lf 185823505596499)) (node (lf 1117027413064843444) (lf 1098960780235964438) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 47832447049751) (lf 819741997224189982) (lf 47832447049751) (lf 47832447049751)) (node (lf 11584834534455804051482) (lf 9298275998224501112872) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564384921) (lf 1157555957124677668) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792886373586534460) (lf 1108015258624950298) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 417827) (lf 1144050653250650147) (lf 417827) (lf 417827)) (node (lf 1564849) (lf 9298140897932261146678) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 1157559257941311558) (lf 17114587295) (lf 17114587295)) (node (lf 3227927) (lf 9224173768856100552742) (lf 3227927) (lf 3227927))) (node (node (lf 12684992677) (lf 9372080980121890029592) (lf 12684992677) (lf 12684992677)) (node (lf 22146564172) (lf 9298122896727891165262) (lf 22146564172) (lf 22146564172)) (node (lf 132507057627309) (lf 7231871349203642138632) (lf 132507057627309) (lf 132507057627309)) (node (lf 3506497) (lf 9076861041537218084932) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92369178460297) (lf 3309943) (lf 92369178460297) (lf 92369178460297)) (node (lf 93696104730989123407855654) (lf 9371783745845017919518) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 90170758299674) (lf 134704470319301) (lf 134704470319301)) (node (lf 139654621749462) (lf 1125990074983677978) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 84628054252200188107210760) (lf 927836086473162787) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074925) (lf 8043591159733843034158) (lf 4094074925) (lf 4094074925)) (node (lf 6107586587) (lf 91270270484518) (lf 6107586587) (lf 6107586587)) (node (lf 115457138711704186634747966) (lf 9076545771971115532324) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1368103) (lf 7379409277394614468624) (lf 1368103) (lf 1368103)) (node (lf 46734143692805) (lf 9371909862027747311674) (lf 46734143692805) (lf 46734143692805)) (node (lf 2105565) (lf 141303082745960) (lf 2105565) (lf 2105565)) (node (lf 3391773) (lf 9224434977634488516646) (lf 3391773) (lf 3391773))) (node (node (lf 1071961176731410598) (lf 9371657643955939688476) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 129757137731789) (lf 9372026971011221946454) (lf 129757137731789) (lf 129757137731789)) (node (lf 1648386740367253550) (lf 7748524298456525225992) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3490121) (lf 9076861049233799479378) (lf 3490121) (lf 3490121)))) (node (node (node (lf 3154370577) (lf 3441021) (lf 3154370577) (lf 3154370577)) (node (lf 7010591510958326464662) (lf 9298239963929923944478) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 115459526115354) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315055288) (lf 1071954575231434778) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 4093878299) (lf 1135007169977434147) (lf 4093878299) (lf 4093878299)) (node (lf 9298010295745849426076) (lf 9150548926545760272430) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369941) (lf 97867340251186) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 9076680879959936892964) (lf 1056881) (lf 1056881))) (node (node (lf 89462576903014139050622984) (lf 8043618164838932889616) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1468220762757857351) (lf 9298086864632337252424) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15369543845) (lf 1157560360539963508) (lf 15369543845) (lf 15369543845)) (node (lf 3375401) (lf 9076689894855773044786) (lf 3375401) (lf 3375401))) (node (node (lf 11879686289) (lf 7527109337371195686940) (lf 11879686289) (lf 11879686289)) (node (lf 1071978771065200838) (lf 725162012505718792) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 62129856946257) (lf 1062931982679490582) (lf 62129856946257) (lf 62129856946257)) (lf 3539285))) (node (node (node (lf 114359947894920) (lf 837748699420712976) (lf 114359947894920) (lf 114359947894920)) (node (lf 12416639157) (lf 8855355982071061905448) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 747687706754334756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 138004481663163) (lf 1098987168514752538) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 104464343359638) (lf 963883575726948387) (lf 104464343359638) (lf 104464343359638)) (node (lf 12819292335) (lf 9150666023434607001652) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 1062957275004371012) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 1071946878650482724) (lf 3350935) (lf 3350935))) (node (node (lf 828759099802157192) (lf 6198808653873847435288) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 99135754527527676485861384) (lf 9150539935839179931724) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68727060930637) (lf 1062924286098096136) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424565) (lf 891820485338775620) (lf 3424565) (lf 3424565))) (node (node (lf 12483739827) (lf 8043744272225569259548) (lf 12483739827) (lf 12483739827)) (node (lf 7583965201) (lf 1062938031873163272) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768852) (lf 7231871356900223533078) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3309923)))) (node (node (node (node (lf 40133852209157) (lf 3441009) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416622757) (lf 6863008537417445982238) (lf 12416622757) (lf 12416622757)) (node (lf 14631469267) (lf 141297311350806) (lf 14631469267) (lf 14631469267)) (node (lf 69827109511255) (lf 9224470997635414523926) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1252047979033116695) (lf 963857187447529502) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 138001394393267) (lf 7527109346167288709164) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885001) (lf 1125990077601628196) (lf 16711885001) (lf 16711885001)) (node (lf 139105067180221) (lf 1126030756914511898) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10773096719422698307588) (lf 6198790635077291409424) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1548465) (lf 8855337977568157040698) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 115459526295634) (lf 761937) (lf 761937)) (node (lf 3375385) (lf 9076680881059448520742) (lf 3375385) (lf 3375385))) (node (node (lf 130304812884133) (lf 6641539521041959993372) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315529805) (lf 9298140911126400680014) (lf 7315529805) (lf 7315529805)) (node (lf 9298240007368016167116) (lf 7231925392399170682888) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3195205) (lf 9076743949046417866822) (lf 3195205) (lf 3195205)))) (node (node (node (lf 900812294652559497) (lf 3449251) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135802102669491) (lf 8043699237328807100446) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832804037) (lf 91270269943834) (lf 14832804037) (lf 14832804037)) (node (lf 139654554370230) (lf 945847186716147738) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 14563877015) (lf 918829986595848227) (lf 14563877015) (lf 14563877015)) (node (lf 8389107757) (lf 8043618181331607306286) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 1157555957258895398) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889967) (lf 7748434241857140441124) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 100617059377319) (lf 8043492064049366286352) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459212463588810756) (lf 9371927876426256826426) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1777825) (lf 137449758998632) (lf 1777825) (lf 1777825)) (node (lf 3178789) (lf 7748515314347014651954) (lf 3178789) (lf 3178789))) (node (node (lf 7583703087) (lf 7527046286976412385308) (lf 7583703087) (lf 7583703087)) (node (lf 7449747535) (lf 9150666044325327929434) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735727) (lf 8707809033486695284744) (lf 140203907735727) (lf 140203907735727)) (node (lf 3244363) (lf 9224444009022999085138) (lf 3244363) (lf 3244363)))) (node (node (node (lf 148437157003280) (lf 3383707) (lf 148437157003280) (lf 148437157003280)) (node (lf 9076653869361651826838) (lf 9371756729744811786280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 129753177489434) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979451) (lf 891820483057057818) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120958896832669) (lf 918844280247222307) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228341791) (lf 9372026949020989390894) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 1071954578654478386) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 8707755005684329529380) (lf 2105585) (lf 2105585))) (node (node (lf 97318121824421) (lf 7896107262643771342864) (lf 97318121824421) (lf 97318121824421)) (node (lf 118211393167559) (lf 8855419050058031251528) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129453998121) (lf 6051207670890045292552) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522857) (lf 8781596032871411892274) (lf 3522857) (lf 3522857))) (node (node (lf 16174686353) (lf 8043618171436002656284) (lf 16174686353) (lf 16174686353)) (node (lf 1071978771065200838) (lf 738678858701897736) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 111225898279994892218925104) (lf 1125982378402201622) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3318163))) (node (node (node (lf 12147990681) (lf 1080943082922598416) (lf 12147990681) (lf 12147990681)) (node (lf 12416622761) (lf 7896134297435675148328) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 801730902282879012) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034554964132026) (lf 1062964968028782618) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 999903581619609750) (lf 1135020364117164067) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325167) (lf 8043618185729653817398) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 1157559257807093828) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 9076870031144286797860) (lf 3514795) (lf 3514795))) (node (node (lf 15772115117) (lf 6198817661073102192664) (lf 15772115117) (lf 15772115117)) (node (lf 114912455614601) (lf 8855419052257054507084) (lf 114912455614601) (lf 114912455614601)) (node (lf 1639378441600868428) (lf 1125974681820807176) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3473719) (lf 9076689904751377694788) (lf 3473719) (lf 3473719))) (node (node (lf 64325524299827) (lf 9371927859933582409756) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448465) (lf 1157560353292206088) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 7748515298953851863062) (lf 139104933028053) (lf 139104933028053)) (lf 3260777))))) (node (node (node (node (node (lf 17314365444) (lf 3309933) (lf 17314365444) (lf 17314365444)) (node (lf 11363716797751741530148) (lf 6862963501421172195358) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14027399313) (lf 738672810918182934) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461525) (lf 9076680872263355498518) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14228553880) (lf 711654505380560924) (lf 14228553880) (lf 14228553880)) (node (lf 16711622809) (lf 9371909852132142661672) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 891802896977936420) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084797) (lf 129749620686874) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270353) (lf 1080983764853276707) (lf 270353) (lf 270353)) (node (lf 1056831) (lf 9298077847537477845046) (lf 1056831) (lf 1056831)) (node (lf 17114587355) (lf 1157540566243360838) (lf 17114587355) (lf 17114587355)) (node (lf 3326217) (lf 7305712385186817523750) (lf 3326217) (lf 3326217))) (node (node (lf 1925307) (lf 9371765728147973521432) (lf 1925307) (lf 1925307)) (node (lf 936859236700815496) (lf 9372026965513663807564) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057873069) (lf 7748371176069194350600) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506491) (lf 9002956971651933814852) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 40134926082057) (lf 40134926082057)) (node (lf 1499191) (lf 7600896314765679738910) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 1098966829831716886) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684415537923153974) (lf 891802890870751258) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 100066162573463) (lf 1144001175226703902) (lf 100066162573463) (lf 100066162573463)) (node (lf 16845856947) (lf 9150503889449974857772) (lf 16845856947) (lf 16845856947)) (node (lf 51133398278171) (lf 1157522971909570598) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872510601273245884) (lf 7231871364596804927524) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 125906229469349) (lf 6862891436130552741904) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105529) (lf 8043708259921224646714) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 1157555960211685458) (lf 1827037) (lf 1827037)) (node (lf 3522841) (lf 9224263840848648126502) (lf 3522841) (lf 3522841))) (node (node (lf 11879702695) (lf 7600770212876601507868) (lf 11879702695) (lf 11879702695)) (node (lf 893005) (lf 9372062995410194464846) (lf 893005) (lf 893005)) (node (lf 9298240007367613317292) (lf 9002812823478508863496) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3211591) (lf 9224434995226674561094) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5167620113) (lf 3219847) (lf 5167620113) (lf 5167620113)) (node (lf 105015642841239) (lf 9371873817837565493278) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470535) (lf 97865192325146) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528306077753) (lf 1107976775717404698) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 50031738724379) (lf 1135002771930857507) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 8855337970971087274030) (lf 16980091067) (lf 16980091067)) (node (lf 137453719216338) (lf 1125991177113255974) (lf 137453719216338) (lf 137453719216338)) (node (lf 9445881521099733975230) (lf 9076599815166644076580) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12215238823) (lf 7379481334988652527632) (lf 12215238823) (lf 12215238823)) (node (lf 1026937276964864197) (lf 9372062984415078187066) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1925349) (lf 1157560360003092588) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 9076680887656518287410) (lf 3326245) (lf 3326245))) (node (node (lf 7583703081) (lf 8855220867485170778140) (lf 7583703081) (lf 7583703081)) (node (lf 778319) (lf 9298276037806919712880) (lf 778319) (lf 778319)) (node (lf 1144046262788374734) (lf 738672804676976662) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3195219) (lf 1126029657402867816) (lf 3195219) (lf 3195219)))) (node (node (node (lf 139273) (lf 3539327) (lf 139273) (lf 139273)) (node (lf 8120639543) (lf 8043618178033072422952) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164759) (lf 141303619682330) (lf 135804116164759) (lf 135804116164759)) (node (lf 1702428837122097210) (lf 1098986069003108378) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 4228112411) (lf 927853678659469347) (lf 4228112411) (lf 4228112411)) (node (lf 4228243487) (lf 8043618184630142189620) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1157562555134066738) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 945846088681275428) (lf 3227907) (lf 3227907))) (node (node (lf 97318121808009) (lf 9371864802941729341456) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 9298276015816687157320) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 738665108095582216) (lf 16040960235) (lf 16040960235)) (node (lf 3440943) (lf 1098976173398753330) (lf 3440943) (lf 3440943))) (node (node (lf 1378133375302656034) (lf 8043681221830785957916) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7583965263) (lf 1157532865501102088) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731607728) (lf 7748371183765775745046) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3490145)))) (node (node (node (node (lf 303109) (lf 3244399) (lf 303109) (lf 303109)) (node (lf 134702591025331) (lf 7379481342685233922078) (lf 134702591025331) (lf 134702591025331)) (node (lf 50033618231379) (lf 1157522970835828758) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982748884) (lf 9002956946363166375958) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 30238650343447) (lf 1134992876326117404) (lf 30238650343447) (lf 30238650343447)) (node (lf 67624059232283) (lf 9371927866530652176424) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384981) (lf 90170758856740) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658419772) (lf 137447141605402) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319057) (lf 1135039055815114787) (lf 1319057) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 9150512902146787754038) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 1157554859894734918) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 8781451911086266007590) (lf 3244303) (lf 3244303))) (node (node (lf 11068532865974057410596) (lf 9298077831044803428376) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 6107553869) (lf 8043744299713359953998) (lf 6107553869) (lf 6107553869)) (node (lf 132507057823917) (lf 9076536749378697986056) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408193) (lf 1098986069003403332) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110511187435657) (lf 3211639) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633258007) (lf 8855274911780210950174) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564368595) (lf 1125988427595989014) (lf 14564368595) (lf 14564368595)) (node (lf 140204444672183) (lf 1071946878649925658) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117659959279767) (lf 981877083783626787) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094124077) (lf 9298140892434703007788) (lf 4094124077) (lf 4094124077)) (node (lf 6376087579) (lf 1157533967026012198) (lf 6376087579) (lf 6376087579)) (node (lf 69827243728959) (lf 8707610890496253411364) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 125355869667493) (lf 6198817656675055681552) (lf 125355869667493) (lf 125355869667493)) (node (lf 9445588753034933305504) (lf 8043735281518988918842) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 1157560358258262098) (lf 1826977) (lf 1826977)) (node (lf 3293467) (lf 9002956955159259398182) (lf 3293467) (lf 3293467))) (node (node (lf 16040452263) (lf 8855148809891132719132) (lf 16040452263) (lf 16040452263)) (node (lf 1062970472298815684) (lf 9150566962934502342742) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129856700463) (lf 8707745983091911983112) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342663) (lf 1098993765584797778) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5167751197) (lf 3375485) (lf 5167751197) (lf 5167751197)) (node (lf 105015642742935) (lf 9150566932148176764958) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907479) (lf 108862456250394) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153058410315284696) (lf 945853783786012698) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1270064576834273307) (lf 918834384642424867) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12684992669) (lf 9150512897748741242926) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 1157533967831318578) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 882795693897973796) (lf 1056895) (lf 1056895))) (node (node (lf 57727649128487) (lf 7527091316375616405520) (lf 57727649128487) (lf 57727649128487)) (node (lf 125358554316997) (lf 8043708267617806041160) (lf 125358554316997) (lf 125358554316997)) (node (lf 15906676901) (lf 1157560360137310318) (lf 15906676901) (lf 15906676901)) (node (lf 3260711) (lf 8707755013380910923826) (lf 3260711) (lf 3260711))) (node (node (lf 11879702673) (lf 6863008536317934354460) (lf 11879702673) (lf 11879702673)) (node (lf 7449862223) (lf 17247830049) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696787118) (lf 891795194289274902) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3342675) (lf 9224480053213180903534) (lf 3342675) (lf 3342675)))) (node (node (node (lf 44533509398537) (lf 774698303698001936) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825541145) (lf 9371783751342576058408) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571270) (lf 141304022384666) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067032763) (lf 108858631045146) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 6375596055) (lf 1117004865827602467) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 8855364995867386429492) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 107762944901188) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 9076743930354720194596) (lf 3293443) (lf 3293443))) (node (node (lf 792726454291169416) (lf 9372062961325334003728) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729259970569) (lf 8855365009061525962828) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958123) (lf 891787497707880456) (lf 1958123) (lf 1958123)) (node (lf 3309875) (lf 9003083062545895768114) (lf 3309875) (lf 3309875))) (node (node (lf 102266796671155) (lf 8043708243428550230044) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436448785) (lf 1157540562082611208) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 9076536757075279380502) (lf 68727597867061) (lf 68727597867061)) (lf 3195235)))) (node (node (node (node (lf 13745036271621) (lf 3342703) (lf 13745036271621) (lf 13745036271621)) (node (lf 12148170917) (lf 8855220868584682405918) (lf 12148170917) (lf 12148170917)) (node (lf 120410953392339) (lf 945844442500841494) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041811574325428) (lf 1107967979624923158) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1252030385236410391) (lf 837756396002107422) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 11585104751533025091634) (lf 9372062974519473537064) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564368585) (lf 1157559255659610148) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245805) (lf 1126029657402867738) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1351717) (lf 1144052852273938467) (lf 1351717) (lf 1351717)) (node (lf 1564833) (lf 9372026953419035902006) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 1107994370789785670) (lf 778333) (lf 778333)) (node (lf 3277079) (lf 7305793449980110340134) (lf 3277079) (lf 3277079))) (node (node (lf 15906218149) (lf 6198817663272125448220) (lf 15906218149) (lf 15906218149)) (node (lf 22146662476) (lf 9371909873022863589454) (lf 22146662476) (lf 22146662476)) (node (lf 139104127590605) (lf 7748380183268449107976) (lf 139104127590605) (lf 139104127590605)) (node (lf 3522881) (lf 8707809067571555745862) (lf 3522881) (lf 3522881)))) (node (node (node (lf 109961364504713) (lf 3342711) (lf 109961364504713) (lf 109961364504713)) (node (lf 93696104730989123407855638) (lf 7600959365160463040542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916741) (lf 90168610816026) (lf 14295916741) (lf 14295916741)) (node (lf 139654621749430) (lf 801731996492808218) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 10330573028833030774792) (lf 981879282806915107) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094074909) (lf 7896026214343152943150) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 141298385092646) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186634616894) (lf 9224119724561060380708) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1324083581899038754) (lf 7526983229984559317008) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 46734412128261) (lf 8855419042361449857082) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810593) (lf 141303216980072) (lf 1810593) (lf 1810593)) (node (lf 3440925) (lf 9224443984833743274022) (lf 3440925) (lf 3440925))) (node (node (lf 1450033) (lf 6862945485923151052828) (lf 1450033) (lf 1450033)) (node (lf 129757137707204) (lf 9298276023513268551766) (lf 129757137707204) (lf 129757137707204)) (node (lf 1648379043718479918) (lf 891787499989942280) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3539273) (lf 9224435001823744327762) (lf 3539273) (lf 3539273)))) (node (node (node (lf 5301854225) (lf 3506557) (lf 5301854225) (lf 5301854225)) (node (lf 9076653869361651925158) (lf 9372026940224896368670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 141301337702426) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410180837560) (lf 1098976173398310938) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 6241361947) (lf 918836583665713187) (lf 6241361947) (lf 6241361947)) (node (lf 1564735) (lf 9371909855430677545006) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 141299190399026) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 9224254832549881741348) (lf 2105599) (lf 2105599))) (node (node (lf 89464347826477860678582308) (lf 9297996761853464100880) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 179225630408775) (lf 9371873840927309676616) (lf 179225630408775) (lf 179225630408775)) (node (lf 1099008066820014244) (lf 1157562559563251828) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424553) (lf 9224263847445717893170) (lf 3424553) (lf 3424553))) (node (node (lf 16174686381) (lf 7600896313666168111132) (lf 16174686381) (lf 16174686381)) (node (lf 122059751022790) (lf 74769005494280) (lf 122059751022790) (lf 122059751022790)) (node (lf 62129722695761) (lf 1071939182068449302) (lf 62129722695761) (lf 62129722695761)) (lf 3359063))) (node (node (node (lf 114361021759633) (lf 918813493921341456) (lf 114361021759633) (lf 114361021759633)) (node (lf 12416639145) (lf 9150503887250951602216) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061472918) (lf 1157516374705487908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144052860663447770) (lf 1107994367903711258) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 122056529404054) (lf 981897974504865827) (lf 122056529404054) (lf 122056529404054)) (node (lf 12819292319) (lf 9372026952319524274228) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 1157554859760517188) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 1098968476817358884) (lf 3416479) (lf 3416479))) (node (node (lf 12550791341) (lf 6862891440528599253016) (lf 12550791341) (lf 12550791341)) (node (lf 114912455614661) (lf 9371900864724097204300) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 1071931485487054856) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 8707755023276515573828) (lf 3359031) (lf 3359031))) (node (node (lf 1482805) (lf 8855419025868775440412) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 1157554855733985288) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768820) (lf 7231925400095752077334) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3342691)))) (node (node (node (node (lf 40134925950981) (lf 3457393) (lf 40134925950981) (lf 40134925950981)) (node (lf 12685058213) (lf 8043600158137004769310) (lf 12685058213) (lf 12685058213)) (node (lf 14631485651) (lf 1062938032812687382) (lf 14631485651) (lf 14631485651)) (node (lf 69827109511223) (lf 9224480004834669281302) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100615985504407) (lf 981871586225446942) (lf 100615985504407) (lf 100615985504407)) (node (lf 16845873339) (lf 8043618180232095678508) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 1157562554194542628) (lf 14564270233) (lf 14564270233)) (node (lf 139105067049149) (lf 1108019656671526938) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10773132748219717271556) (lf 6862873421732043227152) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1548449) (lf 8043699252721969889338) (lf 1548449) (lf 1548449)) (node (lf 1056857) (lf 141301337882706) (lf 1056857) (lf 1056857)) (node (lf 3408153) (lf 9224254833649393369126) (lf 3408153) (lf 3408153))) (node (node (lf 1062952877965025444) (lf 6715326497336932417564) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 663629) (lf 9371927887421373104206) (lf 663629) (lf 663629)) (node (lf 9298240007368016167084) (lf 7305712368694143107080) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3227973) (lf 9224317901636362715206) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1946296325) (lf 3473785) (lf 1946296325) (lf 1946296325)) (node (lf 101717107859607) (lf 8855355976573503766558) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443416773) (lf 91268122460186) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 91266444738586) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 927837185984806947) (lf 12416393353) (lf 12416393353)) (node (lf 8389107741) (lf 8855274920576303972398) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051474) (lf 1098969579348983846) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578824383) (lf 801730900605157412) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 100067236446375) (lf 8855148803294062952464) (lf 100067236446375) (lf 100067236446375)) (node (lf 1459212463857246212) (lf 9150666026733141884986) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2105553) (lf 141304022384744) (lf 2105553) (lf 2105553)) (node (lf 3195173) (lf 882803390479368242) (lf 3195173) (lf 3195173))) (node (node (lf 3288703017) (lf 8043555121041219354652) (lf 3288703017) (lf 3288703017)) (node (lf 663631) (lf 9298239996915272777818) (lf 663631) (lf 663631)) (node (lf 132507191861423) (lf 8781596009781667708936) (lf 132507191861423) (lf 132507191861423)) (node (lf 3260747) (lf 9076897078030818508882) (lf 3260747) (lf 3260747)))) (node (node (node (lf 148439304486928) (lf 3408255) (lf 148439304486928) (lf 148439304486928)) (node (lf 9076653868811560468630) (lf 9150404808059149271080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068499) (lf 141303082745882) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727731871803) (lf 945863679390810138) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1302559) (lf 981894675969933347) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 9372062977818008420398) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 1157555958064201778) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 8781541981979301953572) (lf 3162371) (lf 3162371))) (node (node (lf 101716168335525) (lf 7600977371862391160848) (lf 101716168335525) (lf 101716168335525)) (node (lf 117661570236615) (lf 9150566955237920948296) (lf 117661570236615) (lf 117661570236615)) (node (lf 66527500509225) (lf 6124994647185017716744) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391789) (lf 9002956961756329164850) (lf 3391789) (lf 3391789))) (node (node (lf 8855234388183685070992) (lf 8855274910680699322396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 130856783569094) (lf 747686057956655112) (lf 130856783569094) (lf 130856783569094)) (node (lf 132507191877809) (lf 6125057705276382412822) (lf 132507191877809) (lf 132507191877809)) (lf 3375457))) (node (node (node (lf 14295670937) (lf 1116971880478433296) (lf 14295670937) (lf 14295670937)) (node (lf 12416622745) (lf 8855364989270316662824) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 1157522971775352868) (lf 8120901719) (lf 8120901719)) (node (lf 1135045110511911098) (lf 1071972167417741338) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1318945) (lf 1144027563506122787) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 9297996782744185028662) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 1157560357318737988) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 9224443983734231646244) (lf 3547567) (lf 3547567))) (node (node (lf 1925293) (lf 6862900447727854010392) (lf 1925293) (lf 1925293)) (node (lf 114912455598217) (lf 9298140910026889052236) (lf 114912455598217) (lf 114912455598217)) (node (lf 1639378441600868396) (lf 6125057697579801018376) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3522871) (lf 9224263857341322543172) (lf 3522871) (lf 3522871))) (node (node (lf 64324987412517) (lf 9372026939125384740892) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 1125988426656464904) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 882787997316579350) (lf 139104933028021) (lf 139104933028021)) (lf 3309929))))) (node (node (node (node (node (lf 73733) (lf 3342701) (lf 73733) (lf 73733)) (node (lf 11363716799950966136868) (lf 7527046288075924013086) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 747686058896179222) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461493) (lf 9224254824853300346902) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14228553884) (lf 774704900767768604) (lf 14228553884) (lf 14228553884)) (node (lf 1531963) (lf 8855419032465845207080) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 891802894830452772) (lf 8120901705) (lf 8120901705)) (node (lf 68727732019261) (lf 130849266532378) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319071) (lf 1117012562409111587) (lf 1319071) (lf 1319071)) (node (lf 499769) (lf 9371864823832450269238) (lf 499769) (lf 499769)) (node (lf 14967070879) (lf 108862456528966) (lf 14967070879) (lf 14967070879)) (node (lf 3178765) (lf 7748434242956652068902) (lf 3178765) (lf 3178765))) (node (node (lf 128655344124076) (lf 7527109335172172431384) (lf 128655344124076) (lf 128655344124076)) (node (lf 972888033719779464) (lf 9298276018015710412876) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104127639757) (lf 738665112659066888) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522875) (lf 9076743947946906239044) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061028098951421956) (lf 3277173) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 31339772796967) (lf 7822257243650597011486) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262711230546) (lf 1157559254720086038) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684412239320891446) (lf 945846087204503578) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 117658348617879) (lf 918826688060915747) (lf 117658348617879) (lf 117658348617879)) (node (lf 1126004373065261234) (lf 9298077842039919706156) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8255152219) (lf 882796797234806822) (lf 8255152219) (lf 8255152219)) (node (lf 2089087) (lf 7305658340891777351716) (lf 2089087) (lf 2089087))) (node (node (lf 125906229502117) (lf 7526974222785304559632) (lf 125906229502117) (lf 125906229502117)) (node (lf 1450145) (lf 8855364999165921312826) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 1098993768604794962) (lf 1827033) (lf 1827033)) (node (lf 3195163) (lf 945847188192903206) (lf 3195163) (lf 3195163))) (node (node (lf 16040468655) (lf 7822131141761518780444) (lf 16040468655) (lf 16040468655)) (node (lf 7315497029) (lf 9372081009808703979598) (lf 7315497029) (lf 7315497029)) (node (lf 1957999) (lf 9224173752363426136072) (lf 1957999) (lf 1957999)) (node (lf 3227975) (lf 9224444002425929318470) (lf 3227975) (lf 3227975)))) (node (node (node (lf 5167751185) (lf 3244411) (lf 5167751185) (lf 5167751185)) (node (lf 100617327796375) (lf 8043735266125826129950) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003847) (lf 141299189956634) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 1125991174495322138) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738740763) (lf 1144009971319816227) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 7896134300734210031662) (lf 12685058221) (lf 12685058221)) (node (lf 137453853434066) (lf 1157562554328760358) (lf 137453853434066) (lf 137453853434066)) (node (lf 9445881521099197104318) (lf 9224173767756588924964) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1384489) (lf 7600842263873569800208) (lf 1384489) (lf 1384489)) (node (lf 116561924391109) (lf 8855355999663247949896) (lf 116561924391109) (lf 116561924391109)) (node (lf 1917156) (lf 1126029660020228204) (lf 1917156) (lf 1917156)) (node (lf 3162407) (lf 9224254840246463135794) (lf 3162407) (lf 3162407))) (node (node (lf 7583703057) (lf 9371729701549977747484) (lf 7583703057) (lf 7583703057)) (node (lf 909391) (lf 9372063014101892137072) (lf 909391) (lf 909391)) (node (lf 1144046262788374702) (lf 747680004065935382) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3227987) (lf 1126035154961088616) (lf 3227987) (lf 3227987)))) (node (node (node (lf 401425) (lf 702640709056036880) (lf 401425) (lf 401425)) (node (lf 3825639465) (lf 8855274917277769089064) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068487) (lf 135250735710234) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702429936633724986) (lf 1107993268392067098) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 6375596059) (lf 954875276826345507) (lf 6375596059) (lf 6375596059)) (node (lf 8523341871) (lf 8855355988668131672116) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 891820489163980868) (lf 16980353237) (lf 16980353237)) (node (lf 3252619) (lf 8707809048879858073636) (lf 3252619) (lf 3252619))) (node (node (lf 101716168319113) (lf 8043708236831480463376) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 9372062992111659581512) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 747672307484540936) (lf 16846266603) (lf 16846266603)) (node (lf 3195187) (lf 1125997771565629490) (lf 3195187) (lf 3195187))) (node (node (lf 1378133375436873762) (lf 8043699236229295472668) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436465169) (lf 891801246032773128) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011597390000) (lf 738672809240461334) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3514795)))) (node (node (node (node (lf 565253) (lf 3260783) (lf 565253) (lf 565253)) (node (lf 103915996995749) (lf 7527055295275178770462) (lf 103915996995749) (lf 103915996995749)) (node (lf 185823237144659) (lf 882794047717539862) (lf 185823237144659) (lf 185823237144659)) (node (lf 1135043461982748852) (lf 9224317875248083648534) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 47830836387863) (lf 774706000279396382) (lf 47830836387863) (lf 47830836387863)) (node (lf 67624193450011) (lf 9298239969427482083368) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384969) (lf 141298250874916) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 1071986461069115418) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 303139) (lf 1144046255204073507) (lf 303139) (lf 303139)) (node (lf 1564861) (lf 9371900852629469298742) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 1071965573770756166) (lf 17114587343) (lf 17114587343)) (node (lf 3293455) (lf 9002812839971183280166) (lf 3293455) (lf 3293455))) (node (node (lf 11879686309) (lf 9371864807339775852568) (lf 11879686309) (lf 11879686309)) (node (lf 181425459019852) (lf 8855401038958056620110) (lf 181425459019852) (lf 181425459019852)) (node (lf 139104396091597) (lf 9224110701968642834440) (lf 139104396091597) (lf 139104396091597)) (node (lf 3440961) (lf 1107993268392362052) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633159703) (lf 9150422816960100646942) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330785989) (lf 1157562553255018518) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775308983) (lf 1098968476816801818) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1253401) (lf 1134999473395925027) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 9372026947921477763116) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195803) (lf 945847192018108454) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243663455) (lf 8781397866791225835556) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 125356406538405) (lf 6346391609265000529936) (lf 125356406538405) (lf 125356406538405)) (node (lf 1613893) (lf 8043744288718243676218) (lf 1613893) (lf 1613893)) (node (lf 1810649) (lf 1126015366369067090) (lf 1810649) (lf 1810649)) (node (lf 3326235) (lf 9224317884044176670758) (lf 3326235) (lf 3326235))) (node (node (lf 16040583343) (lf 9150296715071022415900) (lf 16040583343) (lf 16040583343)) (node (lf 120960239378628) (lf 9298140915524447191126) (lf 120960239378628) (lf 120960239378628)) (node (lf 69826438094895) (lf 9076680864566774104072) (lf 69826438094895) (lf 69826438094895)) (node (lf 3424585) (lf 1108000964973756498) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1207006484530069508) (lf 3391869) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 135802505322663) (lf 9298140884738121613342) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 141300532297754) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315284664) (lf 97863514603546) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1270064576834289691) (lf 927841584031383587) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091053) (lf 9298086850338686091310) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 945853789087875122) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 8781532974780047196196) (lf 1056893) (lf 1056893))) (node (node (lf 57727112241161) (lf 9371765723749927010320) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 8855365006862502707272) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1126030759531855982) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 8781541989675883348018) (lf 3309863) (lf 3309863))) (node (node (lf 16174686383) (lf 8043600157037493141532) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967751) (lf 141303082745889) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 945838390623027222) (lf 1974385) (lf 1974385)) (lf 3391829))) (node (node (node (lf 114910844559497) (lf 783705503086960656) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639529) (lf 7600959370658021179432) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 747687700647411745) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578791643) (lf 1062958370958917658) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 52231030431767) (lf 1135019264605519907) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325087) (lf 9150512901047276126260) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 107760797417540) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 9224317882944665042980) (lf 3318163) (lf 3318163))) (node (node (lf 828755251310133384) (lf 9372080975723843518480) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135754527527676485877828) (lf 9298086866831360507980) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2056427) (lf 945830694041632776) (lf 2056427) (lf 2056427)) (node (lf 3326259) (lf 9224443991430813040690) (lf 3326259) (lf 3326259))) (node (node (lf 12215287987) (lf 9371873816738053865500) (lf 12215287987) (lf 12215287987)) (node (lf 7583965257) (lf 88519813693448) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 9224110709665224228886) (lf 66528305913909) (lf 66528305913909)) (lf 3228003)))) (node (node (node (node (lf 22541129293829) (lf 3375473) (lf 22541129293829) (lf 22541129293829)) (node (lf 134702322573477) (lf 6862999530218191224862) (lf 134702322573477) (lf 134702322573477)) (node (lf 119861130461395) (lf 1157540563022135318) (lf 119861130461395) (lf 119861130461395)) (node (lf 9298276040562678857908) (lf 9076861016248450646038) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1252047977422454807) (lf 918821190502735902) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 11585104751533025091610) (lf 9372080988917983051816) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885013) (lf 1157560355171254308) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245757) (lf 1099009158747635738) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 29139809902597) (lf 5756068777307456864272) (lf 29139809902597) (lf 29139809902597)) (node (lf 2105535) (lf 9372062982216054931510) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 1157560357452955718) (lf 778329) (lf 778329)) (node (lf 3293463) (lf 7748515307749944885286) (lf 3293463) (lf 3293463))) (node (node (lf 15906349229) (lf 6346391615862070296604) (lf 15906349229) (lf 15906349229)) (node (lf 22146662478) (lf 8855419053356566134862) (lf 22146662478) (lf 22146662478)) (node (lf 139104127590573) (lf 9076545756577952743432) (lf 139104127590573) (lf 139104127590573)) (node (lf 3547567) (lf 8781596043866528170054) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109962438246537) (lf 3408249) (lf 109962438246537) (lf 109962438246537)) (node (lf 101717107957927) (lf 7896107270340352737310) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416787) (lf 141298250317850) (lf 16443416787) (lf 16443416787)) (node (lf 1144050661371592886) (lf 882796790993436698) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10268893321) (lf 1080958476085461027) (lf 10268893321) (lf 10268893321)) (node (lf 8389107765) (lf 9150404811357684154414) (lf 8389107765) (lf 8389107765)) (node (lf 8255135771) (lf 1157554857747251238) (lf 8255135771) (lf 8255135771)) (node (lf 115457138711704186097745982) (lf 7231925407792333471780) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1324087979945549858) (lf 7600770206279531741200) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1459212463857270853) (lf 9150566947541339553850) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777873) (lf 141303619682408) (lf 1777873) (lf 1777873)) (node (lf 3490077) (lf 9224471006431507546150) (lf 3490077) (lf 3490077))) (node (node (lf 3288719405) (lf 8043537106642709839900) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472298815684) (lf 9372062999808240975958) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1648386740299874350) (lf 8707754990291166740488) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3162443) (lf 9003083080138081812562) (lf 3162443) (lf 3162443)))) (node (node (node (lf 5301985297) (lf 3539325) (lf 5301985297) (lf 5301985297)) (node (lf 9076653869361651925142) (lf 9372080983420424912926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 10805379098) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 1107983372787269658) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020239958042) (lf 927843783054671907) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228341815) (lf 8855419035764380090414) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 1062947379399721010) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 7748524313849688014884) (lf 2105597) (lf 2105597))) (node (node (lf 89464347826477860678582280) (lf 9371783738148436525072) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 179226167279687) (lf 9371900862525073948744) (lf 179226167279687) (lf 179226167279687)) (node (lf 66528037642313) (lf 1157562559697469558) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457321) (lf 945853785262669874) (lf 3457321) (lf 3457321))) (node (node (lf 11879653521) (lf 7822257242551085383708) (lf 11879653521) (lf 11879653521)) (node (lf 130855844044998) (lf 88519813054472) (lf 130855844044998) (lf 130855844044998)) (node (lf 111225898279995991998988336) (lf 1098960780235325462) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3424599))) (node (node (node (lf 936845490254913672) (lf 927820693310300176) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12416639129) (lf 9298077839840896450600) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 801730896981164065) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144052860663447738) (lf 1126008766681628698) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 999903581619609750) (lf 1080977167783411747) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325175) (lf 9372062981116543303732) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 1071964474259128388) (lf 6376087583) (lf 6376087583)) (node (lf 3449251) (lf 1125990074984235044) (lf 3449251) (lf 3449251))) (node (node (lf 1433773) (lf 7526974227183351070744) (lf 1433773) (lf 1433773)) (node (lf 119310502125765) (lf 8855401037858544992332) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722466349) (lf 1098953083653931016) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408183) (lf 8781541999571487998020) (lf 3408183) (lf 3408183))) (node (node (lf 64325255864371) (lf 9150566931048665137180) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448521) (lf 1071945231127920648) (lf 14027448521) (lf 14027448521)) (node (lf 1675405039931916340) (lf 7305712376390724501526) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3178857)))) (node (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (node (lf 16443220149) (lf 9371765731446508404766) (lf 16443220149) (lf 16443220149)) (node (lf 1744981) (lf 1157554856673509398) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 747687700647411738) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118208171548823) (lf 1080950779503992862) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325107) (lf 9371846803936382615596) (lf 12819325107) (lf 12819325107)) (node (lf 16711884953) (lf 801731996492808225) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131196) (lf 1126034055449444378) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10773132750418740527108) (lf 8043465042451602014224) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 2105533) (lf 9298077849736501100602) (lf 2105533) (lf 2105533)) (node (lf 729121) (lf 1062964971585765458) (lf 729121) (lf 729121)) (node (lf 3424537) (lf 7748524314949199642662) (lf 3424537) (lf 3424537))) (node (node (lf 1433647) (lf 6862900449926877265948) (lf 1433647) (lf 1433647)) (node (lf 7315497029) (lf 9150666037728258162766) (lf 7315497029) (lf 7315497029)) (node (lf 8855504637150434525356) (lf 7748434226463977652232) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3293509) (lf 1062958370959196230) (lf 3293509) (lf 3293509)))) (node (node (node (lf 3020038149) (lf 3506553) (lf 3020038149) (lf 3020038149)) (node (lf 135802102669479) (lf 9298077834343338311710) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 141298384551962) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440393833) (lf 1062940778772611098) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7969822190145161576584) (lf 963865983540641827) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107381) (lf 9297996778346138517550) (lf 12685107381) (lf 12685107381)) (node (lf 122060556427474) (lf 1157559255793827878) (lf 122060556427474) (lf 122060556427474)) (node (lf 140204310388959) (lf 8707664933691781955620) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 100067236446375) (lf 9297870661063897497616) (lf 100067236446375) (lf 100067236446375)) (node (lf 117111747322053) (lf 9298239979323086733370) (lf 117111747322053) (lf 117111747322053)) (node (lf 1712289) (lf 1071986464491683948) (lf 1712289) (lf 1712289)) (node (lf 3227941) (lf 8707746006181656166450) (lf 3227941) (lf 3227941))) (node (node (lf 3288702993) (lf 9297933718055750565916) (lf 3288702993) (lf 3288702993)) (node (lf 6375989319) (lf 9372026973210245202010) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485263) (lf 9224434961141814099976) (lf 140203773485263) (lf 140203773485263)) (node (lf 3293515) (lf 9224471030620763357266) (lf 3293515) (lf 3293515)))) (node (node (node (lf 148439304618000) (lf 3441023) (lf 148439304618000) (lf 148439304618000)) (node (lf 1515577) (lf 9371765736944066543656) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 130852689133594) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243499579) (lf 107759119400986) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 2080595991) (lf 1080973869248479267) (lf 2080595991) (lf 2080595991)) (node (lf 4228309039) (lf 9372080992216517935150) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 1157559256599134258) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 9002902910864219226148) (lf 3187075) (lf 3187075))) (node (node (lf 92919941079177) (lf 7896125277042280857616) (lf 92919941079177) (lf 92919941079177)) (node (lf 13826064583) (lf 9371927884122838220872) (lf 13826064583) (lf 13826064583)) (node (lf 1621361844068098088) (lf 6567716504954852261896) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457325) (lf 9076743938051301589042) (lf 3457325) (lf 3457325))) (node (node (lf 1466419) (lf 9150422815860589019164) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1157516372826439688) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837136) (lf 6567779563046216957974) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3408225))) (node (node (node (lf 14295670941) (lf 1134986279256350736) (lf 14295670941) (lf 14295670941)) (node (lf 16711622837) (lf 9150512894450206359592) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 882795697723179044) (lf 5973401625) (lf 5973401625)) (node (lf 1144052309766652090) (lf 1098993765584617498) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 270367) (lf 981902372551442467) (lf 270367) (lf 270367)) (node (lf 516157) (lf 9371783759039157452854) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 1126007669787672644) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 9224471005331995918372) (lf 3178761) (lf 3178761))) (node (node (lf 1532079) (lf 8043492068447412797464) (lf 1532079) (lf 1532079)) (node (lf 119310502109321) (lf 9371927886321861476428) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639371844329504812) (lf 6567779555349635563528) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3359035) (lf 945863680867319876) (lf 3359035) (lf 3359035))) (node (node (lf 64325524299813) (lf 9372080982320913285148) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948557) (lf 1157562552315494408) (lf 16174948557) (lf 16174948557)) (node (lf 136905641205973) (lf 8707745990788493377558) (lf 136905641205973) (lf 136905641205973)) (lf 3342697))))) (node (node (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 101716973740197) (lf 8043555122140730982430) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855378520966094717072) (lf 1157516373765963798) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664330421) (lf 8707809041183276679190) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 116560313417880) (lf 918820090991108124) (lf 116560313417880) (lf 116560313417880)) (node (lf 33539064487963) (lf 9150566937645734903848) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973286937) (lf 945846087204503585) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366109) (lf 134148204068890) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319069) (lf 1135026961187029027) (lf 1319069) (lf 1319069)) (node (lf 499761) (lf 7896134305132256542774) (lf 499761) (lf 499761)) (node (lf 14967038159) (lf 141300532576326) (lf 14967038159) (lf 14967038159)) (node (lf 3293453) (lf 801732000116785190) (lf 3293453) (lf 3293453))) (node (node (lf 1417261) (lf 8043618169236979400728) (lf 1417261) (lf 1417261)) (node (lf 972891882211819656) (lf 9372062994310682837068) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104127639725) (lf 8707601867903835865096) (lf 139104127639725) (lf 139104127639725)) (node (lf 3350935) (lf 9224317900536851087428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152083120300036) (lf 3309941) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 30239992635415) (lf 7896044219945569435678) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262711230532) (lf 1107974029086474262) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1684415537855774774) (lf 90166933094426) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 963870386419859607) (lf 927833887449874467) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1548349) (lf 9371864818334892130348) (lf 1548349) (lf 1548349)) (node (lf 6241869851) (lf 1157532867514368038) (lf 6241869851) (lf 6241869851)) (node (lf 69827243729007) (lf 7748380198661611896868) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 98967590600869) (lf 7600761199080276983824) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105521) (lf 9298086856935755857978) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 1157559258746617938) (lf 1827025) (lf 1827025)) (node (lf 3244315) (lf 8707809049979369701414) (lf 3244315) (lf 3244315))) (node (node (lf 131403519221927) (lf 7895918118056491204636) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323589) (lf 9372026969911710318676) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574799) (lf 7305793433487435923464) (lf 69826572574799) (lf 69826572574799)) (node (lf 3260743) (lf 1062964968028962898) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5167620101) (lf 3277179) (lf 5167620101) (lf 5167620101)) (node (lf 135801968418983) (lf 8043744273325080887326) (lf 135801968418983) (lf 135801968418983)) (node (lf 47834326425623) (lf 107756703195162) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445145505848) (lf 882803388063301658) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1270046982769180699) (lf 918833285130780707) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685058205) (lf 8043708253324154880046) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 882803394304573490) (lf 6241869909) (lf 6241869909)) (node (lf 9445881518900173848766) (lf 7305793448880598712356) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 22542605918217) (lf 8043564121643404345360) (lf 22542605918217) (lf 22542605918217)) (node (lf 125358017413317) (lf 9150503904843137646664) (lf 125358017413317) (lf 125358017413317)) (node (lf 16443613413) (lf 1157562559026380908) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 7748524321546269409330) (lf 3211559) (lf 3211559))) (node (node (lf 11879702701) (lf 6862999529118679597084) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330887) (lf 9372081028500401651824) (lf 61029271330887) (lf 61029271330887)) (node (lf 1080995317913600174) (lf 801723200399687702) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3277139) (lf 9224444023316650246252) (lf 3277139) (lf 3277139)))) (node (node (node (lf 663569) (lf 711647908310794256) (lf 663569) (lf 663569)) (node (lf 3825639449) (lf 9150422822457658785832) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 141303753916442) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204713140459) (lf 1126007667169984538) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 52231030431771) (lf 981896874993221667) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 9150503893848021368884) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 1157533969039278148) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 8781596025174830497828) (lf 3260675) (lf 3260675))) (node (node (lf 6789194545579406164104) (lf 9371873810140984098832) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 9372081006510169096264) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 801715503818293256) (lf 1941739) (lf 1941739)) (node (lf 3227955) (lf 8781713126461723738162) (lf 3227955) (lf 3227955))) (node (node (lf 102816619602099) (lf 9298077833243826683932) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448841) (lf 1157533965012746248) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 8781388851895389683734) (lf 2007157) (lf 2007157)) (lf 3539297)))) (node (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 12685058227) (lf 7600842271570151194654) (lf 12685058227) (lf 12685058227)) (node (lf 185823505580115) (lf 891801246972297238) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135043461982617780) (lf 1062931982680129558) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 47832447000599) (lf 783713199668355102) (lf 47832447000599) (lf 47832447000599)) (node (lf 67623924949019) (lf 9372026945722454507560) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885015) (lf 1157554857613033508) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 1099008059235991578) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 319523) (lf 1135043453861691427) (lf 319523) (lf 319523)) (node (lf 1564857) (lf 9298122883533751631926) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 1157555959406379078) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 9076599816266155704358) (lf 3211543) (lf 3211543))) (node (node (lf 15906250925) (lf 9372026936926361485336) (lf 15906250925) (lf 15906250925)) (node (lf 181425459019852) (lf 9150548944137946316878) (lf 181425459019852) (lf 181425459019852)) (node (lf 139104396091565) (lf 6567788562548890320904) (lf 139104396091565) (lf 139104396091565)) (node (lf 3473729) (lf 9003074065242245660740) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110512261243017) (lf 3277175) (lf 110512261243017) (lf 110512261243017)) (node (lf 93694038668630720082395158) (lf 9297996769550045495326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832804051) (lf 90162369667098) (lf 14832804051) (lf 14832804051)) (node (lf 140204310192311) (lf 1107975676205760538) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10330573028833030774806) (lf 918828887084204067) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107771) (lf 9372080991117006307372) (lf 8389107771) (lf 8389107771)) (node (lf 8255135827) (lf 1157540564095877158) (lf 8255135827) (lf 8255135827)) (node (lf 69826975227967) (lf 9002758795676143108132) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 125356406571173) (lf 6862900443329807499280) (lf 125356406571173) (lf 125356406571173)) (node (lf 46734412161093) (lf 9298122885732774887482) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810641) (lf 1157562557281550418) (lf 1810641) (lf 1810641)) (node (lf 3375389) (lf 8781713119864653971494) (lf 3375389) (lf 3375389))) (node (node (lf 131404458746023) (lf 9297870667660967264284) (lf 131404458746023) (lf 131404458746023)) (node (lf 129756332400836) (lf 9371927891819419615318) (lf 129756332400836) (lf 129756332400836)) (node (lf 1648386740367253582) (lf 9224254817156718952456) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3457353) (lf 8781713144053909782610) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1207006484530167812) (lf 3416479) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 135801968320663) (lf 9371927861033094037534) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 115454224113690) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 1062947375842476058) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1286173) (lf 981884780365135907) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 8043744282121173909550) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 1157540564901183538) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 9002893903664964468772) (lf 1056889) (lf 1056889))) (node (node (lf 57727112224777) (lf 7527109330774125920272) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834058006599) (lf 9150512912042392404040) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 1157562559160598638) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 9002902918560800620594) (lf 3326247) (lf 3326247))) (node (node (lf 11879686313) (lf 9371765730346996776988) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491847) (lf 141303619682337) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129856946281) (lf 82470351618070) (lf 62129856946281) (lf 62129856946281)) (lf 3424597))) (node (node (node (lf 96767761850504) (lf 819734300642795536) (lf 96767761850504) (lf 96767761850504)) (node (lf 8120639513) (lf 9371846801737359360040) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 747687708901818404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578660539) (lf 1071965570347876378) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86441664369572614550798358) (lf 1144026463994478627) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 9371873829932193398836) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 141300398358596) (lf 6376087639) (lf 6376087639)) (node (lf 3326211) (lf 1062939679261524004) (lf 3326211) (lf 3326211))) (node (node (lf 828759099802173576) (lf 5829873772398985314328) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 99135754527527676485877768) (lf 8855392030659290234956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 74773770223624) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 7748524331441874059332) (lf 3391797) (lf 3391797))) (node (node (lf 12483723443) (lf 8043735265026314502172) (lf 12483723443) (lf 12483723443)) (node (lf 5436416017) (lf 141296371826696) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 6567788570245471715350) (lf 68727329169461) (lf 68727329169461)) (lf 3260771)))) (node (node (node (node (lf 40133315338245) (lf 3408241) (lf 40133315338245) (lf 40133315338245)) (node (lf 16443154611) (lf 8043591150937750011934) (lf 16443154611) (lf 16443154611)) (node (lf 14363033811) (lf 88520753217558) (lf 14363033811) (lf 14363033811)) (node (lf 2023543) (lf 9003083047152732979222) (lf 2023543) (lf 2023543))) (node (node (lf 1252047979033067543) (lf 927828389891694622) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107379) (lf 9371765739143089799212) (lf 12685107379) (lf 12685107379)) (node (lf 14564368537) (lf 1125990074983677985) (lf 14564368537) (lf 14564368537)) (node (lf 139105067180253) (lf 1108016358136594458) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10773132750418941878306) (lf 5829855753602429288464) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1548473) (lf 9372080996614564446262) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 1157562556476244038) (lf 761945) (lf 761945)) (node (lf 3326231) (lf 8781532975879558823974) (lf 3326231) (lf 3326231))) (node (node (lf 130304007577765) (lf 6420178592157042720796) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 9150566958536455831630) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 9224119709167897591816) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178821) (lf 9002956972751445442630) (lf 3178821) (lf 3178821)))) (node (node (node (lf 109962438312073) (lf 3424633) (lf 109962438312073) (lf 109962438312073)) (node (lf 101717107957911) (lf 8043681222930297585694) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368581) (lf 91262015512602) (lf 14564368581) (lf 14564368581)) (node (lf 136356019486902) (lf 891803990382395418) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 12416393367) (lf 1135001672419213347) (lf 12416393367) (lf 12416393367)) (node (lf 4094009373) (lf 9371765740242601426990) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 1071947978161569825) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711701987074490430) (lf 7305712384087305895972) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1324087980348203042) (lf 7895918111459421437968) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1459208065542299652) (lf 9298140900131284402234) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2105561) (lf 141303753916520) (lf 2105561) (lf 2105561)) (node (lf 3359007) (lf 7305793456577180106802) (lf 3359007) (lf 3359007))) (node (node (lf 3288719377) (lf 6862963500321660567580) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 9372081014206750490710) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 8781541966586139164680) (lf 140203907735759) (lf 140203907735759)) (node (lf 3195211) (lf 9076870056433054236754) (lf 3195211) (lf 3195211)))) (node (node (node (lf 5301985311) (lf 3359103) (lf 5301985311) (lf 5301985311)) (node (lf 9076626847213796245654) (lf 9371720700947792756776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 17247830042) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827377979483) (lf 1125997771565187098) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14832607389) (lf 981886979388424227) (lf 14832607389) (lf 14832607389)) (node (lf 4228341807) (lf 9371927869829187059758) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 1157554858552557618) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 891802893152731172) (lf 2105593) (lf 2105593))) (node (node (lf 89464347826477860678565896) (lf 7600959357463881646096) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 179226167328839) (lf 9371909869724328706120) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528037642281) (lf 675614712641273864) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506473) (lf 8707809056576439468082) (lf 3506473) (lf 3506473))) (node (node (lf 16174686377) (lf 7896044218846057807900) (lf 16174686377) (lf 16174686377)) (node (lf 130856783577295) (lf 74775447945224) (lf 130856783577295) (lf 130856783577295)) (node (lf 111225898279995991730552880) (lf 1107967979624284182) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3539287))) (node (node (node (lf 936845490254913672) (lf 981863889644052496) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 16711622839) (lf 9371864816135868874792) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 801730904430362660) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663316666) (lf 115455700910106) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 122058542678175) (lf 1117005965339246627) (lf 122058542678175) (lf 122058542678175)) (node (lf 12819226783) (lf 9372080995515052818484) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 1157555959272161348) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 9224434976534976888868) (lf 3482023) (lf 3482023))) (node (node (lf 1532077) (lf 8043483061248158040088) (lf 1532077) (lf 1532077)) (node (lf 110514274869385) (lf 9298122895628379537484) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 1107960283042889736) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424567) (lf 9002902928456405270596) (lf 3424567) (lf 3424567))) (node (node (lf 33538661834789) (lf 9298140883638609985564) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948559) (lf 1157559253780561928) (lf 16174948559) (lf 16174948559)) (node (lf 1675407238955171892) (lf 7305793441184017317910) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3211625)))) (node (node (node (node (lf 40133852274697) (lf 3506545) (lf 40133852274697) (lf 40133852274697)) (node (lf 16443154597) (lf 7379535385880762466334) (lf 16443154597) (lf 16443154597)) (node (lf 64327403610195) (lf 1071945232067444758) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826975031351) (lf 801730896981164058) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782161559) (lf 1116979577059827742) (lf 118209782161559) (lf 118209782161559)) (node (lf 138001528610995) (lf 7600977387255553949740) (lf 138001528610995) (lf 138001528610995)) (node (lf 1794139) (lf 801732003941990438) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 1126035154961088538) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517413531813) (lf 5829873768000938803216) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515697) (lf 9371864826031473524794) (lf 1515697) (lf 1515697)) (node (lf 1056849) (lf 1157554860700041298) (lf 1056849) (lf 1056849)) (node (lf 3473689) (lf 8707755006783841157158) (lf 3473689) (lf 3473689))) (node (node (lf 7449468967) (lf 7379409283991684235292) (lf 7449468967) (lf 7449468967)) (node (lf 630853) (lf 9298239990318203011150) (lf 630853) (lf 630853)) (node (lf 9298240007368015970476) (lf 801715507442368520) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3342661) (lf 1098987168515031110) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5167521797) (lf 3539321) (lf 5167521797) (lf 5167521797)) (node (lf 135802102669463) (lf 8043708244528061857822) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 97859890585626) (lf 1761367) (lf 1761367)) (node (lf 66528440393817) (lf 1071947978161569818) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 32437673631771) (lf 981880382318559267) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 9371783754641110941742) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967399051474) (lf 1107976778603741222) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204310388927) (lf 8781451909986754379812) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11678318759) (lf 6862945479326081286160) (lf 11678318759) (lf 11678318759)) (node (lf 125907840344261) (lf 9372026955618059157562) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445732885817342951584) (lf 1157555961956515948) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260709) (lf 8781532982476628590642) (lf 3260709) (lf 3260709))) (node (node (lf 7583703085) (lf 6862972507520915324956) (lf 7583703085) (lf 7583703085)) (node (lf 7449731143) (lf 9298276025712291807322) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 9224443968341068857352) (lf 140203773485231) (lf 140203773485231)) (node (lf 3342667) (lf 9224480037820018114642) (lf 3342667) (lf 3342667)))) (node (node (node (lf 148439304618014) (lf 3473791) (lf 148439304618014) (lf 148439304618014)) (node (lf 3825655861) (lf 7379535391378320605224) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 141303216979994) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702429936701104218) (lf 1062957271447273498) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 34636696870935) (lf 1117002666804314147) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 9371765743541136310324) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 1107983375673507890) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 9076689887159191650340) (lf 3195139) (lf 3195139))) (node (node (lf 97318121824393) (lf 8043699229632225706000) (lf 97318121824393) (lf 97318121824393)) (node (lf 14362935495) (lf 9298239987019668127816) (lf 14362935495) (lf 14362935495)) (node (lf 1621357445551554600) (lf 7231799291609604079624) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359023) (lf 9224317890641246437426) (lf 3359023) (lf 3359023))) (node (node (lf 32439284441139) (lf 9297996768450533867548) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 801729253485199368) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011731837104) (lf 7231862349700968775702) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3440993))) (node (node (node (lf 12080873624) (lf 1143993478645309456) (lf 12080873624) (lf 12080873624)) (node (lf 12416524441) (lf 8043735271623384268840) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 1157532867380150308) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 1108000964973576218) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 1135024762163740707) (lf 270365) (lf 270365)) (node (lf 516153) (lf 9371846809433940754486) (lf 516153) (lf 516153)) (node (lf 14967070935) (lf 1157562556342026308) (lf 14967070935) (lf 14967070935)) (node (lf 3211529) (lf 9224480012531250675748) (lf 3211529) (lf 3211529))) (node (node (lf 15772115119) (lf 6862945483724127797272) (lf 15772115119) (lf 15772115119)) (node (lf 972891882211819716) (lf 9150666036628746534988) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1639378441399271468) (lf 7231862342004387381256) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3391803) (lf 8707809066472044118084) (lf 3391803) (lf 3391803))) (node (node (lf 11363464596172608782372) (lf 6862945487022662680606) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027432081) (lf 88520752578582) (lf 14027432081) (lf 14027432081)) (node (lf 136905641205941) (lf 8781532967083465801750) (lf 136905641205941) (lf 136905641205941)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p33594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44de3ec879ca26b127c21f841a956f159c55b912f8a8e151255bd12f0da61b5c58a86d50db22c4c2ab8a5d0646159c89a859b219e1b4c36b8b150daa2c5c56f85eb156d44d689786d30db22c4c36b8b150aaa2bfc2ab8a5d0a7614dc298832906460c742a4854b07120884017913381b201fa897c6d30db22c4c36b8b150aae29742b38327064607c4897854b02d244c60be8142a25f1b6436a81770b3544b63b8883910a144ae0a1817d03e11c8e37d8722a253047c0b4482981b2273a3cbc797108220a2893cd3b095e346a892c21f0c19448e061865b18d5448619b8afd8a821e5c42087e8956f1b4c29d853106520c9c18e8c6301b2273c8868073143a253405f804100a22bf454b8173156d447e18e8315188a0a9288ecd17077e353a808c54f2021446e36c86d50ac6166288cc4110f8f000c3e3880f0dcd1d1601387450dfb210437e5039a0aa04da3a7c74f20720d5288bc46106c1445636c86d50ace1662889c4e101b1444617680f6937b444415782ab137944464db82b913bd443e41b878ca21b0c5429480f6a1e314848788426a217148485188570fb544263b78204a20f041c16082e90655441620b84bca207154409645e58db210042f251018a5214ac19550ff867a138c1d650fd8db2179287dc56b0b8943e63c5830a9467173c2d94a0b946601540298a0a946728cc0288ac0a1d743ac18550f7823e05c287ac6fb0fcd20de37a88368eb7213c3ad50e585aa4392335c66b098143ce08384eb01b143c63ee90ef909e1f323f1c6f90fc61482876c52507a543ae3c4885790b2215a874c7250e1f210c38750e789623bb2872c2a904be077c86fc30b21be07fa871c84f0edd438618590df8ede213c3c550dd85d20bac0a14727905a1c9a86dc43b0441436614f824103e1435e2a8812ea1ab326464d832aa1a7042485c8537065543462b68544a19f047c866c2c50441432e16281cf065543262a58551075503c608280f0a18f0cf41c450c589d21a8a35dc6bb0b89430e10c815b0259430610981eea17f125c85c50bd842601fa85dc109093602f285cc109017942de1e08f6ea16b041417680f08e131c2442187b6a1671ee43e250b18fb22122857c05f214e1e92856cfdb0f6d42ae2b58544a153017c3a490a7905a1c2a852c6b90c711df642c877c8d6f1b2c27d86b6a1471b2c35b50a18da2175c84fc30b103620743c7509d88661062374c0cd0e521ba43dd8394a13720b442250998a9e15123e9c8590fa51ffe42087fea12f087c0975095a0aa04ca370c6e121271fac2a04713901e1c4a802c6d90daa1b4c5d285a9173d299629d8329064e01ca52fc6d90dae299c52f855514c9311636a86d3200a15a48338c44a0f741ec1a950918fb21ea280dd01b07291b8e3718002a11f088c055508da05a1d12845c39f168d42261db900ea10f000c375c6ed0dd51bc6378874ea10b1d3c827c35720731bc43d54c45a00a15a409886d50da614c42948c450ce640fc25e4c45a00a15a409886d90daa1b4c298852906520c8c18a82530b8617143398675076e067424f828501ee413c81c8c45097a41fc605908381ba033402f87252103210c384504f862a04c4191825319c240142b486d50da619d414286d90b8a067481d904f0a520c5419480f7200a15a436a86d30ce61b642e18531097a41fe29d852907a61184055507d8782403a81dc10f207604da81cc10f045240e4818507b8f521f643a650798ad2151283bc5310a5212f283ac44520e70d5c838c41120df1e8c42187c28f7320b43dc50058daa1b4c2b690050ce541b619d87970dba1b6e36d8002a0d7003c08e5031821e40c2834c52907ad1d0e3788742a0cf0a8c33a50659ff21f0282bc6d90daa415a7f6c0031fda0472831c145025540162988529200a12f2830c5ad0b522c22822c10f2089417e3ec87c88fdf1fbc2a0505d8bde416e2a0840f0fdf1fbc82cc80f0f8d415e0c9859aa0ab15043a388430fd5414e20881e520a31f243ec876aa08b067c09b5005893e15b4098810f0daa1b4c33a8285054640fc82290051fea407c827c229206541360a48134a00b40141ca90492097352c1df8d14a093043c114901f8a82407c0f2504599b6043c8225047876e0d82822c49f2087400c820c3c5072940fe36b86d306460c54318863308c6094281ec5cf16d540ee3a386e10eca079281cc137206f3f6c3b2503583c21d943708747026940ce1138c28a06308a40f2502f8fde1502816c8410e7140ae814901f0a8140a60fd81e28e0b2104382502788660212812cfdd0f71408e36b86d5086a182a810c1e3203f1fbc3b4c80f0ed140761c9901b80061ee480cc82d0dc5405e219834a95b7187c56d50158c3e404e30e8ba2a0231b5c36a82150c19403e8018394a01b1f643de500b98fe05246775009873a0e4a803d0030725401608790038dca1ee2800c3951fff0d5c7fecfe70f6d3fee3da8ff990821e5a7fbc6d70da6117c3184ff58a7614a423083d706c13fce10b860c9fe3046c7f7c0031fdb1ce442086da9fd715041ab8fe98fd63f9e42187a28dcb1b947f2c7ed0a813f8e5cd85a917293f86318824908d93f7e230841a9fbb20b43f64fdb90861d1a7ecc6d90da606ac2e24fd7821e04da7eac11103c13f4e1f681c30ab2175a7e8c32706463f3e09c81689f9b14ec29b835906fd) (ReplayFast.packedGroup 6 0x2ba47ec857117922d9c4c88a950aaa2b7a7ecc53b0a6e0e2436b86d31a6233cc5f9836b17062d925f3c21f02e12e1e1ce8cfa9707155c5374b7d8daa1b4c36b8bc90db22f1c29d853707122d9c2aa801f17dd2dce236863096931b5c36a86d3179218745db4b1f8aea2aba589c6d50da614ec1948327063a01dc0cd896d008a2aba53bc6d90da629da582c3671a0d2ba636c86d70da62f144c78a8f16c2156c56fc02317dd2a9e6709033198129de2b8857715591f3621d87cc93d3093c31a494d86460c7486d48ef867644e408d476f8ede2534369853106520c9c18e819b154e2994477498d828e32ca4b1c01d17dd23be4b1804101b227a240ccfe90a811dbe08986d70da62e1c36c8b8311de15542ab8b4914ee2b7c4b1881902062c1408f812115d21b5c3698b8704d21b545c482b50db22e0c2ab8a770aaa2d244a682050ede1bcc38d8b13002200bc4c68b15891202ca589c53b0a6e0c9c191838902de0d2c21d8d410b9e3524586c56b1fb12c1640c86d30db22e0c4a686d517122a9c2b98d4115ff153c84b48198da61b5c5c386d9170623bc2aa8b490aae29dc56f89630daa2e242f585e915d22dcc08f8aa70082206256fc53b06520c9c0168076956f08a46228d54952f32d41298a5d845203b2477c94d0dae1b4c5c386d517121b645c18d310ae62a9c477854f024a34d42f58ae891df253436986d5171234c447786d7170e297469a85eb0d0234ec2b686d50da619d414282a30a8240846694a5d8daa1b5c8924a1d8fd215024e7c541204a0e424a6c94d1307151c88a494d930607cc36a86d90b3e061c36988ef0dae2e1c5c48b830a7614dc298894d0bd22dcc4e791150a9210f450e863d0aaa2d241bf8ff719f644f464a4a1d991a33bc005913a939f1b5436c81930b3d25364c186d50db2167c36988ef0dae2e1c5c1894d023e29dc2ab8d3493071b5436c859f0da623bc36b8b8717122e0c57488290bd6064c4a6c6d50db2167c0c38c93222a002c2a48d3519f215542ab833722720462414c6d70daa151c306481980fa27a2398c731109e1c6a37bc6f71035168e58f865b16f9167e2d185430b3d1ece29d8329064e185408f807300691856193831d03350dc65f38be306ca2fba197c81d0f5d03b636986d91626185457f83ed0dae2c542aa86d5162e0dc454b85730d9206fc2ec881b0dee1f843c788190dea1c744148ab71a8217ac56f8a1d130609bc080832f090a01f405780ed139d0dc636986d916261b5c58a861515fe155455b86d5162e452c4a686d30dae2c5436a8b17160a17ac56f8a1d130609bc36c8b130c2a2bfc2aa848507da2adc29d8531064e0c741da819b065a044c08f837114ba1ecc0e181570df61d62582c6d30dae2c5450e898304de20a436c8b130c2a2bfc2aa848507da2adc36a8b170d9214ec2988d410c9215c441d8b050dee1ebc4a6914d06e125363698a1d1306185457f8011003e45044a64a1d865e1b4c36c8b130dae2c5430a8aff0aaa121455b86d5162e1b24193831d161a287403d8adf056a09a4324883503361bcc0899108943b0cbc36986d7162a1b5450e8b16961b20a419786d30db22c4c36b8b15156e1b5458b8a970ae6350450ec5eb143920a636986d916261b5c58a861515fe155455b86d5162e14ec2988d310ae22c1441483b4943b01ec56f482988760cbe36986d916261b5c58a861515fe155436a8b17161a17a419783490a9a34d2197c6d50da62c5c58686d91626185457f8ab70a7614c48a88571065e33ca3e6c54d069518563698615160a2874008853b06520c9c03b88291299185655b853b0a62453c36986d916261b5c58a861514ba155c1368ab70daa2c5c364853b0a622c342f4848109a2192441a86f30f9a109c8a6c32d0755185650e8011156e1b5c36a853b0a6e0c9c191914d22aa35041c48171067a0cfc10f8614a2b71b5c36a860aa2b3002419b5155956e1b4c36b8b150daa2c5c29d85310bd22c348a7c33d0755453655b853b0a620eac36a86d3162e0cf458686d7162a17a419f86d9162628740088573152e0c9c191817102de047c0a186151a6a173c0d58d48943b2adc36986d7162a1b6458986d5162e14ec29b8327064645342ab8a5d143a2fcc1c481710ae615c42a88a97160a047c19e8adf0c2a17ac5fb4a1d8da61b6458986d7162a45342ab8a5d005a253450e8b0510531b4c2988329063a010c4144a1d956e14ec29883b081db022436a86d3162e1b242948329062a136415d8521061603b407a8a1ca29b2adc36986d916261b5458b853b0a6245542b88b0522b2453c8a683b4a2b31b4c36c8b130daa2c5c2b98a97156e1b5c58a8327063a09b41348a5d15be455e08f819aa29f2fbc36986d7162a2c3424086d5162e17a4364864910761bdc3aa86d9162645542b88b050ae62a5c55b853b0a620c9c18e914f076a066c19f81131a6a055c30a811f14b9455655b8d30a2a73fe43d05151876a2c128a7c1c3038a2974016894ca29b2adc36986d916261b5458b833d22972c142b88d30956f1b4c36b8b150daa2c5c36c853b0a620c8c18e8567156e44fc2a4854b0a8e34d42f58adf044207c40bb83ad0b3d45260e283f10bb1451e15a8690a28b20d48a1c84f1099450629d8329064e01da89fc5670a8944ee89d833aa27b0cd4007913b8f3e1d0c08e51398e82)) (q (ReplayFast.packedGroup 6 0x136434691450c89019636a86d30db22f1c15d84d90d920194379884d07de15bc347809d155a195436a86d30db22f1c298852902ee11ea04ec6d30db214ec1948327008202721f7c5310a760ec41f7447b967e13045c143ef8da61b643b7853b06520c9c021809c84c715441a44205876229dc3b7409d80e625a2033c5eb04d20812032c6d30db203fc36b8bc50e3601944c7848904de02ba032c6d30db2019457986d70daa019c3bd807b184a07844b1854d0c15019e36986d90a760ca4193806712d202d403b40678da61b5c36c8bc5013a2ec423d87dd0daa2f1c26c80ff0d920fbc13180ed0136294c27c80670a410fbe41a86d30db2019457986d7178a02745d8847b07de1e2c36a8bc7057603fc364830b0ef6191430e80ed0136294c17182d915b205f459f43ef8db21b4c0e081bd151e2ab405a8614813b1b4c36c806515e61e2c36a8bc7057603fc36b8bc50d9214ec1948327013a027c52980ed04c60b7c18580b500ee25a40e081bd151e185455640658f161c6c36a86d30db22f1c15d80ff0dae2f14364853b06520c9c2f582691fe6263c1f7847b09022ec45d38bcd013a027c52980ed05be0c2c039806512d12f365e68c2487df1b4c36b86d9178a09a436a8bc70bd61b2441a86490e363fcc4c787dd0daa1b4c36c8bc70dae2f142f581f307de30943078bcd83c210ec4b143ef8da61b5c36c8bc504d21b545e385eb03e60aec26c80ff019e1b2429d85310a520ca41938323016a01dc4b480430ede40845b086dd07de05c42908113010a08144b1877108661bd4399885101aa1a342568bcca04314ec29b8389067a02127f9c26901fe12240574ff18dae1b4c12386329fb31c7c3aac81d0ea9339e36b86d50862182a63dc30b01621e3438ec8390e392f8e3c6830a979b195425f8bbc9707196c5de4b5d8db21b4c87d4b57a21e0c2a5aac53b0a6207848118547153b15341d5477b8daa1b4c36c8bc70dae2f142f485eb174e01ec57946fb8df61dea3b9c8590ee5258e29d85310759205e3f287208f93341c1df8d328f2f17ac8a347378ace166a376c6f902021c8405946dd8db21b4c36e855520411b7636c86d317062d8230ac327064643da1f4c55712c50f1e29083718e3a20e43ef435190b21cda128c549069507863b786d90dae1b5436986c90a7614dc2f387cd04a2183c0f9821f042e29645ab854706e233cc5e68c8f1a62003c0f08d0b06fe0d945aa8b6516c22d9c267848107d2155c08d87390dba1e841a8861515390d460df82b90d22213442886f30dea1f7440b87cf0a42175421283c708860d420f0c37116ae151c12886d50dae183c10b81e1082e3fdc230859886e32d5c2a382510daa1b5c3cb41e196ae151c2a182510daa1b5c3078217043e29640f987cd06e21b4c68f8cd716ba18c4319843f044607843b586ed0f92104424f86731fe6351a5aeccd71a86166405a87b3087e2d7411181e10c4e1d94415c84310552d76194910d01452d5e128915a8f670ca488680a48f2f183c10f87b30edd09464c182510f9a0dc43b7879714ee2d5c30a4b1f851e407a52cc10d022231ea3cbc435083a33cc68f8cd702221e5c58f8599016a295c1b1800d14b12c7e08886d70daa1b4c31886330c1a10fc11181f3081a41440f04797886a10742a78c8f001e347c66b81110f2e02d452b836314b32bf419c4a578a760ca4193807300651e5e66b81110dae1b4c2cc8631087e1f1c20646e78dce000a2cccc1d19ae0c8c18a82551a8608ac07642518b32094421a841d0f9a1dbc29b85292022085c0f6824510521854111824708de29dc6a1835f19e6347c6478c1d06c6003c22486270f2e0ce2128c5e70ede1b5c36a86d30d920c9c191825103ba404410b88290c2a29dc0b48d31196a323c0a48a93152a296452b84d5056209a4348912d040109462cc825116ae2c7c36b86d30c652d5e36b86d519cd2c7e3b789830f662a5a128c6d70da60c8c18a825104a611a431845998f9a14ec29b837f0b312b7e087903494df02d405445998f9a0dc43b786d70daa260c2cc8b050ede1f344c184350db21b5c36985370a520c9c1918adf14ee33cc6858d3106ca2d845b28b570aae18c43198a6f08da093c0b44adf930618523d9c61514ed166610f807b006e05140f987b314ee33cc647810d001e3fc21b8c76f0db21b5c36a86d30a7614dc2988529064e0c8c56f838117c60dc45b08b65163e151c41485990aca087c0b8902314de12ec2ab912716b92c7e29b853b07022c7c36b86d5064e0c8c7ec817119cf087c582c54f0c190dc61b8836b16092d5e294853708d61b4c58f8b5717cf342c68f84451a852f8e56f85370a760e043b786d90dae1b4c193832317c6339c677836916c22d9458f855719e629bc5f38828963f1b6436a86d316ce15c45b04a778db21b543698a77163e2f1a7f9c4b318b52c4e36b86d51fe52ba60868ff0952f335c6a18323062a2a5a56fc76f0a7614dc1c4898315be2ba47ec9033043e40942b88b12a0671b543698fe9204a15c42ba8615155d409636c86d50da62f1c30a8a769fb314ec29b83890db21b5c3698fd91a622f145b090218ab62a3a7f4c54f02592ba61938315063a0c8c869817102de087c2a7812f06be027c0ba814295bf14c4194832706460c7456f8171043e44ca56fc53b0a6e0e2436b86d50da6) (ReplayFast.packedGroup 6 0x15543218bcb17de0fb42428835069a0dbc3d688390fbe1b241948529062a02d403d807901f230645d489fd14aa03ac269852081d3190c03286d50da61b5c5e48b670aaa2fbc0158bcb03c234d464683ed090a20d41a6836f0f5e207438f87b10fca1e4436483290a7614a4193831504d207f40598991016a03e460c8a5501d201cc18581c512d9190e36a86d316ce00ac194853b064e0c8c008807512da00840b88a9480571b5436986430a760c9c194802b00ea018c4b6477b81ee028a321c02b106a1b5436983290a6e0c8c3bd80bd0c86264240dd05502691fce3f985408ef707845fb86d50da61b5c5e48065064e0c8c5f785570c7a2a545fc816f08d227a2321c0650da61b5429d8327065200ac03a896d038a1b5c5e480ad0c8615542ab8b7d16ce2a543bd85cf17e61d662b3898e8c872fbc015c1130daa1b4c36b8bc900ca00444fc81c30c8600b40158a951322155c1368157020212247ec80b28c8727e441a83771076070c00881e10daa1b4c36b8bc900ca1b24193831512da040c3ac8557152a00bc0ae89910c8632f4137848901661c8440d87e5103e27142ea46438da61b544fc86d7179201943ac8557152a00bc4c8815d12da040c41a83771076070c00886c90a7614a419383150c86190405987210fca207c40d85d50b4a06c41eb8962931f152c82b481b8daa1b4c29d85310ade26c41da89fd00862e223acc6d30daa25b408189f91076070c00881130dae2f2403286c9131e16942eb881b104220743ca871f0eb2055c54a802f132209bc58a415784da055a4c7c6d50da60ca4294831512d2057401880b5131d25a669986d50da60c9c18a8969196527e60088835069a1b5436986d7179201943648327062a2d9c1f68555090a0dbc3d887e5103e29944b68035038a05742eb8cb3138b16944b4c19f12d120d629d88350a6e0e1c4e249e18ad60f4c2e149c58da61b5429d8327065220d403a896d0dae2f240328b670aaa018c5f7477b80ca0fc436a86d30dae2f244c8848904de040436480b30e421f9440f85d5136227f43bd8043155e2e2408f833d010526c61948531063a036241ac0650da61b5436b8bc9106a15545b38557152a00b44b6802f0a7614dc1bf83290a620c744d880d9010126c636a86d3065214c418e833d1712010c06c89fc90771b543698065065214ec19389b0906b20d40e180650daa1b4c36483290a760c9c68389e11076175c4d8c3f100e625b241dc0110daa1b4c40d881d107626444a6c0b5136120ee38f883b1796341c36a86d30dae2f2436485370a5209bc24486470162185c22680891299070e03286d50da6070c0e28a95005a25b241ac6d50da626c44e2883493c31b54369853b0a5216941e483d9174927160568a5693631b543698529062a0ca44c7c0f914aa306406e8c5692d306c456e49638daa1b4c5d2805515b925362398bb687d325b41f48a94909b00bc4c84835816a26423e7c43b06911cce58b86350e651e2e23080a48ef7019436a86d30ae601044fe477186ee0d1a39bc54d19cd1cce36a86d316921ccc5db47358fca1cd2399c08f18511cc654e85448c2b18544fc89e1018a26c230ac6151462030459c471b8daa1b4c29885290982159433a42058db21b5438d41e1840a078238dc5470b35078629d85310df20ec40f046f98db21b542a387368deb427c2ec46f386ee00d2338c0650dae1b4c5a1855714d5185606180bf149d08160bd820508f715342a2444b851e414a1f7c0650da6173c2d58c5b1a8e12d45cd42058a7614c41d681e0813b1b4c4e286d50da62b7456b9123157d01de0618c6a80d332cc69b822919a5019636c86d30a620ca418e806501b227ea033c3770065019636986d90a760ca4193806700ee25a403280430edd019636986d70db22f141938315063a0c8c032808900ce434c4c7826f091214ec194807712d21b545e382bb09b201a42f48ba7013a43fc5b0801f040901a6034853b0da61b641938315063a0c8c032808900ce434c4c7832900ee25a40678bf7003e00740208b61151e2ab487f8615010d01a629d8531075a0ec42a4856f0da61b5c36c8bc5064e0c5418e832300ca022403390d3131e09bc244832900ee25a436a8bc70576136407f86c90a6e14a42f38ce70d22213437987dd106a191430b846f176211242258beb00d21482033c6d50da61b645e382bb09b21b5c5e2801107de2e9c04e8067131e122438d420581fe11ea033c09d0daa1b4c36c8bc70576136407f86d7178a1b2429d8531064e0c743bd807b15e6035439987350dea1be43b8885300ce1a44089856f0336081204ec06501121b64369853b0a6214a4194831501ea294c05f80c1167e2ef426084bd0ce202744c7877b16aa10cc67c83ad073e1dba1f7c06501121b5436986d9178e0aec26c86d7178a1b24298852906520c542f484810e6203d452980c1177a130425e865508121a3442886f507dd1cc636986d70db22f1424086d5178e17a415d84d901fe1b2429d853101aa1ccc39a86f50df21f3c42984270d220cb41d683a50edd1c6e07f826f08f702cc39880d4884b079c15243ef8f9e109204ec6d30db20c54294806501120ca407a8a530daa2f1c36b8bc50d9214dc298848904de02340458bb101da104c23784bf0c2e19542a2809d0bce17ac21e8af30aa2079c4a6409d8576))) (q (q (ReplayFast.packedGroup 6 0x45a5e6c6d70da618cc3188223087e2cc2386c7d90e192f262268356978f0c9c191812302d12f1629d853706820dfa5e1cfe10c652f0636a86d320cd290e521805112cd2c2e36b86d31616404c0764b0b8c32187c5854b5b8dae1b545b1865716b52ef668785cf1a152e765de8b30969f1b5c369901506ad2d3631e862494db1b645368b4f0ab6155c5a64b4f8db21b5c5ce8559169d2ef630c8b0a97730d5c5dbc6250f4e20be407882e976304348354847901e211a5c9c6d70daa352c65c8d331a9234fc31e8bb30d0231146a74b91897a19ca590c6d90dae1b543698b21171a2e4c5c78b9114f2155c32c8d3a95972b2c5c94bad96aa352a5d4c5290a6212fc29b846b0db21b5c369819d174e2d7c5888b97172a2e6c30c85a91a952e9e5478b7d1a9d29b636c86d714d92d7e68b8b5f1aa92d9e5b38cc0956f2adc6714ba59a0e34dc2228d1a971704446694b83878a0f046874b7d8a6214a425f8b2e96cf32ac2228cae96bf11146974b598a5214ec1ec8d4f1a1e2d541e08b2e96ab343c2228d22969704440f24b4990861e8c1a948ef821a23ba588c4af096a314a545c6d70da601945e085571515283e50789fd0daa03b4507865916212d0e36c86d500ca2eec32c8b32967f1b6436a80650cae2e7a3f4c6dd189a345c68786d70a7614c429484c107a212d457985a70fd22d2a59dc3570b662c7c3d247ed8d021504331909b0fd92cc68428fd6965f1b543698b911726195c5c54b29a0f63f5a422c6d50da621144fe8b310cae2cba593cd23088e308258fc82d101529de36c86d31a9634ac1df84af14ed2c6688e8d551a5e31ac58bc4b120e92c56298852909821b6436a8d3f12ae26343f24b0f98ae2c1e25a839494ef3f8c56348458daa1b4c53b8b2c8dcb1994372884495f7332c68b8b1f18992bde088901e95e71b6436b8b591772156c5424adda09e1db256dc1370dd7000c375874c95b3044458f4ad7862a0c8c12986d51a9e32e46a58cdb1a46043c114844501da2c3c32c865720a5297618a832304a6343c68b8d15195629746654ac98d4e20b440585b49583150400186eb0fe12a4e5498ac91a292a4e5608a9295a7043c3f74ad18b522e72547c6d90da62a3c5624acd833a40e2565cb070c362e3a564cd0308923042560c445089a305255dc24501552a9e30d905294f729ec6038aa70456328a52fc6dd0db21b5c52b865914be2cec2ad8b1894af1b6436b86d514ad2a4e695844718511b7636b86d300ca1b74549855916c929763538a5c95071b5c3698065176a155c5414ab58c36407a559c9630db21b4c59285a916512abe21f8fea955b0d5c53ec0030f46210c36f47ef8fde104253dcaa7045208b46054a6d94f629f42aa8a6c95271b5c36986dd15252a7e35385b48e9f1b5c369874e953b1b6436b8acb159215545604a958a5214dc23986d90da6353c6aa8d17223a30b42268a8f972616a45c6474f8e9e2a3c30d861915652a3e36986d70e9e03b430e8ad29013210c4044a8d9aa234ac39b8cfa94ef2eb432c8bae94d710fc1ab4a5797862a342ad8b5e94ab32d46a1822919ad283e36a80ed15f2195c57d49fd8cba196c01549fb938a2e6c32c8b9893f334fc1df8d0a93d3258c36990050cb22e6a4e2c6d50da62c8c5948657164d270e369802b15ae196c55f49918b4e2b524c6c3a31a7d25a61d18d4680ef01dc4b1c5ad0b56019203bc6d9013a169c55d89c30cba01da4abcc5f096a353a4a6c10f2129251e489893900ae251a489c05300aa2842426c6d90da6290c52085a9141d20ee36a865d0cae4014593817d159920d636c86d50da62e545cc8b9b0b521964563817d16451fa62aa8b968fcb2dec5bc857315411ece5b585a7153e15cc5b647b195822d4c2d48b4c8f5f282c4ab470b81ba017c00190190e151eb607f826b0165180e30185448f3b0744039477b8b660e4480688108eaf140c363474f956a2b6c56847398b62155c3114385880a076403a4383870614d41c2473387e60f4a1fdc3fb09ba14fa2ebc6d10bad1c8620180728c8706e42ea463f8c0e139434f43ed8daa09f42fd864e87d30aec34743718a920d1a1b7c5230a4e0ec20e1c48d0a0e0fd429f41558ac6172a075c435083103a613784890a420dc405740bd8e9e04d2016c345069215241d8402b81d200ac41a86d50da61b5c5e48065065214a41938323062a02f42ab8a9502e200b4017896d132203ac07c8a5500a2014c56e8ba51fa20d6439940eb80560c9c1918171106a1b4c36a802d12da00bc1948529062a1dec7e8896306b21eca05ec0e900561b5436983290a6e0c9c1918c8d01d626444a68bef017a05c40aa898d152903ae36a86d30dae2f2424480ea82ab00ac0aa81e11a6a1b5436986d717920c9c1918ff1048a34dc0a0863f02e203ac426415583c234d464686d50da60c8c18e822119a607ec57b40eb82aa004441d80ea82ab00ac36a86d30dae2f2403283290a760c9c191807502e20fa2075c6d50da61b5c5e4826f005632345e58363106a244c03286c917de02cc0e183770e4233bc3f2800f0eae207c2ec85d70b4a25a42a081310fe21fa40aa87d910821e7439c83370aea0462074c835069a1b5436986d7179201945b383ed0aaa1214321836f0f5e207438f8bcb01d2264413780b281d31b4c36a80e915ee019436b8bc916ce) (ReplayFast.packedGroup 6 0x270a076c0ed0c191b8633290b10f7903b603480ed0e9e14ec4f0852907a21ea432a85370a621b823d4c6d70da614ec29b8cb319821a9c1df8065174618f42aa8cbd16a61cdc1bf474f8e9e278466d81111a96195436b86d30a6214a418e831509820a9462f8957051e2ce455a8b348e9f03b44f080691972195429b85310a521b8609b81f1048a11cc3d441378a6e14c429484c1083611cc122913081db04dc07689fa87df0a944e2413781da14dc294846b13c2336c6a58bad0222348c32a86d70da614c429484bb108a12bc1428bab154e2eba076c0ed026e14dc294846b13c20ca429d83d107de2a4c122910d01550fbe29885290caa12ec1df8b2e826f14dc294846b00d20c9c1918cb319822d9c3538137150618f40b49011197903b629b852908d627840768d4a826f195436b86d50da614c42948bb3176a195c25f8baa81db278432a85310a5212ec5ac406980d2283c076810f00d2311436b86d30c66088c318843f13c2353c370813681db01a409889e106460c541f78253188a355455b80ed1a9e1b6436b853b0a520f44830911d17390fbe3a7806907de150c5e089e1021e447455783ef0a862f0429485310f53130420d474f80d20fbc2a18bc10e8f278458c4137821e1e8c3a3835712c604da372c6a70dc9112e007833880d3195408786d70da601a4225863304462bec52e853707de1b5c3698069089618c42948633049211b44f08d070caa150c098810f0a620c9c19182850982313420c84b5178a1fa40b49011131e34443f68d0a8897341c4f08d0f0caa0fbc2a181310a7614dc19383231a2a2b3c353898f0a9205a41bf86dc80d31954098810f13c21b5c36980690c6618c4111843f0e9e40fc88f89c51a46336c4ab844b18bd1d3e29b83ef0dae1b4c03486310a5218cc124846d087e278429d83d10caa14c42608419178a1ea2034c65507de278429885290e9e130488f89e90a8e01a252ec53b13c214a41e886550a6213045c189c28e9f14ec4f0852907a219541f7853109821d3c20c841b178a10fc3d4cb830262043c1ab87a30f52210c3ec87b70e9a2c3c5368145178e04d43e4c22303d91d3e4f085310caa14a42608b11170614dc294846b0a7627841e8865516fa2eb452e8ba487df1d3c4f086d70da61f241f7856d0c6618c468b8d4f044610fc88e819f1661283e6228d1687df1f2429d89e10a520f443a7813107de40fc2988a0f14aa34bc25d8d4f1a7631ac258911d14bb1b6436b86d317362e5c5ca85570b52253252ac6d50da619d2507c3ef223d1f263a7813107de40fc08789e10dae1b4c29885290caa12ec3e48d071a06332c2578a0f0ace18cc3188bbd044610fc5fc8b42941f1f243a7813107de40fc68184af1a0e278468785310a52195425d853b07a20c9c1918a0f13862d0c5de85a7131e05a45454a0f87de18323e4c3ef0e9e04c481f87c913f718344e2c5310a52195425d853b13c20f441df89c3938a27f44fd47c98e9e0fbc098903f13c2348c25785310a52195425d853b07a218345c189fa8c1b195418e831505490fbe3a7810f13c21b5c3698631087e15142b683ef1a2e44747f543ef8a762784294874f0a8a0f442b3856d0db214c426089c307de341c6268bbd096a2e545a1896302fe2b521f7c5310a52130429d83d10a6e1b5c36986310c66092423681310daa0c9c1918a0f0c1a1cdc80881e706fe05a41f78c570f9212d44fd43ef87de1b742d38a5e941f0efc5e683ef200a34c43408d3487df14c429484c10db22f3480283ef0b52195c5ca49c38e9e1b5c36986310a5218cc2a285310ada13044f0843f0446043c6878d3312ae270c5a186e1021e1e8c3a383550ab204d24fdc6d50da627ea4e1c5671a7e1b6436b86d502f2079c3068d490d02401c555857517751d3e09889e10db214ec298852906460c54622874f04a6447c2a2856707a213040348d4f19c6355469d8d47223a08a42e78b0880d314ec29483d102620c541918253141e01a44e18a550b9e01945a186a720962cfa4f4c13113c2311452e83150646094c29d852907a227a46718d551a76354c88e82290c7a2c2c5dc49e993c204c418a810f064e15043f588430f4606c44f08131062a0c8c129911f0a62311429484c1141e270c29d83d114ba2b5c5c18b4e9387336c1148d4a8e9f31143a789e10db214ec29b85310a5215142b383d10982106c2398b1303e2088c05089c318d6353c69d8d47223a173c5928b95018a29024e1c567021e2b342988c450a52130429d89e107a22b3c0878b5515ae1a9c4e18ab313fa27a25aac95720f92c4e0c1854495af14c46228529098214ec1e88c671706067c25a8ac68e9f27842a2856d0ace2b3c2988529097614dc235813106460c5458c874f1622094c88f8ad7141e2d0c03485cf14a92b3e6878d151a0e345c5de8a778d4e01923a7c5310a5215142b684bb0ace14dc23589e116322c443a7884516862eb45d285cf17cd1d3e2a289e1026215b458c8b110a7614a41e885310976159c29b846b021e1b5c36a828502fe29dc3a781e70c1a2b3c2228be70fda349a567cba7159e258c5c9474f962614a429884bf0a6e11ac4f086d70a760f4458c8b1114ee1d3c5d487c912c62d546a4863d1755278636c86d30a7614a44f04beb82222faa56ecadd03c930468548fd697f30a148294beb83f6)) (q (ReplayFast.packedGroup 6 0x1e5624187ac8c871b4432143e98d9a0fa23c3c6cf0f2d192613c90ca8c8f1b3c32440ff8d9e191a06ac0ff01a91ace36586b28d6b1b2c35a46b18d961ac2322c6cf0c891a2e366868a8233043408c411d821a047208dc10d0235045e08681168bb31b442ec40b3820202ca057c101015d02c608080b08d1b1b3434646918d9a1a42344c6cd0d111a3e366868e8bab1b442ea47858f2a1e12001c78700051db63c3876c8e5b1e1c39647178f0e1c5a381c7870e051cae3ec872a8e2b1f6438a47078fb21c1a380c7d90e011d7640e875c8fab20e43ea477790721dda3bfc84f0efd1fd640788248e53203c39447f1905a20023f3c8430fed1bfe42186fe8fc3210441147df90821fd22a0c7f10a8114863f385208fbb1f8429047db8fbe14823c8c7dd0a411e3e3ed852086171e4418546ef8f1e0c2a001c6ef00051b7e36f800281df03f4077484d822240a20f1c11103c504d608781348267043c09947338a021cca3abc6d30ead18fe36a863e8f3b042c3ce472182161c82422c6d12291202e08391128fd7041488847bd8daa43123d1c279219d01c6085807080df042c0374075821601d2039c10b00e5036608380d881eb041407a45e38db2178a2f0c6d90bc1177e36c85de8bbb1b642ee47938da23f4a351c6d50d45194e36b86528d8f1b4c36346518dae1942327c6d70c9d193636b864c8c971b5c32540f3820a03ca07bc10501ed1b1636986c48d871b4c36146c18da61b02350c6d50d411a7e36a869e8d3b1b5434e438582160e123c6c2cb21e51d4e185878d10721d4a3c4c67f0cf51d7e185852121ea1e4a3a7c78906151c9618587950f2519e6087904c8c1b111442243db8a823f7440543d587b6149c1ea40ed8a6214a418e8315098203b21f7c39d200d0ca6219841683cb21643af41378daa1b4c33940bd821e02f207cc11104460792076c2a5138501a607680f90da615b436a8bc1199619d4142811100d232ac80f8223226103e64f080ed1a2e01a465586d70da603e47f88ccb0c66088c19440f981da14a429d89e107b2343c68b80f91a2a1a9c5c18d070dae1b4c29d85371746183431e837f0e6e344207cc0ed1a0e278436c853b0a6214a41ec80f90ada159c68b8bbd09762e0c59f8b9481f301a40768cab0dae1b4c29b852901f204dc31940f987de03b4294853b13c20f6407c8ccb0a6e345423581110daa1b4c5c1874f0a82088c3f8901f0fb20a143de8679093e0e521f7c0ed13c2340c07c8ccb0222345c2a087f10fb21ef45c184af072904de1278b7281f303b44f08d0f00d232ac29d852912ae3fc468b8d150d4e0f6468b8d030da614c429484bb170612bc5cd40ed80d2278436b86d30a7614a407686330c62088c21f80f90ada159c1e8813707de0efc1ab87a310861d943db87eb0e4a34ec6698111072a27f40f2472593f627a466b83950b9e2cfa1f7c0ed13c201a407c856d0ace14ec29483d1026e1b5c369863304460fba09bc6d90a6214a47f88cb91966331465a85cf077e2cfc2608b9481f304dc07686d70da618c4231843f13c21b5407c8a550ce60a1424f8725077e4002392cc2118be2e0c06e8357019a1e8c421872481f303b436b86d30c6210fc07c884d131e2404669498f81da03e442686d70da618c421f85290a7627841ec83bf06ae1e8c42187eb131e27ee4f48ce2931f0d5c3d188430fd6263c4f4c1110a81263e1ab87a310861edc3f58395167e173c66b898f14b21502426c0ed01f21b5c3698633044627841f7cd4f19b60ca60888b83203e400c4fe839481f304dc07686d70da618c4231806913c20ca429d8529064e0c547f88cb9180e0f640d880f90792213406e8c3c826f03b403486d70daa1b4c29b8529026e0fbc2b68a550ce618cc3188285093e088c21f846d049e328c65789c58222414a3a3c3bf10890fbe07686d70da614dc29483ef0e8e11b41278632920304443f4c3c91fd51d1e07683ef0e8e278436986d70c6a093c294853b07b204dc29884bb077e1fa414289c31a5e30b422389c5151d1d1e1f789e101da04dc6a78d230e8e10fc5c18845895e41ca3a3ccdb1a4604446a786d70da618d4111824f0e8e2c9c4fe87ee87df2784076813700d20c7418a8cb907de33123f4c2230fd234bc6718c2d0222111c56e47e984462bdc36a86d3199e302c223907306ae1e8c42187eb0a8223fc32b89008e8f2bdc66d41378dae1b4c29b8529178503b6076806913c21b54369853b0a6e14a41e887e9108a04dc3a383bf13f615b42a286730cea127c14289e9141e11cc2099131013e0ca418e91130101283e3a78223082e2f145078af719a5283e3a786d90dae29b43068139151e2a7430c8ad093f7338c0889003072a127c557841a93d33384088900e8e8f03b429d89e10a520f4403487e9108a0efc3a386d30ada1b542988b908e8f14dc294846b0db21b5c6aa8d3b16be1d3c5c78a8f171a155c09c8a78826f01a407687e90a76278429483d10a6e255c6aa8747223a04dc0f8824508e630b454a844d158a271609c8b208e8f03b43a389578ada2f02422c0ed13c21b543698d4f0ada2f0466d81110ce6127c83e47e993c21b543698cb9198a0efc2b68bc1194604443d4c673093e403a3a7cb0b0dae1b4c565460d8dae1b4c0328ba30aaa2d4a076c74f0caa278429d85310a520f4407683bf0982) (ReplayFast.packedGroup 6 0x4ca414c6f911be355403b819d0c7a1d645868c9b198a05242b081330ffb1bc43fe46f991be355437c8d530c7a27f4204853b0a6e14a4034875914b6326c08690930fce15840a28149198a05041eb824508de0d8237cc8df0eb21be464d818700161e5c0f9882893fb237c5df8d2f13fa2d946a949fd91be2efc6aa863d0ace15142a489fd19fe1b5c29d8531075a422a52dc7591936355431e85e70dae0c9c191831d062a338c11081fb15da331455b816904a6052452d4aed8dae1b6457886d315ea14ec2948b0d1a9e0f5c2d38aec977f1b4c36a85650ce6127c88490ff12ae0e5c52c900696cb151c8114b4384462d060f981ec967b05146854a698ac61512338ca690ce1237e46f89fd80ee159c0ba8b3c8ce319c44fe8a8a967b1b6436a853b0a62167c2cd833f07592a260be807694d31b6436b86d5151227f432b8b3d1682155c5344a898daa2d0c5b28557151219645314b658dae1b545df865916692d6e0888fe491bf444c82b86d70da62d6c67d87590c7a237c5b290930d4e1f9c67b8561161a402c6534b5ba0ae195436b86d30a6214a4891863d16ca13045ad51238eb2325488ac10d001e150489b839f066d444e2a4913ea0af4474889810d1fca28743dc8ff92246415c67c8549222a0e5c1c95057801e415c19b5123896a318a88ec547227d444e3ac8c9290bf217c2ea51118c7a1882887c0dd00bd1c2e616870b18d5443689c811ca1ff01dc36c86d50da6167c862c1730ce9418e4238664938714dc298841308791c6e0cf813280ef01a483186d90daa14ec29885290ace1d642a28549075a167c0c3807719ee3244006839f21fe04643a09137066e0d8c86240778db21b542b385450a9214ec29883ad0b3e1d6483186d30a520c9c191831d062a05dc06c86750e360f5c03b89c321aa33fc086839f139d44262a58544a1ff418c65c8d32a1f7450c3c850f7895e104287ac4af0fdd43ae36b86d30c7a1a9c311891121b720bc81750d3821e273a867c10f1fc9432e29d8529218b0f5c1ae4ab7956e33124c8cd1b084634d24b1c22715ed0276007811880ef1b644b1807713220272858cd3b0d4e34da84fc73b1fb604d284bc7e70ac14256375813496930e445a487b690bf1bdc42f507b82ba04fa835c71d01651bb6376830a997305240a2813f19712fbe8a9835297bb41ac5f7814917b941ae0a3814f1965418e36c86d30ac61712830c53b0a522c341eb5057872e0e7c67c85492229413e2e086c6a09b09dc328504b81b20b1c04144978a5a149424b84912209411e27382c101b140fe26d84c0a0730bdc07b50358b9e40ce5d4857c94fb29f41a950298c7a1572812c63b0c4940861df8390a03f0bc412a4c199832305c19550198d1a40568a190f8a0270e7419d8393200b107424f84189fff088c0a04ffb845204d27f9c22d02693fbe21f8fed883a105a7f5c50f01ed3f8e2ae818720c53f861158b4a9fbb0edc88b4fd98cfa19d426f8bc298a7314c628832a8d7715a40d786ba9fa718f42b04d2b8c0e19ea68bc2291fa9345631e85f29a230ff487e4d0f83a61782685c1f302592e8e1148135028a2e8a683c82f0e952e8e5d1812c9a0702d40414ce7828a088c09a4ce1888a0d5266dc3f706b9333e87586b499970dac5654cc18f720e4a657c27902dd32ae553880098cf15442f281d703a604aa62fc49f081d31362068c2986c610fc1af4c25801235ea610c39d0675305637191210f722eca605c419082e11445d64bf9879a2d9a5f3cfef02312f3633d867505ea1d5a5e3c67d0ce60b0c3514bc589ca2f0e16486a2978309dc3274baf8832105c1a284b9175d210619b91390231096e1e0884084af096c1878256908321041a94bbd833a3f5a5ddc14d02692ed6217841897670d8c4274baf891a11ca5d6c4b7097214fa5d5c67b0d460c343634ba98ffe28725d3c431082d1f0620687c50f821ee47fc839114f20cd25d2c3c121220d5a5d1c1f31fa90d0e1b18342973b0e54859840e972f42441aa4b938d4a189a5c8c56908f52e3e2e7855e952b12c454a4b8d84562c925c1c39116fb3fec19b4b7386ee0d225b3c37306b92d7e1df835696b3001c8434b55845a3f5a40cc81906a92d4e1cb8b4f883a0d2a59fc39d139d2ce63bf90f8966302d401b4b2f9ff60e42593c00f000e3642592c1fb1fa92c86312855b02692c661b2835496270da41aa4b0f82ba049a2fac63d0be9210e421854096170f047ff8390961341bc2064afb816a00c256ed08715af1dac7ea4ad584e60952568c49d01052b3e10d812e959b069c0ac813e95970e748ac404d80c60132562c36306a92ad63fb8eb6956711142248de0955f0fdc557484f909e0d72557c1d721f92aae0a7800702312a9e21f9046953b12c41ae835f076e10fc54ac39521662002549c7b907292a3e24f867a950710348288fd494f30d8c52ec3b706b929560058118941f424c4fdc82b0c4927a62b4909893c3108c206498f816a0202480c7e310c121662a8834a909f0edc1c84843a0be1032420c39106c60e5c1a348398dbe3f9c1aa482d8bde078a412c3a30721208e1c88ffb066920765a5876d0f7d203e2e5849f076e0e523c2c7850a41200625884108fef0f041ab47d98baa1bdc3ee47ad8c4e1044352849f0cf91e5e0868fec80ef127c03b40e9820203a2076c65501d9)))) (q (q (q (ReplayFast.packedGroup 6 0x326c0078b7f14e21b742ad833692231b645ca835915e5239647280650a9a1be403481bb0c1e2444649810d131a354c3d4c6d30daa150c3d4498d8dae1b4c35386570cb2354431886331fee10fc1118d2720a62b4a488c60f0376166437c854d11ca2444340898d193604347f28b1f1466067409f819f1989263636986d50a8619cc24f895714b2403a488c6d906460c746468d350d0234ec4ab8cd3044231140fd8cb320c22baa472c54d0df216640dd860f0a861b5436985cf0ae2323469a810d0d0234ec339849f1153400c1c646f9878a183a372c00f066d1b764748afc8b33166403443db87b62a7a2ccc0770376323c08686f91a8616646a3902f1fca1da436e459980ee183c0dd8c8f0df2350c29885290caa1a9c45488e50b3212ec5458d308b3301dc64786f91a86043447286e5050a1a9c20b859903e207bc11186091a8243ac698459980ee166454b9061222d239603b88e4915301dc0dd8c8f021a183c37c88a911cb12d462d48a980ee350c817882f0d4e10fc313822320b21b9414284111a3e11840f885988df3043403b86d70da618c47fb843f1a3e1be487a8d468f93108c19c46f98a861be236ec7b900ee150c36a86d30a6214a43398675093e0a144ab8cd7097a3f8460e8fdd07291abe86d86dc87a340bc1dcc7691fa906ee03b860f0aa2153c0dd8cf31a8234c41e883b90d5e22a420e84231a3e3fdc20b8d43087e118460e88e5205e283c4178cd7169a084c3e448e580ee1b5c36989109153183c2a8854f037601dc69883d107721abc36b86d30a6e14c4454843d1fee350c4c688e5143a24465d489110d4e351a472cff911c926362a881bb15120f42472c0770aa233cc1cf8334915315442a781bb00ee34c41e883b90d5e33cc29d853121921b5c1cf8b708d5f01dc6a08cf30dae1b4c29b85310aae18f46a186311fee10fc21e8d1f084622a442143b9837601dc2a88cf30a7614c4864854f1a8234c41cf83b887a301dc698853b0a6e14a41e8837f13f229b21dcc6d90dae2a8c5bf8a7111d217a42ad8a56837714ec29890c90a9e154430785430db21b5c36a86d3037634d4677839d0ede01a41dc8d370d4e34ec33984fb17022dfc573861913862dd227dc6d30daa150c339849f0b4e0e343dc8fe512ae2e2a1dcc6d30dae18c421f853b0a6243242a88cef0a9e14dc7fb843d1a362644472884283770e8c2e780650a7614c4864854f0aa21b6436b86d30d9214dc5518b7f14e223a4136855b168a0dfc4c68bcf16c62dbc24084d1037635443228631107a3f345b584fb07721f8a0ddc26d0d4e1abc81a82b9037640625b1ccf9083a295e57e8334931b1b6447486d716fe14dc298863d15ce17a421e8a1d1fee3fe419a8cfa8c1f150c03b86d50da614ec2988d3f1a66183c6a58a570aa2153c8648cf71a920e745518681131a353a573c6d90dae2dfc2f48b6e95471b6436b86d5170229d42ab8b8494af32443078d4b14ae353c08686d70da618c421f806921ea2bb252bc6d30a861b544c6c8290ce5183e03b898d1a6601dc69f860f0aa232440868fe50f7215346a4863d0dae1b54551833f15ce353c3408a5716c52b9e2a186d50da619cc24f8392954734cc307854d1a9218f42a88c9100ee34fc2a186d90dae1b543698b8514e62dfc3408ca71971183e69980771a7e1b6436b86d50a7614c467b83ab073a183c2a78d490c7a23ac5c28a7316fe28742b985591ff22a8c19a81250bde2b9a307c0771a7e33dc1ce853b0a620eac69986d90dae1b546488553021a003c50e902d1ff2308419b841d14ae183c0f98797023615cc2ad8b7e994f15cc6a790c5154531ce816811c95a71b4c36b8631087e33747f88ad3197927167f889c497bb2b4c65949c58da61b5c318843f08221f1482c87f10afe1b5c3698633044618c421f86810cb2271466e854f14b240ba5dfc0dd019a43a404c4ba980ee04444ab8cd696cb043c82a90448fdf11243f74b498e1a017a57aca271432023c4bd4af18cae28c2576cd4b1fee348a46ec3c11691236636c86d511c223742b888d895232c346a74a8986c6432a507c22b141d299e19183151fee118412a4a6582ba00da52fc39d19fd296e8558d4893fb0d8c03490ab21951d6686580688dbb1a9c310459f929a32d209bcba90afd01de03489fd076e1d645448b0d00ee0e5c54890d318e501de09b8a650eb20c9c1918a89161a05a452b83630dba158c03b86d90dae1b542cf90ff02e6296c52f86590ab215545334a6580d227f41db8759191a04345328aed139d299603489fd15122c346598759064e0c8c0b48c8d076e01dc0ce854922360e5c53283910f6e3f6c09986f317b92bb61cf8cee956f003c19d4a91821a273a544c53b00d241a44fe4a5786c61b5c36a8a570ab2155454849fd826e0d8c1ae48df82ba04aa09bd113026d21060078840826f04dc3ac8c8d222a33ba102cff9021a287209bc0770dae1b4c10280690ace1d647fb8829026e2a2446f91130c6218cc21f8fd10ce2326c6978cff001e108c4c1c39f066e419420648df9512159c1028829026e1d6429d853111be0eb42a4854491bf01dc36b86d31306354c3198fd10ce120a60348ff720ed0816102856513fa102437cc5310a5212f409b420591be1be42b188291aa6081452dc18700ee06743ac8b0d193633140a48a55211a) (ReplayFast.packedGroup 6 0xc564d88315094a01dc29d8531076203b401586d90daa14a463584c112d203744d08a39147628f40618573144205dc502436d932a281c0618a02863b104c25e4315811214a418a80f483c31cd406a40ed805601dc2528d4680eb043c40d402b80ca01dc0158075215634fa03ac069063a3fdc03b802b1a86167c03286d70da614ec29883270d4e0ec40f0876f1a8203b431e877100ea2fcc031896a805701a418e8ff70b3e01dc03289fd08121b6436b86d50a7614c41b6802b151a3544196839d0c1615141d5841d0ad60cd457691370b9e23a42a0402b8b3e183c2e8802a8c1f173c53b402b80560db418e807700ca27f436b86d50a7614c46a487370c160eac67b841d073a0cd43b7879b0cae3302015c36d00d20c747fb859f00ca27f436c86d70daa14a4191831500561a9c307890b11c2243c30c861b0aae23fc46888ad08c20d6412c88f9027203d446180571141183e034806521263f6c3078397073a19c48558cf68ce3019439b87711a922fdc5868b5d197a06740a681328c1f150489b80650c1e1cdc52d460f805601dc03289fd00d21b5c36a853b0a620eac5c286190c3642ac5bb8b031a9233dc53386e5202232421b6c6810b3e1b6436a85d106da173c4858fe50fe20e8c2bc436d80d20c742cf84090caa1b5c36a85310a522bb431e890f205e1fd42f8841d06d9174603290aa8b3f01a418e8ff700ca01dc6988d370b3e34d4340802b0d4e42ac699459f80d20c747fb8d3700ee34c4032853b0a621cdc1d58cef0a8a0e742b5876f0d4e34ca18ec5310caa14a425d80770da614ec1d88b110b3e0c742e88d3f0c1e043c0888909196a335c3538ff11a85183e03b853b0a620ec4032900720b62d3c07645d180ee1b643698b0d0ad632d42e1810f21110c7603b853b0a620ec436c86d5063a03b42e8905b120e15c448145d180ca2d3a2cfc0771a3e0e8c18e4599844e3f522adc36306a5129603290d0890b11a4129438d966e02fc4fb436d898210620ddd08100b901960dd85310da61b542a186730a5212f46228675050a127c36c80650b8a06742e183b706460c545868957105230f407b8253210641fc60341bb80ee14ec29883b10a5213041c681bb18b6351c25a831d91ce401a0ddc38d0a6214a426080770a760ec418e836d037612921b6c38d090906ee03b853b0a620ec41c6876f0da6150c36c80650b860edc36a865703750c7618e854f0aa20e342988529098201dc29d83b10a861b6436980650b8a04840b984850ce20db2242c065161a1b4c2a186d90b860edc8698cc4863b0e34298852909820c7406c80770a760ec41938323062a066c24284a50ab643546358189137203dc0608a048ab701dc18e832703361dbc36a84b50cae30d40c48aa4894b1b6436a87e4890b01dc18e832703360e3429885290982036429d83b118b6351c25a8aa113ca0104039895e871b01dc07685510746323c69885430db21b4c03285c5033a01dc5868cb5065f05244a641bb91da273a076c3a30949019603b84850eb20cbc03280ed024214dc29d855107122c54298852909820574091854f028a0e340dd836d80ee1b546988d3519de315c340839d096a2dea0ddc0770db206ec6a08cf918c6173c1ce84b516f106ee1b684a50b9e0e740dd44a580ee0e7c679436d80ee1dbc1b685cf0b52167a1c6c0771aa625a46a3838d1a751216032875901da14dc29d8551071205741bf85430daa1b4c29885290ce619d44ab8829050a447c25e8ff5194629ec57b40ed8eb20194191832702e20cbc03b853b0a6214a403483770aa612140f083d701da255c2608b15078a129441d8834894b01dc36c86d512d21ecc6a340ed80d2129429d85290eb20194193832302d205c41bb848507ae445c1b0832f0a8601dc36a86d3063a0c5452c8a67028606740be8675162a0f140768cff21aa003c38544a58eb20c8c032832702e200bc0b484a51fe201a429d85370a520c541eb80f706c211bc27dc245014512963ac832300ca0c9c0b88069090a00bc0b485430dae1b54369853b0a6e14c4294831d062a0f5c25e80f706c219cc1528185027218cc051846e890b0c74193807703350e362e7836d8db21b5c36a8b8116fe17ac57241bb8db21b5467f868107462e02032c5990746019437c86d50a7614a40dd86dd065f01dc29d8531067e0eaa0ddc0650df21b5c36a853b0a5206ec1eb8ba08377019437c86d50a7614a40dd83d716a106ee30785990ab6173c0dd8c8d021a2f2c032802b0ba21be4034834d0d9212141b6832f1fca13ec3dc8d3b071a1ab425287dc86db01dc36a853b0a6214a41b6832d07561b761eb8b6c8ab7019437c86d90daa14ec29483d7173d019629d853100ee23941d585990c1e01942e785710ede156c27d90b08ab7183c2cc80650b9e15cc2b8853b0a6201dc47283ab0ede01a42a186d70daa1b4c3188ff7105210fc68d86731a76195c4e28bdc80cb019436986d50a8619cc24f853b0a6201dc47283ab0df216640dd855b073a31fc08687a88ab71b6447488a880cb019429d853100ee23941d586f900d216640dd860f0db21b5c36e90b10ab61a9c32b8c95170e043445446dd80ca14ec298807707561b642948ff709761b746778d3b073a195c5bc46dd8a6214a47fb84bb0da61b5c31880650a7601dc1d586d91222195c2adccff14be)) (q (ReplayFast.packedGroup 6 0x3b0c11d824b087e1fe475b822318f231d41da819d034606ac09c832b1d7e0a9c1e4835716762ee43d290a7163e017c02e8a9f01c60714762829b07aa2354453829304da2ce23fcc7f91199270e31787568ff310fc088810d021e3a8411189c3076e0f141ae8ebf06c615ac0d585c70b9604fc2e686a50c5e051475d8ec30abe189c41787f8938704340888e1f087e043c7508223152a3ae4230845f1bba3b0c06e80990e221c5485387b91062017c1ca8b070c4e067424f8ec50d4a04fc2b682730cfa0ba412a43fb891a0fea4d8c39512af42cc20848cd822204340878ea106be0d841fa88cd0a4614041e7850d1d7e387c4ab813f04e626c46be8063138601c4436887f03ae16a443c49c38222043470f810f1d420d7c1b083f512ae04fc0b889b1821a04441b0835f07ea1fac1bb802f1d6a0eb4052839f1bba037444a4957821a044470f87eb021e3a840d1817d0e42255c1bb8eb5075a0e7c44a88e7018a234a4abc10d02221fac6be895700c6219c0628876931b09dc8978652919b233424f8111021a043c7508361076e0d7c1fa87eb07ae387c1ca81ab0f6e1eec09f86ff21021ca44c680a51bba037402d80c900c6010c6be889506ee13741d6498d828a0d8c0868111000202b401780291af92336088810d021e3a841b0835f07ea0f5c0d5813f022204343f58e1f119a377406e898d1135233608681111c3e1fac1da88cd1d72029401784b11afa01c40318876919b1054249842f0a6d1fae3f588cd022204340878ea112d627e2050c2f30142142c07a47eb919a0bcc07b89c30fd62354501849f0222043428888fb0cba26c2501c8cd022204340878ea112d627e44e188cd05e623cc4fec50501ed27e6179850f07aa0f5c07a83f501420d7a4e1c10d0222043c750896b078a3afa466c8cd2072270a4e2c3c50e130e54384805e9387044408689b9821e050c75049b19d8a26462b6867c919b0434088810f1d4225ac75f850f0a1614441e288fb11e2233430f86391d851fae0868111021e3a844b58ebf0fd61ab470f850f0a0a0f14479898d8962106c75c496b8ad606ac4b587fd05e603da4b5c50f0a22172a4b4c65d0729255e08681111afa01bc0318870857f073c15f832a9223056c09f490f8a8604ba472c35907a523466008bd1110b042c084888489f7041408484fa876b0ed4454488582ba00c21dac41d076a10cc46888ff02223334295810b020a041c2998885188123461da8433083a14ac0858105020e14cc0868c891862221625e84b110ee226c444840f00a6416402187bb07210ed6085853d0a66044444288d111fe331c0c983b519aa0e94472887291ff041c08490bc91cb041444a81751173014445c48d1910a043463e8105020e23440bb8c31073e225444380bf11a5238615184be91a314f429983ac910b14f429983ad0216041c46888af10d6010c44248d18216234402588d9808221ca468c10b020e221c022886491872bfc21e48ad888e41ca454c10702120202420c2c90b1a18fc42c44e98b36167416484e90d3d20ee1fb85bb039a178a41ad0910ff520a62d0859b10370ff42f147fd8356050a3f2c09906ae1c5c3d547b38d7218c23d4c5c50b962abc09f476f9fb63f9c1aa861d02691d66087822721291cde13b86528e6b123c328470b8916104c23746f9858a0afc18b830d03de095228ec5170a36147432c82db20311b7623184168db30a04329426984d217ac32246d78a121b5617a862f0d851b4e0a685610ffa04d2364c46906c11ab628587ea893b12743294649859215142b486a08c1f137427184188ba34204387805f154e0262015c02b1815167e0158bac87f700ac1fd41c38056070a29fc02b0c9114ee01591068a6f00ac29f432b80560caa298c61f0b6912961c68a4c864f03044ef4323957a2afc32b8ab8862b05145f340eda26e209a03bc00f067244e408d406982ba0502032c145025900ae03b853b0a620ec401584a500ee25a4252802b00d233fc3568065198a043c1914065894a00ac69d83270d5a1294015806919fe1b640328c9b0dca3fe4364802b094a326c356806919fe05142cf884080cb1ab407684a5005601a467f853b0a6e01940ae8bfd07122b2c46c8afc80cb129401583270d5a01a467f8315185a019436c86c9028204b47fc8223048a07cc19b8ce300020f42193c60f0dae23ac034802b094a0d8c67f8323943a3fe4006833680d31294015806900ca1b5c19383230ee234ec5fe85d10da633140b7814d14e51b4e252802b01da34ec36c86d70ba21b745bf45d1894a00ac03485d100ca0d1c1b18d3b0ee203b436c832706461b4c0c3812b028a05bc36a88e90df11b5603285d10da6061c09781f3094a00ac076834b083a1b542b988ed143a1f842fb87cd1aa51be62948a908da701a40328771064e0c8c369816f01da1b6437c88e920651be6252802b01da34ec36ec5cf15211b4e252802b01da34ec36c86c90ffe15f42e785571a9e22943f986f1094a00ac5ae8b0d033a04cc66246c98d92155c4748a1c8d93229450e45d181da1294015806900ca1dc45fe86d90daa0c9c1918c9b02e21744086800714e229d42b98be68d5b01944fe467185ce1ad2307c0650dae27f45a345d19a762ff40a78c9a8b3f03b4015818919350816102833a8a53424c3f38b8e8757279451c80bf1635) (ReplayFast.packedGroup 6 0xf141e08f0b1e0606b4432806100a6018c6c7835d06c20d8c1bb843f1e020e7c19b87990f361ee41c985d11bde445c78284af0f823c4421189e91e191746387805f076a174404a8223015a01a40188165065521c60c9854b0b412196087811110b20f04781890f11d60edc0be835d06c238cc246872110e226e443380c501ba219443b8def0a5e149c88b84bc9373142c81c4865876a031405f887710ca13fc2708536921f21641db8111021e243c785856b137206141e08f0306ba0d842e386ad140e28f4436805710cd28f60ec8720940f0154029888e93730444087805f032606344878f0b10b20edc4dc83c11e0526e62b5835d0bca171a487c3c510b123ae42c8111021e06941e28f0a91d312bc5ce485991d6044408788e91e0221644878f0907460e443dd90590222043c4dc84331e0926e6088810f081e12c471949b1a1f61a324b4c4af081d23ae475890f80be159c88448eb883a216408781111e020e7c48588eb07221ed43ff87b70fce04440878f09083a017c4878aff043e061c2bf867f0c25243e02f810f02223c1c786890f12d2173c8558f0a92d33f8c2be490f8bd215542bc48eb821e0444780841d00be153c2a58f0d075e3c1c21183651e0a3c0c20b845108be3c3c325863d11d5242e0008b8290b30444087805f04c621641b1839707221edc3da8fe70dfe1c141a98f03021e04441bb8d8f06c6017c2a880011216061c026490b8222043c6c7805f000204ac0a288c691d300041cf8b2f0675238e09782790255236610c88d582ca04b2469c36b066d21f6245847280d3017c0c88069159d21ae435887d0ae621e2463c063004d22d620085e29053057441443fd8932194a034c05f0aa2152c1fe83190222064446387fd00d2177c1d7806f119622d446c48cb878a3d9a463c111021e017c2a58f09032215441fe83b706320ebc1e083a31e0622bc1ae85e50e4222d446a88e88f431e843ef8b8e9163138c29b482982560b1409647eb88d202a23aec54b0ace064418c812f059220a21fec05f07fa152c0c887eb025d0ff6088810f00be1d743fe8f09193a32841fe8191021a22c42bb82c305920e8c47488af1196234c46381bf21c922c602f8191075e1544567486f8322061415e82c3025e15dc2a883ae87fb017c0c8831921fa0ff41fb840511c622c402288748fd7086c02f475d8632177c02f8111021e1d740a18f0903220ecc16182c9121e06123aec05f03220a9c18c830d02fa06c43f5865500d201bc3ae83b3059e0b240978551075e23623aec10d02223684031886f10d621e443882d5037e0a4c0c5875d0f011fae18c830d036205f40ce805f032204443f583910f6e1ed484087ff1216017403180691b41242e18c83b30cfe0b3c164857f0af204bc587855100de0ebc46a47eb872e017c18c811107460e7c79e8551068e1c843f543b38aee0dbc1d988f987e60f5a1d9c8b111ea15cc47c43af876614bc1d748d991b223541d188e891b30e8c45748d58aea221e46c8886916b0b3c2bb84eb076515de2bb88e9115e15cc47647eb8222017c0c8810f1e12237c6d08f69061a018c43a805d10e21ccc840887f0f6e25a22bbc5770aea15c445b4577916a15dc48547a58c6618e424786528e67143436247038e061e7a02fc05f13610606286904e80bf0444086810f1d4206ac75f819d02fa060470f83c50e66017c4e2870d093e12d44088ec50b6a1a9433e4733821a04440878ea103563afc1e28e1f02fa1ccc3f580dd1bba02ac21f8a951d7211841ea8ab511aa1e940628a92936304340888733137122e613f80a2906b18f441a8560914f12bc4d847f988b6106a3abc5010a0e106a399c7eb022204340878ea10ff23adc4538a071bba092c11d824f1d861d5c2b581ab014a387c1e08b171d721ccc76284b51172172c47985030d8522e60d5856b1172149c280850d117e1714466887711ef014444d48b983561b0c51e47338222043475b83b50ad6043c75081ab027e0f043f5841b092e12e425b853711ee28f439983f90cde06140e7832b032a3af41d18895117221ca47bc8970b8e22ec2028a568eaf0434088810f1d42281c6ee824f1d86092c45387f91d6e1fac75f83c9014a0f5447884451d72106c3ab849711f6186482688f694af014443a4a07914e1fe45038a5694cf105c81f841a94bf068c52dc1d7027d295e088810d1d6e0f0408681111d6e1fac44c844d1d86111c75c810f1d42225c20b841b07aa136c28081ab09821ae451e4a07821a044406e8e1e914f043408888a71c3d1d4e086810f003a09ac3a98150914f044408687f91d6e10fc50383570f4a429c52b819d00be229c06e8ddc94af043408887f91d6e10fc50383570f4e20bc52b8a5b0a0e28f408681110ff23adc21f8a0706ae1e9c4178a5707aa296e088810d0fd6225c45d88fb00a221d452c8ebf0b5223d420281d90bc529662b585ca94af10fc111810d02221a9431786271d85281e08681110ff20f0475b48a7887e043408887f91d6e088c0878ea1049e3b0c4538a07076e141c1ab87a7105e189c35283d5147b15ac2e28a3b87ee0f4a503c10d02223adc503856b0222043475b8a070b961a94313883121222ad2503c111021a1fac75f83c906ae22ec44b87a700a220bc43a86270b5223d4501c405119b076403948a7821a04440878ea1049e))) (q (q (ReplayFast.packedGroup 6 0xc6c32a86a1064e1b3425684a9021603ec083853d064a1f8c41e90fd0c8a1a0c3af8b810182248c0e289da9703042c082892f038a28aa181c53306361954350832712e614ac18986c50b4a1b0c30b8b81060527760828107145a03044ee4327820a041c1934b818216041c4bd80c105c6248c4df83f10b72276a4bdc10b020a24bc1f883e5145616dc5114973820a041c0848973018225ea181c30105fe0c0c25684a9020a03ec083853d064a12243f1883d103e43f432286810baa28ac06089da96ff1954295831312021b142d286c30c2e14cc18d86a10216041407d853d064a042487e8b83170228a44a88b37130e2cd459986cd057609bc24481c507e22dfc391872501be02ba5c0c10b020a03ec145828d12fa02fc5258a4d12722e045244b83821603ec083810913b227dc4fa892912ee27cc145828d17031b341378489038a0fc43928b7f907e208432286810ba92dde4fa80bf14952dc605f84d9149925f60828107021225f405f8976920314cc18d86550d42042c08281070a7a0c9430a8b6f16da25445b88901038a2de2480c10713b214cc18d86550d422cdc26c82bb020a28a427e82e70d9603ec29e832512021c9443190a30c2e2ddc5bcd0fd16652dde07d8109130e042c4a8853906420fc43af84890ca22cd2480c105145213f41738109130e042c4a886cb0a720c8407d826104de099c57c8b3515c62dd459983f10ca22c5430b862d1656428c596847712012dd629e832521f92dc6299831b0caa1a8408281070c2a2dbc5b6852b0a7a0c942d285e11666169c1eb8b2296df0414083865d0cb212925b6c105020e195c193c327145d2d8e295853d07ad2d7618d832503352d461d18c588bff17fc2a24b49848e07c25a3c27104b11b8614784b5160e1a9c3704b45852e07ba43acb0d10e92cee27f846c96731c9c064481986ca2062597c56b0b8d120624085e90c892c5613e86010ca52c4608780028e130f140cf8708961b0d7c1fa8360812703740494b038aca19f2579c5650d2619ea39dc7e70e752bb62a8901695d70ddc1af4ae7878a406a572c41d01092b4e21185f495970efc5af8ffd160d2afe7f28b1f146529560c48a54890b0c8408283130212028c24280a4957b1ae42e14ab58356171a557cbe906d23462551c36300651e2e08281090f150d46340813681df035407783510e5d2a5e057871d17c52a4e15d868c952310740434a8d883a07cc0434a8b86d60d945f24299853219d2544c16100be00e253dc27904e2050253bc36b0c7a0ce42718560863b136c27f831c94e712cc208479d806200dc201879c94cb0f045564a07806e00c424684030a6d11d60e283f10bad11c623a852508e1242e13981c9027205ba46ac26f0c890bb628880f4814302840f890b505da03dc22e88d481430bcc05080f711ab141420d44938926122c1af48cb89861304280845906c1115631c863308aa194a0ccc5230a5e0f5a0cbc199032e0caa45dc2f50a1218bc36347fb859218fa271d1370ff5080e870820283870d640e1834709c6098a452c5e519b643f21c4c35d06c212341c4487b916a178c202803490f3086c195486f891e192a125c24b028521a6223840c82f32d2440840699176017e13a8140800301a400081790352068c02f83b5114a232c0c8832b10d2235413d88ba90d321bc034805f0222232c0c9800102f206ac7b081a30bbe0ed40d48191065601bc6d0806310f221a42ab887b04ee0502465c06900be04ac452c86f00be152c08885511e7a00040bc81ab11963d9c7b08069033a0ebc1cf877b1216156445248bb80621c84532486f800205e40d183b50352017c03481ab0ade177c437832b02ea22ea488c69d0d46148c26f86c70cf921d61c4835e90df06442b7812b024e154416483af0aed01a600081790352068c02f83b502b604e4034832a90d70f141e08f4c87670bec28880f682f3000402f8179076604fc0908544876705ec0bc41db89be1a820bcc05f000241ec0bc8111030a150c2b3856d0ad604ac097814302b2177c03781db07663d9c6d08f691c9e232c25a806314e621dc43a887f0a020bd436243b38aee21ac1d9836f10de03dc503486f85e6281a0edc05f05922bfc34e41798002017c0ed854302f204ac0ac805f03b6150c0bc800102fe244447182bd076a21ba488c1db02f2150c097805e83b7000402f83b503b6068c0d4817311760cac03482bd0272049a45dc05f0002056c439c219024d076e02f80011222000402f81db027e05640ae806e83b705dc000805f076a076c2a5812b025e056415e886f86560ba40a141db80020ed40ed886f14be0cac2ef82ef0f5121be000831921fa177c1fb896b10d9076e0bb800100be0ed408888bb05d2076c195886f057a2c3c0978da10aa20ebc79e839f00c621ca0edc15903b522ee0a1800090db21b444b8a0710cd21b645d886d00ae21d245dc051140e22ea53ac1a9065516760c9854b0b3924361b2833691eb196432e89069183243453a88c10b5a23d253ac5a90b4e22ea539c8790b5221b2538c5030cde1b0a486c8fb121a16ac4624a6d91f6228c029887e94af126424a8262947b0be40c0490f8a1a23ae17a86c290cb0bbc36148598b861e6e2e585d1839a43f20e1c1c30a0e098c245853687f713fc1fd4001921e23ac0ce8111021e21641db805f0002) (ReplayFast.packedGroup 6 0x2dd42688b330c2a0fc427e86d90212261c08389d9020a28a407d85e70c0217ec595838d09a6120c4d844d581fe14f419286d116f1055e07f86290566055c0848987020e27640858951020a28a40358539064203ec18590f9102e450c2ff8a63003a1e5459584d50ca517fe07f86290566055c085895100d62dd42ff83f1166518a60828a29020e0b9c16f861509a22be2159c10701fe27640828a29063614cc15982bb15c61ac41c645ff8212261c08389d9020a28a429c80fb061643e440b91430db2135459584d3090617fc3af451b902e121c32344d58bce17e41c684d90d19055e0858951038a2dd459940ff80d6042c08280fb020e25f407f80bf055a24e40ab85150a36145c241847d091229145238a4b03020a1c30a85e90c0e135439246078a72041413582671402285c30086d88bd314e4190810510c6215435986170c9e179c2fc8684850f14e419086290ca10606082810705aa0b6c50d84d10c29055e08280ff017e042c49c82ad12fa03ec0838181140217a430a860714921b4414382d514361344525855704d6070400e8105020e0c6c192804106da02cc0cd871f02261d540ab428784d60a1a303c10b020a24e429e83250bc216dc30386ed922628fa2f4c97d04d6042c08280bf12720ab407d86cb05b60a1a0c0c10501fe02fc085893912fa01ac07d8107063614cc2f4818105fe098413782671436292c50b8b7514920fc426886150c56185c3168a4709ee1acc43087e316e21ac62fd86a28c5714e4190865089a314e4190862b0ca1060607f80bf020a01ac083818105ae0b5416d8a11143618543038a4909a2293434385bf0d6214ac189867b0d851ac61da86b91a8a15c480346878a560c4c34344d182720c8418d8533064a1a84351866709a11a1e0f586c48c0f14f419285b90bc1060607f80bf0216041449c818109ab071426a418181fe02fc2f48105055a01ac29c80fb0e4a21540c08a170c0e292c36c85e70bf62dc4342c68d1499181e07f80bf020a060450b897d021624e407d85e9055a2f8c38e864716ea29243a7877d0e4a1f4442a83b5063614cc34286a30bce181c52284d3084d060607d80ff017e17a41568be30e3a25f40c080b2884f02cc021842700264482342c0ff055a02fc0358105020e2dc452683e90d1a17ac2b985e7142e0db43d181dd0525191e00f80b28bd3041436884d596ea29220c0c0ff020a02fc4be810b1272007c51b81f3020e14f42998043075606048a78a448303041c0848a9081ff041c18d8533021203fc4fb86a3030212062fd85f9010d0a1e00e81c10dd90606299831b020e03fc4fb86a3020a26a416c897d0a7a0c944fa90fd13e612040c082ab05520a1c4dd89c909aa26d42ab8cd1042a066a26ac31b064a455a0c0c107021624a40e2848904de1b3c2f38105135203ec1898725107e235430b805100a627040c089ea89a342640b44481820e03fc4fb8533063608ce4c886a081ff041408389a905b225f4157823313ea19fc1378489090219dc3668107021624a429580fb0a7a0c9418990fd13e607141f88725061620fc40b84d101fe428430b85a50d8d134642a8107064a14f487e89f300d60414299855513c61344345868f0bd213544f7914f0755134608383250a7a43f44f9855513c6042c49483f1091209bc3668105135203ec2b883ab09a214842ffc0e1015d1346083853d0a6613448a789ee89031b34083810b125204144d4806b0a5603ec29e83250626351424086c30c2a13f42ff90fd13e607142e78cce8bff041408389a909fa1b34085892901f617fc4f981c507e21c943af883f0d0e191a2ffc105020e26a427e86cd021624a407d853d064a17842d286b510ba218443188370e4a191c0db868713821f8c2dd83e513d5120630b806b1a8a1b34083810b125214e408280fb0a7a14cc19290fd1a7227cc2e781c50aaa155c2b885730e4a278c4da83ab1376218c41f86b10c8a120413486150bce27bc4e487a3067a10f427cc1f10c5e106a119c2af0d9a19fc082810713520b64085892912fa01ac29c832101f614f419282330cee18546a290fd0ca2194c69c89f30c2e179c2e781c50d62216c43191430e4a1a3413384d1139218044f744ad8216042401942338cfe14ac18982330d8e1b0c181c5690cf508ce33f8105020e26a44be806b021218ac31489cd014e022c61581eb8ada19ea047c74f0ee608ca035c52b020a041c18d85330626042432a86a112021b0c36283030c5618a4053806b095a0a3c4be808f017e0e344f889cd012207aa047c1050212029c299831b0caa1a845268a1b148e023c0f5cc1b18121a040f5856b0bfe308a256c105021214cc18d86550d42042c07d81070a7a0c945148951166e27644c38b2d15f21b3426c82bb08fa13e413082df21fa2ccc0e283f10ebd01ae32a852b06261b0c30b86c50a660c6c350810501f6042425484b3095a1a0c4b983270d9a01ac060897b15ea289c23e844f8fb61f54227406b8d9a041408480a7021603ec083899d1246272c4eb808b04c20b7c23e844f18361f5c3e986850e461d3c3c7806b01611a0e08281070d050c0e4808533063619543508105020e2dfc1818683818a030c32d89ae8607195429583130d86185c362810b020e2774181868312f6030449183f107ca276c2db89d28d0725cc244826f0a66)) (q (ReplayFast.packedGroup 6 0x14cc089838d0d4631840f58c690d022d74552438d822609a40358b51071a07ac6348b5d15422a9432d8a9888eb168c32b865916350ec60d5813e871b041c0358c5916a20c6c29981090cfe1a842bf8803100a44dc3a183031892003c6108a8d02390c0e2b6847a84d314f429983b083c3255c1c94157852a07843c140ff80d603fc0ab826916a2199c299831b0d4631641819099031230c2181c06b04d2316433f83b5026d09a60f580fe82af264407fc06b020a14ac1898c6901fe055c36282338466196c32c8a4e84672bc45144157820a01ac6348c5901fe1a0463081570ae214f42998233060628a45108a090cae09a45184303820a14f4299865b0cb228e45088a4f04d316fc3984233820a01ac6348c5901fe1a0463081570ae2042c29e853304d2196c32c89391472293c02a8233147d09a6082806b18d2316407f868118c2055c2b8810b0a7a14cc514892f1442195c02a8a31144608ce2de873081ff01ac62c853306361a8407f8105021624f41da8041008604da0abc3250a7a0414299831b02ae1a840358c6921fa28ac524865b14a1055e0828107063614cc08482690ad208cc5ba8a5102ae1a8a134c991060603fc035826918b23174082810b0a7a0c942f0893b0d4a16bc40387ff008615e2181c06b04d2264429e832521fa042c082893b14a2199c181805514250c0e299831b020a29443518a4902121a9462c8107033a0c0c0ab8c5c860716c440387ff071615e2134c67f03d508ce33f830281ff0414083853d064a03fc87e89aa81ff01ac62c80ff18ba173c62a40ff820e041407f89af0a660c6c35085690d46041c0848157871a135207fc105020e26a44ce806b0cfe196c1818c6880d714e4190810b020a03ec083831b0a66042403580ff04660314061896f123e2dd44d586d107e2191c24385a502ae18542ff82db0d421ad44d7885b10ae132c15791430f1e1a3424485e70ca626b20abc4870b4a191c08380ff0466031408581050186247c5ba89ab07e21b4407d831b0a6619240ab8475103e1f8c26584c7135e269435086a30cce180a0abc0ff046603140618649090e191c083810b020a247c5ba89ab07e20714368810912de01ac29c832101f60c6c299832502ae185c35c86a11a8a26bc26582af0ae61e443ed87e306da450c41b868d0bce194c4d6826f0aae09a4185899313320b5408f87a31336091c0b44157820e0414084896f0a7214ac190831b0a660c4c36186510ad226b4137851d0d62132c26389af02ae2692358c649020e042c082891f07e21b44084896f01f619de83587da8a3b041c0858105123e0424213896e890f191c08380ff0466031408581050186247c5ba89ab07e20714368810912de01ac18d853d0a66147435189af09960abc35886150cee0b6c6a2857113421e542418487134a453c4cf4795820a0424083896f0a7203ec3c7875f10ae098413786b3133626b430b8bc08d6314cc18d86a30d0d19260838105021225bc23e8489134e0a1c4d6451d8c8e041c07f8233018a042c08280c3123e2dd44d583f1038a1b44084896f00d603ec2f38649135e132c157868d10a61f8c241847d091226944d389ad0c020a1c4cc861504ce1472324c31b0a661a84324860521a11926299831b0d422644083853306361a84084866709ab180c043438d8c0a1922119c10b020a14f41928233125e13541c6442780260ed4560438d884e03fc4b9838d13ba122408281070466267426680fb0c8e1484137810b125e0ed4338868580262b02338c7230165191e25580fe871b109c082823301fe041c3238671071a13bc2798a27050e1852213c105046614f419286d1084d19c6082823301fe25cc2418487144a287c082810b125e041c4ce853d0a66010c8a78a208c8f0414085892f0a7a0c9426ac3f1084d0e3607f8105020e08cc4ce84cd01f61f8c3c8852110a643bc391838c884f43f4515438d81fe04140838233133a13344b9806b0a720c841c685e70ca50e36082810b125e041c4ce83b5063614cc5498a2f0d4617e42fd8a25142a099c323842684670e34299831b0466135408380ff01822dd44ed838d00d619dc6a28d4d0b9e34e226ac10b020e03fc060892316ea276c1f88105071a185436580e309ea25cc0358539064203ec18d85330b4a1ad443085ff0d420c9c26587e30912277426a86528bff15a433e44d58bce216c8a1886101f6041c265868d0fc60ad424189c70c0227521c6c10701fe030429e8325071a43f44ed438d81fe0304083838d137e042c0288922871b03fc060852b020e0c4c26a86c70d8a185c2ff89dd0ce2132c4ef8667071919c607f8973091209bc08581070182248c1f886d109ea03ec18d85330fc620f432285e70d4607aa2ffc313020e03044b98321020a0c6c192810909a20a1c4e580a70116306c60f85cf1831135608581070182248c2e0805313a50e36083831b0a66132c26389df13aa055e30186a281ff03fc29e832502ae2de2159c4fd0ce1055e08480ff130e055c59a848904de135408389d9021625440828a2901f60acc06880e6856704140718a2881cf0714185881701ba02ba070c1c5091209bc15d82b301ce038454b42b3857613641f881c5091209bc3af80df01d1055e26a80ff0212261c083810b12a20414514806b0a720acc0ab826b04c2099c5318af915c6) (q (ReplayFast.packedGroup 6 0x2fc4be806b0ade041c070826104de099c50d8269142e134430a8309090e2dc45b783e91096215c18584f7148e18b4315430b8d66185c315430980d60c6c29985fb04672c0c34f40e18216041404680d1017e24e4156897d0a7203ec083853d0dde1c9418586f710aa205c28d8a37061203843af84d709a60eac059865b1489038604680d1017e04140858939055a01ac2b7853d064a144c1e585d50b46178c07084870d1e08cc2db85b90dd903860858105011a034405f893900d6041c2c780e08797041404680d1017e14ac29e85a507960f5c51f43098216041404680d1017e24e4035810707d60fc41d585a301cf1644070c04106d90346046806b0216041407d81070a7a0c940848a29130e2544068830909b209a4367848901c2151c579863f0c2a0b9c073851d166513f62dc85e281c3042c4a880e10ccd136629c83210ca6023431483090ca2034408589510212261c0828a2900d615bc07d81070a8e2bcc31f86150d96136459981c501ce1c9428b848310aa2cac34885f9166d136603585470afd0c2632880d1021625440848987020a28a4046806b0ade03ec083830904c209bc133820504d22b8c268861509fa1a1c2fd8601090e2cac26c84830d22214c02080430fc62a6c1d583f10b222cca343c109130e09bc1348261040a14e439b465182162544328866780822a6a32dc011218d19462f380e18ca2121c0858951020a28a4295853d01c22ccc028805315722c8c2dd83d681c31b3408589510212261c0828a29011a14e419080fb01c2194c134465182162544035859700862c6a068c0d10119192634883eb21f5191e0e283f10de918fe295831314d21b122ffc58d16d91206046863f00d62bcc2f3856f020a041c08484d50c2a12040828107133a0b9c27a853906420c9c5b684cb0bfe1a2231fc06b15e6179c046856f0a720c8408281070186031426a86150cba13cc16d85b1135e0abc34585ff9096215c2dfc6b30c2e19422d8c109020e1202100c105020e02340358af309aa18544d482d912fa179c07d828b16de0a3c2fd89c904ce43e487182008b47041408389f3017e29222c9c105020e26d405f8a008aff14f4192851d94d2178a26ac52b06261b14252c563225d09a604682691669121e0468105020e129223ad03702690cbe192831303620612191c193030909a6082810716ed08160468105020e2be450c80c113950236046806b0aca2bcc6308545221215246188c4900160e7c1348204862b15942c98544852b1704343426986420c6c1928313083a108c20c8c5282ab15248684121887e0292046c121011a30e2090c06b0ace04840ce8185030e064c618800b076a0c5409f412180d6159c2958313052a1b0c6348321021614f4192810902aa06ac52c81850b8a0f4c0c9858f0b2204fc191812102e20e7c0338c4882ab041c2958313052a1b0c6328c69021614f462e86a7078a2a7c408900d07ae0e444b3804313d9023663482950a560c4c361806b02aa121c09885670642042c1928109033a067c0c28c5d032617140b4858f0f3a09a4046415580d60a5429583130d860ed4197819d033e31748448154865f01ac14a81310a560c4c3618567064a0cbc61881930a9606140d8812f02560514099874d201a0e541c983b7072e0e7c2e185a11082312214ac29508ea06ac61c806b033a121e2b3910918620cbe1978c5488eb14ac1898c5d0d8a11d45b18c69078a01ac085810712ca2e6c59189eb0cb201040218b991552165c5b4447598d214ac18986c518ba0a5403585670642042c18d8533064a06c45a4912f18821a7c630808d00c62f544428c31044207ec295853d078a0f5c577865d15c10a56035856718d20ed4190831b064a0c4c0c281931862002c14a8c5d16c60f141c684af18a6106c21f845f155a312a1c6c10b020a28fc4b28051158d0a560358567030a0a542e2858b0a890a56634806b0ace44bc6308185032630c4005818706420c6c1928313052a12bc62984f9188207ec3cb4295820a3184618832102160c6c14a8c41044207ec50b894900a22ac214acc6100d6158c29c8321063614cc1928313169213e488485451872314c6188c5502d215240a48c49087a108c53f426980c62f520abc1c50ba904de0e283f10fb103be353862681ab07bc31f8418811b023432d865712a902364a9865d12d901ae0468269020e01ac5a8831b0a6603bc02089e513a2035432a865b0d42279a07fc5c116c503be035826902162d444a7895f01aa042c18d85330caa196c350896081ab01ac62c818918620c6c2998c690ada07ac84c86a2811b09a4083806b18b22d4407f810b011a31a40f5867f0afe200c80683930722014c492894f099a0b640ab408d80d60e34618808d04d22d44295831b0a660c4c32a86a101aa0484362856b01dd048623a8b7b0cba2e22077c06b16a20e346188c59076a04dc0358c590d02426463040d58caa14ac1898b1d1532298423a812121561b12046c06b020e042c1348b5101fe14ac18d853309aa121c492894f12be133415680d505b213d439780ef0efa022c04682951296257432a865d0cb61b54350896c89ab09a4083806b16a203fc0848985131225d416c84cd09aa055e156815689ab0c6c29981090caa196c350898a890f05140858109003a00c45ea438d84d201ac62c8b510636) (ReplayFast.packedGroup 6 0x42c491842712e500f604680af04020304083810b12460ed401e8ac08167042c08380af011a0804060892309ea03444b9826f09121b3c035852b020a03ec189828b01be26cc07085210fc61c8c42980b3136e06f410289d10b1a060419389bd0caa195c3af861505c61b142dc89be81670a2c083897304de12242b78321064a163c1938787138e047c059801102e108160858107008a248a0c0c28b0ade041c2c8858d137a1a3c19340e1815e023410080c1020e042c49180d112e609bc367806b020a0fac1f289d113a616444db8181037a185417382050465037e035808d015e0304145810b020e248c068897304de1224367852b020a03ec189826907d60f944e889d30b1a0c9c06f86550cae038206fc0c1020e042c49180fb12e60a2c13483eb13a216341938591137a00740e0856f04661a3c06f88510e3a02c2145c10709961324193858d13a109a600e80fe8467042c08389230ade03ec28c83eb13a216442c689bd064e1c9442a868e84030234035810b020a041c497899d040208cc1f583f11442039c5154201820a08044ff810b125e0344057808d00d614ac189826907d60fc44bd8a2114561b142c0858d0cf509a64b98105021624bc00e8107133a133413784890d9e15bc07d8671104214842788a2304c2060451542618aae2112100c105021624bc046806b020e14f41928201170206f40db836d1412164451083eb09fa08ca100c0af020a041c4ce84cd021624bc068808d12e609bc367806b0ade03ec1008615040a08cc1f583f107ca28845158a230b22163441d836d064e282415b868f05ca4052119c08d015e04140838615040a13cc4ce84cd01a225cc24486cf00d615bc07d831b0a661f8c42983e904660c9a102c31b0a66195434f8b6c840302bc0828107133a1334068808d12e609bc24486cf00d60804082810b125e14f419282051456178c0c085b91446015450442058ade14ac19080fb064a0c4c1f881370a42169433886c50022159488481708403023425580ae830314f419285b70bc50346057808d0a720c8408280d10182030c5168653015e023406880c1020a030c51684cd00d615bc083853d064a179c2a38af30c7e16c430a832709e62db415d86911096215c0c0830117021ad42d285e28303179c068808d015e030c0608105145a16c419382bb099a01ac2b786911096215c083854715e618fc30a8b6d09e614e4190818105fe16fa0c0c5e701a2023405780c30182041451685b1064e0aec266806b0ade1a4442a81070a8e2bcc31f86150d9603ec392818105c208120c0c5390ace2632068c0af011a14e419080d10902194a0abc46906bd0346082810713ba03144d640af80d60344057808d020e27640858929038a168c0de89bb0b16160c2a240ff81ba03941e380b0815f041408380d1135204244bb810b12522764046815701ba014402989c113d603fc1308305055227241848269091202bc035810701a2055c08289a9021624a402889c100a627ac07f89d904c20aa44e4830904d2023415589bb0b1e168c30a820101ca060416c856f0e321c7c42b86f7051617642ab859284c30414083808d01a2055c4d4810b125201444e0805313d603fc30a86cb0402039406e89d905b204244bb8539064203ec146829504d209843a78be310ae1c7435980b10c2e120c32785f913dd0a56244826f18f50a3608380d1021624a4084842712ed0a2e083832506261acc35a861b0b4a273409c81b08403041c08580d1125204144d4808d01ba055c4ec82d9021225dc03583b501f60c6c299865505161a7c2a3863f0c2a1b2c1008269091209bc5f1871d050f1a1405840138026421c1da854084c3042408380d112ee098413389cd139213441844157820a041c06889a9021624a4295853d00a627ac1eb80d1020e04144d4810b1252014c4f5805113820234143861502ae06044ec806b0ade16942dd82b310be168a143c107020a03444d4810b12520a1c4f58051052a2702143c10701a204144d4810b00a624a20abc105020e03444d4810b1252055c02989ea82af19542958313020a041c046848701a2276432c86150d86185c36285a500d614e419081570b7a44bc3298b828303041c06889d9020a26a416c810912ee042c494808d00d615bc29c80fb0a3e14641f583f107ca0eac2d189eb0b2216042c68487137a055c34788550e4a098413789cd131a09a20abc08d0a56041408383130caa1964070c6150b6e1b12068c08d00d615bc08280d112fa02fc185828701c20bfc146818104d212240ab848716e20fa4428871d0166023406880bf020a042c49c897d06160a1c07082d714220b542698a1a82af0234068897d017e0c2c14380e1030209a42448105020e0b6c30a82d71422042c49c806b0ade14ac07d853d08fa168c1f8804106da165c2ca8a3909ae055c40f87e3078628fc2e083d682af042c082893907e214ac189815709b3169486886c489a7004400e890b140111f629e832509f90a1e0858105011a034405f893900d61b4436685a3149a163414343cb8b7219ec362430b8216041404680d1017e24e40e285a300d6041c0de836d0b220a1e0218a3881c3041404680d1017e0ab44be80fb020e0c6c29980e10a2a145c23e84830912291c5228269050e181c30a87250bd219545b785f90d3d0386082808d01a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc481686e5013b15f42ac809c8b771a94134451d8a3a15f22dcc2230ff916461cb85908b6f0d9c1a9430189620c02073c36517de039a2d8c149029e364a2d1c1cb065516662a186b90f360a322c9c44706ad16461b183448b1b111c1aa45898a4614b423645878656440429c846c8b0b140481f4583816a29bc4dc80a28b03088416380808aff09f43294521819e032a28fc6810cc514763f8873c8a370cac28cc2f103e1145e13881f08a2b08241954513a0a2103227ed10d156d13d617c863289e7050c56a813e89e30de401944d98c7a0bea26bc52f03320e2226ac4510926105a269c0b5016e027c0a08143039205c2268c23b11720502266c543035e050c17a85ca898b0cac11e84c489971ae433944c582c20502261c5430b86162433944ab8a0a03ca254c109020e01fa1dcc11b07721cfa251c2f90d8912763ab83d289331a94330448786c60d7a241c7410ed6046c0a28fff1fa9120612381ec88af093c35c90a5028218cc22b86d888fb09140f6442b839606c2213c10d0fe6003c00143f1888a210a1f5c1cd03610fa60a483e5845a04d46838b4c87a307ec68b43cb88a610ac20b43c7854607ba1d5c4db0a6d0db689b8ab686b7117c20b433d89624072197c1fb0b310c9e352866486470a5c1954315895e416a185c2230d4a18e203bc367028e01da184c4bf00250c1e85c90bb09220d6a182c07f217e0212180c7c7081d0bfe0048a7685fb04441e842fb8222283a06ac0d503090bb6088911885af043481542d582061d4a08fc54b023d0aee088800280d3057403441c38aa2070a159c10d16b103a636780e880d706e4035404d800a0132157c567064505b62a687ce82d705b418f816a852b15ac55a428d8ad22af2145c4ff0e150a1e17a89c284d306ac52c403d85de00f2130c495162908ce17d82ec840b126436c4201850612720e2c2ef14e1069e2a8834683031dbc2b0413799c21114584411f832604ba080c00906d60ce207fc1410286056c0ac8a7481f70fe403940e786ca1b92070c4c50a46130a06fc1a70285035605a8a6f0d5a028a068c44d06a903160cf90450b6a2c7c3a440b3849e050a058c24903d902be26f869e811b040413390f880d716ac2eb403d8cde140c3624013820a041c046803d0c2a02bc009806b016612ac05840b3863614cc32a868309aa1a7a058c105020e023401e861501a202bc00980c3021203144b784890216247c367806b0ade14ac07d831301620bf416b899701be02cc4d7868f10a61f8c1f583f1134226ac2c083ca816701ac06886cf011a02bc00980c3018a0414084810712de1224058803d0c2a0b544cd82d7132e037c180810b123e15bc29580fb062602cc3ee86f701aa2684022836d0b1e16544d584d9026d0356059856f020a041c2c685850b2e03544d540df820a041c18d85330996132426389af134226942c283150c061a7a06ac1070216041448f82610baa264c2d28139065d02c60828107011a00f430a80d1015e004c0618109018a25bc244810b123e1b3c035856f0a560c4c058882101aa0db415581bd01be146426584c9135e26842c689ab0baa169418a86c481bf21542b7810501f6041c290868f016626ba06ac1070216041448f80fb01aa14841f583f1134216444d540d5820a041c06f40b181a202340578013018604140848107018a25bc137810b123e1b3c03580fb01aa0db405880df899613244d78597134102c60468107020a02bc00980c501f6034436780c30216247c084896f04de03541b6806b016226bc2c385950a89035615581bd0e4902c6068808d015e004c06181050212041c062896f04de1224085891f0d9e01ac2b780fb055e1a3c3928853038a06f43f189ab06da0fac2c889a0807b034404680af0026030c0828109020e03144b7826f0912042c48f86cf00d615bc07d865d09e60b6c01e89af09960abc347885310aa1f8c39283eb07e206f44d089ab0b220db201ec01305b602bc279865d01a2023406181050212041c062896f04de042c48f86cf00d615bc29c80fb0a7a00f426484c7134226942c6859713560db40e282ab0c8e1c942aa8863133e1ad4359833d0b4e18641bf89a306b2269a01ec06b011a02bc00980c3018a02cc16d84f30cba1a9406881050212041c4b7826f0912042c48f86cf076a0c8407d831b06261e3c29088570e461acc30b861b0c32266c4d380d50d0a02c4044803c81ab0414084810712de042c48f83b50a7214ac2378089050d02ce083810b020a247c1f583f1134216344d5403d84aa2c0c06a4013815e041404680130182042c4978043015e023400980c1020a041c035803d0a8e2bcc31f861509e6042c49784cd01a225cc13784890d9e288405980e7020a042c49780fb14560fc433b40b3820a042c213892e802702bc0468107076a042c491897300260414083808d00d600f42a38af30c7e1854057899d09ea042c49185e701a225cc13784890d9e15bc07d80b301be276c0708307037a26dc2c8858f13a2192419340e1820e03ec4b9810b124604144ce80df13b60b9c07f83eb046617fc4e840df87e203fa059c08d00d600f457980af0952128c0758d2c807b034404680af12e609bc24486cf00d6042c07d81070402030449180b313b60fc401e89b701be03fc26584c9064e165c4e840df820e02bc04682010182) (ReplayFast.packedGroup 6 0x22fc135887703b207440ea88ab05ce15cc44d80f112de0ecc155850f121217241728cb7031515ce45f810f01fa0b8c0c5c18b03410b9e135887703b2240c03c88bf04db16942d485ab121223cc1fc850d07ad062e48186d1116604343b081e50eb60b9c44482b70e9e062c132826d009615bc2b988c9120a239c48385fb0f790b9e459810d01b213ac27689070aee0ae40c5426b80f222fc028826b11350aae122813a84d701e445f8311038f03dc287805511e501e61888001034606940e681cb0392071c48188b30da225d407b889b00f2242436386c50546235c16c82ab03e209241354079862225d40e381cb10ee072445581cd12061b4407b889b116600040be88d7055601e40f741c19d623acc3538eac80f30b9c0e08079110109ae43b88ab02060004086810f04d62324109887301ba376a135c1b3021a044413290de80f3010403c8888803b00040868111021e007413581c102a20ac415587511192235c3b981e712ef08bc4674975839621dc0e3852311660c6406c8041111125ce086810f034606941e28eac92df0c4407b496d816a0292288c8f30a4a043c288896b0a16242447e896d07820d84790496d8c2e186430f8905209a233a4b3c56b12c20ecc2e5479b80020a7414b83b514be1e6c3fe4961940621b24afc40500e5257614e82a30d85255e0d1813e92ab0bc40e6832a92a71ecc39b90a4899715a4265495186d229f21fdc3fb0691253e1cf83928cbf12bc32f43fb86960fec20c48ef844629ba458c349068e122c45846eb821e1baa16ac21f1fd107060e082d48d1f1bb43474069863e01a21f1c00f11dd01ae1f1806a9253025c4948fd48bf3221483d81a9034605d42fc494b8326152c42ec12f10ba04aa4a4c1a506551e8e3d18674927b075c452493b873e0e3a337c56d0cdd24e636b87a8925f151c86847d782221f5a463c36b029e231a492c925012924a60f980ad01052496056808092471c3c3e1841092271db4411490da17214b406c47d182221f42206c445081904de1b2813692171e9c3d587690a271bc45d14065888a0192206c00f13050196289840d0f861f2c7ed876d1a2e07cc0ef8064920319742d74513888a144c81848df8ace3aaa2c6d09120be1634198886885db12c417647d98ed2211c0f187d90cc51d1e223874691ab0efc54a48b9877e183243cc10f021a3aaa439c10f021a3872430c4b10729217e25887cb0f7e32ac1ca485d83e6051456f485984e6094a42bc037006607540b440ef8456112407746eb8dd6411242ac229208903be25780ef0f061042429c19315fd21162a0905f1089214625e8012908b20042588844909703740664845887e42241b048418846416a184c3130a660c6c15283088a3b13a409741198a3a0462322cb570c8920fe28486c48fbb08ac3ee483d88be11a4706483781ba20dc373478981ba1e2437347338e6618c241dc00d210d20de3898098906340bc41780ee905306445674807910a201a411c28f169520861db86c8903f00343454817896a0e4a403c82920f6057446f8141025a071c1788a7b0655019603281349007044482a8802900b0bbc3634803844e0bf459e81348c17184c30587ed84fa1cd23f1c10f15810cde89b900d17660cda3eecdd7044e390a3ecc67f0fb11f6e81286108fb307cc30947d7844e2b6a3eac4690c6d1f4e28783d68afb0e940c4857c8fa3089c56e417981ba0f140bc47cf833e28ca2ecc5d90b32142423747c1873a1f023e3cf9d0a8e3e7a3e0d137201a2ecc37247a389be12f232bc65716951a5e23283cf06c119ce2a186b9098619cc1e783cd0d2e14da262c1a309891e867a585471e9d13160d484c48f3708d419547958e9a04d23c8c6050ce91e3e16686748f0f0e743c34179833e05e23bdc3c50ef502767fc86e50ffe40b404e417982f228ca3c4c72901991e1e3e0843f06be0d841b183b710451e0e82f883085f718f422482fa8efb44dc82f8c4d06711dbe11390448e6718dc17a87328ea712c480447238e4615342a48e8e8e7f07640eb80348e7b173c52044ab8a8612aa398c3c1200116fe2df8ec88e5f10fc3fb45e58a862f1a2edc28d0b32176c2f247258cfe17da391ce630a8e397a300c6010a9a15247e0471f888e2002255c4ab216a08cc33e471d94be177a385c70b0a96151c77947198846210a385ceef0a9e3f02383cfa70a8e3eaa37ac2bb07821efc1c846ef8f7e408236cc7070e811ab636c854b0d591bb62a7854d1c411b6671085491c5100fe01f805a81a32edc06846d58daa3ba42a88f828dab153c2a68ec88d9b0edc53546b39d0e151c74146b18d7219f2356c5511cbd1a4675e85511e791a3e71685511cc51a3679d85511d751a2e1d2906c8d13163483788688d0f075407d468582e62c3a341c11109660a3c3f6467780621c8401b4671835641ea337c6b903561ea2333c1ab0165196e19790370bd1195e066872b0ed5194631e844d04562ee2327c76b03c5192685783528bf317e443c8b0e8c8f0a1457b463f81ba378a316cafd121918ae11381470c53427c08d46158c761582303c49f0f1217da300cf8b0a8e3e222adcfe70ab517a60a485e88bff050c139813e8bf3059443945e9844e04d22ecc54310b1175e22390710b19170609f814304e605c22dfc5491dc916f63d083528afb15047f28a1d226e)) (q (ReplayFast.packedGroup 6 0x43c0e381c11bb5071e03c8153021a043c0df8ead0002071c28c81b0838f00040e3807902a6043408781bf033a07c44b9824920823ac40e8c7b710122a7a0e3c07902a6043408781bf033a000475981c703e207bc178827103a23ab40d883c52082072c0e487b7210201740318afb1af5074600083b5034a07920e3c1bf00f2054c086810f1bb6071c2b68001076a06940d681f103de09c412c832b0d720b2414c41c780f2054c086810f037e07060ce8ead038221ca0dfc00100f206a40d183b5037e022e1958235011506fe0df820f0001070606e89c4837f07bc00041bd8892248c04c41b39c521a04716418b9c5e1a9c71541298002081c11a812882a700040a98213000105ce860800082a308dc13d80a2815f043408781c0813711c4237848d06b9022e10481e880f300740458001076a07c405789fd00f215b40c2818703de09c429f82c5065607440e9818f0136171435c886d0d4a088c086810f076e04fc758825910f20e541d187b70f6a20ac3828627009a10fc4b68d7a8137044400081ef10da0f5c1ea809b0cea3f64302854481370a1c5864079800202bc4fe81f101160ed40f7827100f20614162832b03a2074c04d81118a0221b204dc0e114ce044436b85c480f30384086810f0ace15ac0bd8079098214bc26f84dd0332026c43681d5119a04fc2bb88de813713042978073022101e6293850109fe105c3fd80790a02149c43681d5119a04fc04d41118982066443640af800207c4179830d05a6022c000810d0222043c40581f103de0bd4120824310e6376c06e888f1126220c45182ad042e02bc32a856d0cea0a4c0c28fd90f0215bc2c785970dee227444a85a90736190a057c10d021e02bc75986591141022e00081f102a20bcc0454151800207bc103820d055e0ed4087832b031a06142a1856d0ad604ac0ed81d702b2026c36284c109ba0664046409b821e0dbc28085030119022e00081f1055e026c188800105ea022c0a884c10a4e140403c415183de08547ec408b8a4614bc04580fd07a622942e240fda1fa172204dc311061a0abc000810f0ada15ac0bd81f103b60bd412080fd098214bc26e8199013503f6087852706de140404dc5e1011b15dc4608f2e811714bc0cc807980e621b2035c15912ad0076000801d00d603f400e8001042601ac0948079076a000414e832b003a01ac10381ed000101ae00e806b00f200041da82f103160cac10382730116235c0b98126811701e403582f1076a000400e818b065609dc48286cf046e054444d820704ea2204464809b02220aa416c808d01161dfc148418b841a054e0be81ee825307a400040fd852e08340f4408b913603f403582f1003a026c03c8001076a0cac12e820704ee09cc46489050116241c0a982a302e604a408f854f0d39054e44d88d7017e040c444415185e203c2071c27b03d9022e0868111056a17ac101401d836601ac0ce807900020ed408680e30356007411a8245048e0cac14b88d701160b240f586c1121223d477d8ded138a0374718408b800201e40d983b501c6007411a832b00d604e44558247048a06ac04d88c904ca03c4000829711ae0a9c0868111113603f416c808b21f21dfc0c582931112195416786c111ea2422045cc3301ba300a00ec0e30366026c035807900020ed40868111119e06f444d82df059a0a5c0b9832b116609740e387790eea1d54871801d11920ac40ff401d84ba0b7c086810f04f609f413c8881120a22ac04586cf02a2054c00e80110aae21dc1c28902837b06cc03c8001076a06f40f481bf03cb083c19541bf841200020dec0010366233c03581ab00f20ed40868297216a26e481c83b3065623f4293850f121202a42f188f30c3e0a0c48186350b4e3be2071c1b300d601e41da81b10b4a038c44d81bd119e06dc19589b920720ecc47e850f121223cc170861f04da1adc37d8862836f000410781b6837b06cc0358079036201ac00080f1207209242878510836f2d1400040e3836601e400083b5021a043c43980dd01c6376c0db823706560a5c46b80bf034222220dbc001021a043c6388c6d0366026c0358079076a233c1668297054605cc19588b304ba071c3b9874f05620ae415b88c9120e222410584ed0d3d06ce0358001053a146204dc09b10ee06f4459817500d5026e035826b120606fc0ba88b280d722fc03581b9036e240c135887680d722fc0d9806b10ee026c47b41c784ba0004088810f045e08c4048808b0c2e23f44408283120a186c484850912b9068616381ee820713b406c409b917e06cc0358877020601e40e3810f0766242404d81a10b4a16a42d6890311e60fdc3e9409b8766242436588d700020ed408887630ec207943bb877f04da0b3417980f101ee0cac04d82490a4a0a9c440874f052609bc13388f5120a0fb446442cd83e20002136c0010222043c187825d01e2022411b8976838f000414e81c683670b9417189090766226a035c1b3117e043c03581a084d701e44af41b380f206cc45f40fb80020ed42b682a30cfa061433d81ef03e20b3413882f5065501ae45f80790002079440a80fb00e61c8447983dd0a6a0ffc20288db11ce240c2d5806b0baa1e4c2aa85710aea22ac482890711660a0432985fb02ee07ba0d9c26d12be240a0c5c0bf055a0a4203cc001021e0c440d9831900f2) (ReplayFast.packedGroup 6 0x3f6c7f3844504522c846704153953e1a9c0ed410d847208240f640fb835e092a07ac0b50f39022e03f808309ce036203cc1ad1291007600e8053896212d47c3401d9cce12bc72d400180a600041e3810d00f20004029801d093e0a8c0f5856d011603ec0c280f5031e10646958bc4811704340458079036e014c2b6801d093e0004151867d076a0be419581a501ea07c40e684f90d8d043e15190c0821b000402982a302e503d6086810f10e612c4753408b8002014c1518517078d01e60db800100a60a8c1da80790352068c045407d85922d1203cc001003a127c029856d054603ec0c281cf027d014e03c80530286000402981f1053a0a5c0f68079076a068c28a40538002043400e80530252127c20d86d700f2091c1228241046a0ed40a9807d0ad6030c19582970df2061203ec10d00a601f4718815300020074094849f08361b5c03c824701ea02c40c583c51146231447d80510a0e0f5c1fc887e818715ac52f85c480fb007425a81530002043400e80530252127c20d8079048a090411a8223087e03d41da8ded01ba02643888727027e01f41428297057e031c195888d03aa0104433407d8002007424f810d00a604a420c80f503de224c061807d1105054e03c8001048208d41da81a30656054614b820f03dd04a607e8e31095e389207ec4b521cd03d603c800101ea090412280f081eb000403c80f50a1603f40d481a301e202a400083b508fa07c413d832281fb000403c80f50a4e25ac07e810d003a014c05883b3118204a407882ab03ae178a094c3110bc503d607b80f5038d03f64fc850f2072050a07ac241048a03d2058cefb096a38aa046cab3088e3b7a03cc053003a04340878873096a3aca029c053062e01e40a880d90002081c0f6827500fd01e600082070252056c0bb812680a700041da8053011a0a5c14e832b00d601e4350869f042a047a03cc01d093e043c2728078811b0004046820d03dd0236029817b003a127c087869f09ca02c403cc4190275014e0d0805303b201e400081f100d60904880819102a501e600e810f027607640d080530a4e007424f8001083607c42838509039a0c4417882af011a01e407e8d0e80f3043c46085c900f1023629381850ad617841b7808c83b3068402980010426000414e83b5052e0cac035801d093e043c0f6813b039b106c22e845b04b1068600083b5042a153c0bd8297053a0cac0c6812e82f7000410a81ee80a70ed4029818d03220cac000829d02f607bc092854480a70004029829702a708340d082d080a700041da80b100a6159c2a580af02a607344aa832b038f0a740f8415380020ed40c2829d0656075c09540b180020ed4035832b048203fa029c01d093e00041da810f016204ec20d841902a2122c29b805307e60ffc1d7855102560284436817d0392146a03ccf33096a38fa029c15101b2007408780791e6215dc1d1840500a5054600e849f021e2ed409d4079821e12d471e868100f104ee09d8f2d096a38e209dc4af09623912058c01d021e3cd425a8e4080f3222c476804b116d014e44388ae807b159c438401d800201e414b801d101600f402982a30002084c81f8084811b043c04640af8a96166a01ec053000201e4151829d003a0434087813b10e603dc05880e102a200f475681c7015e029c6ed80dd112e054c2d683eb111d071e45188fb14da015c21588c482a3000400e80790546014c05880e1053a03dc09d810d021e3acc4398297050a0ed42b581c7038a07640f281a5065608dc0a841e592ce17220ecc10f021a3ac46ed80dd11460794111825904ee07620f2c00103da224430f861b11321fb444f41c780020ed4086810f014e376c06e80cd0e56212433286a50b86172c0e6832b0472071c0f640b1800201e4029813b05460a140f2801c814f1b742318249016201ec05341e5876e04340878873207e038426084170a5e0e541e987bb08c21ca44258dda83b71994423880c838f09f4319413b80a6000403c829d01ee04ec0008079003a00f40e281c18356091c0a1413b80f205f409d415182a207b209dc079027615ac3cd85c48277014c000807905460a7414b801d076a050c11a84c1027e0cac0cc81da822314b42604053800201e4151829d052e00741da810d0a461404281850509fe079408881ed00a6232c1348abb038e08d419581a3038204ec4b088c08277379c77c844d1db5014e03c801d0a02140c28284ff03ca1494293800105460a7414b8285076a21cc09d81ff0656069402941ff80f2007428085030a0a07940008873022207b41118285021a043c11b823904ee376c75881d9977e03744518619113d04ee0ff88cd10d90446000807903ce082403c801d0a02140c28284ff03ca149400082a3053a0a5c14283b50656044409d81a50346014c439413b827607fc0ec886c83ff043408785c911823ab2088c5050392075408841e58002084c000829d052e0ed40f68177024e09cc19581c903b7075443641c7848e18e20e0c89911e2015c45e4053821a043c7568001033a06c418f81cd039607046ed815300a623ec05780b1049218d410b865280a704340878ead0792014c752887f0d9202ba0a9c8a302a6225a0e0c0dd2106228c0a9c5a7113901e603c8153035a069400083b503de07c413881e4837f07c45a381ee82a706fc03c8153021a))) (q (q (ReplayFast.packedGroup 6 0xe6c1a6801101f232fc20b84a9083a10d40f98cbb01da01da090c105021204841cd801106820d3406985390a7a0d5405e87ab028e1bc47eb826d090a0e0431685f4890b042c082895900a228d2136c539069a14ac07c846b06aa1eac3788fd7033a0e6c008853d0c5a0e0424e826c873703e41a6869d020a0424090846f073600343168be08737034c27d85eb001a18b4652434181f20d3429c852b020a0424204868a81f316b406940e981a613ec61c8cad14e6330a072c6a10265034e069849f0a5604142998109097a0d0405240d381f2022408581050212004c1428c41090a327c051824f014a088c66f843f0d8e1e2c66684b110021f0c3e2882b0e4e1ee406580cd01a603943698cd903560e341db838f0736010c31280e912391b4e1e288608d8f042408280f9090a327c052843f188214ac29e8cc907a60f04363806317be221463b800b054d121607c8c410a56041429e81090262121466483d307821b1c0318bdf01460294111843f0bd51b1e0858105020e249c49a80c112c91b06258826a8d6f079c25446a19fb60b8a03bcd0517da32c467580771915189e3d3882f169917d647f8c888b87416416245a79fce0ac22c7c00f02350d0621f80f90f161cc4664426b8c4e104207cc0f90b4e2214135878b0a5614cc1a080130982004c24f852b0a7a0f4c2e1858f07d5170e2b6831b064a06ac14a90d1030a162c0cd434184d61e2c0848105014a118c05182230b4e14ac29e828516961dac8068341093e07141e982690b1e0e521a0c0f904d61e2c0ee85390a7a12b41a0837e81f303e4135878b020a04242d380a3049e029421f822317ca1a8468985f50a5614f41428013093e0f4c2e182bb04d220cc5c945f58bea2d2a350c0090c5a33922d3c26b03ba0c8408283130212169c052441385562b5a07cc0f904d604140838109082519662958533098109f62b6817d03562f3207cc26b0cb21e2c29c810b0a7a04241bf803304d61e2c32c827d0026106c21f828506aa1e9c3b48105021203e405146598c5a09aa1a0c01306360c4c15290d106821062316c107021210cc04045fb87821fdc7fe838e8bab10cc36e45a78146118c129426b83ba0c8418d85d504d61a843168659195a12a42fd82210b4e2fa46568321064a0c2483c8d211a322abc0b7814d02560f6c0c98d1c8b4f042c0828109014602940188223087e169a357c007028e2ba22fdc321063612a42fd8551044119660828109049e028a135c26b03ba1962350c5d5069a1a72135c5d5069a1a7429e85390baa0d341bf852b0642042c0828533064a042405180a5049e18bc35785430a9e151c0b490fd007209f425e801302fa0f4c2e3826b0d411abe0ee86188d4333ac5f08cf5194a33c40a683da8d3b14e4295810502121a2e23580a48cb30c0c18445d58baa18b60838109010212a420e81f3020a042405180a5044610fc541462780061f2a2eac105021234042ea86098446028a2eac1dd020e04242ea85fb010212a43048619a1a20c222fdc5390a6610f445445d58baa34a40828107021212a4052808103e610fc21d8fd51a4a1d944158b4d1a3117d6155876a861314ac18445eb821604240188033028a0d8c05e45ad820a04242d645e1874604022eac105021211a405245a98f720b7a13ec5a904fa33922e1c3ff1a1916b612480a28b5718f436945a984fa33ac1b48be08b4f0c840858325021205140b78aa30179168e5a68597905e0b122c7c3c1078a34322bec35300061eaa2b1c563221115de2b29108871b042c0828947071915d61e083528827029420980808ae714ac299817710a1000600090948ae300044a843ef80020fba1f8c00107e1155e00087e88aab000438c4541800220c2294c0011075146e0008844862b000418a45198002207a28bc0011081145600087ee8a23000441b44f98002410a276c0010d151396000857c891f0004316433d80020cf2180c001060111be0008838886f000440c435180020d42215c001158110160008a6487ff000457343f78002416a1f6c001157d0fae000900e87b7000429443b58002210a1c2c00107b50dbe00086ae8647000460a42f98002273a173c001167d0b8e00086de85c3000436d42df80021b8a16cc0010dcd0b3600087f2858b000481742b98002287215bc0011fc90ad600085408563000484942ab8002421a001c00100050a9e0008aac8533000483e428780024172141c0010f1109b6085810504d909de000912084df0004836426b84de09f4192853d21fa0cb429c838104d609dc3d883c91a0909f65458bed06ce341213bc53d065a14e41c08a8b0b9e1ec456185ad16c109be29e852b07b20cb429c8381021604146868bf506ce09b6505826d1286015c498426d821604143d7426b8a7a14ac1ec832d0a720e045f88d091a7a0d9c1e487b084cf127c142801284cb10dc21c85368203000480340ed820203b42fa425d850208e60e7816e840b295c102857f220508c682f8868845f056c0a0420d8a0e11ba105c49515a1081e21d854d0c21080e05a817083ff091c0ed41e58d3a1a8c25b84e50831076e0a081c9028507661bc8034839b123c2bf40f385e602a407941c785921a7a0dbc1ad1f3612d473441ad896212bc73a41a58a9604aa0d0c2f10b45063e1748258831706340b1812a82f70bcc42c41739056) (ReplayFast.packedGroup 6 0x11402880dd189101160068044813b07cc17e40418082098a025c0dd018e099c07c4045873e02fc137404182160414083804513420104499404582160414083804b008a247a011c023034a0e7c006832106360c94189831d050631a462984af01390a0e0288283066234b2141c05109620a0a18ec52b0a66130420c841d06390cc625a8282863b003413740c1888e09aa011c1a5018206c46248cfd096a008a184c44904d5098e0858105020e28144ca8043125906c600588ff18f906961428659002505fe63987b4822f003421540f981ba2ce416f40c18a560c6c2998313054a1304009409d8b520e4a028c09d072e005c0288c23018215341a580f9002e03040288c23086215ca07cc01701820144611854d013a0e5c1d18c1b0ace1684301801701f2030600b80c1013903e60288c230a9a02741cb834a813b005c04e8c0f01f2005c6158117053103e600b8051184603e46048167842e0f1a07cc1670026005c04e8c0f0a5614cc37a80f90979059e00b809d181e14ac29e83d30a662ffc37a816701f212f40be838c81f303e400b809d181e306c0288c231616237421f8ba7181a0cc428c4167802e0144611849f02cd027600b80511846027424f8bff02cf12c40758c12813b03e41c987b70f6a202404e90d102cd027600b8c1b00a2308c190831b064a0c4c2a7854d1832300460681890139059e00b8c2b0a5614f418990ab183e0f5c362817f078a059c613417f8a5614cc2a2836108be12ec009817f0719059e08581050d4e290c54f40f9802e03e46158101022f005c25a8bfe81f3005c0288c230a8e03e41c883c520f2307a07cc01701f2300408b8c0d001e014461186930a8e159c29e85330f6a40b47fc8ab7083a184c0f9811d030e0eb42d041178ace005c028847b184503e600b805110a6308a076c3c505f103a6005842a81cb1d0c166405180a202fc00b80e501a63032072c051017e005c3168c1306022ffa028c051002e042c084800d000a30345e880670782303a05fc41d1151014605f81131152107402885e7002e14e4190810b06360c94189810911fe3024072800d000a30345e888d1086615440338c051826303c2c38065184e03a44a9830881d3005c602852b021614f41928313183e06c41ec819f1289039600b80bf11fe302445484a9083a07cc0728c0d08660aac609876b03c60aec14287cb18be004a072c0bf1152107425481f3002e13b4294826f1836209c1cb87250079034e1cf826e817f005c5ff84a91152179c190831b1802002c11081f30a5614cc05f811b0e8240345838c2b0546004c24f84bd071e10cc060c39f181902fe00b8c01021604240a2803117a2053c60b4051820e0424028808080ef002c3cb4051883a005c0318bd10a56042c29e810900a2019c2198c0f07a60f0400b8c130a56041c2998bff097a12c4180803b13d5014600b84a9083a018c5e881f302160424606800d073e0cec3cf805107c605140184051802e300447f82bb181100e61b182628047005c6248283181900860c981a480373f6c1584019854607c200bc0d300320a8c009801b093e005c03b83630a56041429e85330212029425e831d087e1e2c0168be517c20e7c2fd401f8292045a00cc1050212029421f81050212028c1118019002e01dc1b180d30216042400f8135028a00e447f8bd902922fb200fc0170e9a424482f801b17aa2fec5398be90f161fdc5f2401b80ee0d8c2564019802e01dc1b180d309f612b45ed401781a613ec00b801f1872006465688a9083a0c0200cc07701a613ec3c5862d19520d9c6524017802201dc06984fb0642042c19281090032005c00d80511231007e069801f004600840a388ff1861008e03b878b18960da462a4021803e034c628810502120294051843f044604d43a6905f0042127c00982a3095e31a2010c41118a1007e00f878b004204140848340804301dc069852b021604140838533021200840118915122e030405f891d11c2246a00fc07701a614ac0858105020e14cc08480f9003e00840118915122e030405f891d12360a8c25f80e511fe320a072c07701a60d9c076401f8022034c27d8321064a007c028c8ff02cd007e069852b02160414083853301d201dc0828109003e25e402880e481f301dc0a3832501a613ec19080110226059c295810b020a041c29980f9003e03a6490892b017e030449f80e9128103e6069852b020a041c299810912e225e405f80c112fe2604074c2a3098101de06984fb01f223fc03b80e9195209b46418063028e009a090c147000e0002013c0270dfa0b82074c0f900c60014082810901a6028c11180a5087e1e2c1c088ff09f611bc1cd8cad05b209ac82c849f024203a21cdc147073511be084810501a6029421f878b191209ac24f84b300260a8c64c439b8e8a04d21c0c0f901a623fc27d8105021230e40028c3100c6051c051802704461c043ca434181460aac111879482430a8c00940f980ee03e406984fb02160414084812119522f9405182230062051400041218212041406980a30f1614ac29984bd0d6e004a07cc0f90242002c5ec426d8016320a090c0d309f60c840858325021205a401840f991fe034a076c8ff0c5a31f203bc1050212182406984fb0736048447f8c6f000e01dc21f846e80ef048406984fb068232b43168ca511fe)) (q (ReplayFast.packedGroup 6 0x2fc104823703d91d8e1ba845106bd17660a08143028a06742ec4435889210d2303caeb1ac9017e13f805e8bff12c425a8f5e8bb30fb453c83da8a13050c2ff85c106220952261c377153911d621f8aea84c7150c303840e837b08a423a417781ba06f204dc35d06c21234261809b04c605dc2ec44c38a4e142427f84c30bb11d8600d876e8eb712c427c47559d8e152c7b947518df60acc3a046978a861a5a23ac47516491d3e0d480be80ef062403b46978d2e1ae43d1828c8e8b154403d821921760d22395c14d0e3514ce21985328e4b07ec37d4719833e1dea0c0c369029a1f9c0c047058a0e2392380c24f0155041e08381ee8df7053c371c007023503662a880d8871b11dc1c643258df61b8a190c32106490236044808c8df702243ee46f9839e44a20d8c37703610b0e21d82c28b3b159c2ce40c38346030a103c217040d13f600784fc8deb18dc284863287570eac0d345c39c9a089c71d44c782e205ac139814285ef0bdc17880a28217141c28485ca80e7170c20840718066031c248807300e20754085438d898e0e32373cdb71b6a173c6d946e39b8a08a46eb46df883a0ed236dc50910091b1e33d85030ce90eb6296853507591ade5cb82b484c307b420b82610c6d044627f811108e51ac625883fe847b093411e80be8d3b150c1a5469386c60f6a0b1c163024d0c6e1b4831a8757159c01083ab0b391a2e1cf82f88cfb15444014673816a00ca027c7051ff2013c19d80cf15c901360c483a3009919660a181688c971b2c885462d83ae05a2081c2cf020518963658cce85cb1b2c17284f70ebd11be0fd846e8c330914895446d8a4e14d42364613829218a2308c19f07d917ce218841884bb087c57f82d504ba1842237c46f0be50bbe31b863305de20fa304c41b0832116421680c68c0715441098107820e07b22e9c54d05fd132e33f90590ed215a435c84cb0cea127c142882d081d15e62e983990af10ce61b28339163108361af820d06b90f3e05a80a286270f3c18941b195d606c41ae453b878209b221ec4e7087910d606e8b4d01321c5c41940eb8a9e087c21a80eb0c260214167880a88fb11142ab422f845e084c23e81ef03da0c14035853a88fb084c23e45fd896a0fba2fdc4ff098117d60d787a905ea050a2f7c365063517ae12790a48417082c32540d18c7a113411580d08b5b0e7424e45ab86ca33822d0c3c507d908be11a822e8b3f14d4876425ba122403412d41bd845606f2175c0db087e02aa0ffc10d0902091c0ff81f105d6050a2c5c45f00a1161e38987691251041e174812f025a09cc083451f858a211c28f4039883a00e2161c54d0c2607bc16180848b0b18f484b82b08b030f141cf8390844309c4129830d0441079e0f38bcc8ae712d4080453f905204b409781cf017d14f61148bba804b018c012453986ba0d7c1f9810889d7020c138852881b31e34275812f058e036229bc24f016640e4055453389a6105a1bfc0b506fd13ee3a0858e89a7134c041808114f613ea201ce5b0aa238921bfc0370062100c1bf452b816a106420b80830102117416384e1044209e408545298b02020a27dc2c704410dae1b584fa8a330dac0a7858f0e76158227dc2290b5513b62318636867310fc7f68338898b165433a44bf86320c7c11044bb873a123a256c3bf0635012e231804b0db912a62308050893b0f0417c4485834602fa237c7e1057111ae1cb810086b710cc1ad4425a0960202200c1ab12721ff2028c05108350fee2a181e70f21029e05080a687c709140a142c38586040a15ec2bd05d210921ecc29f0cfa0bd40f843d386ee0d721e6c2a1017d0eae0eb88b4873707bc129438d881613bc22743819d2e374c1168e3e85d70af417580be81cf0e7c0734367895e040208cc00b03120e8c2e78118868f1da482c884703c6103c2f786628683169c670432ba0c60b12192cd9906ca366a190c36906d63cda18ec50b08d50c6e2d3835286270f3406340f381e603da17fc43300250b2e05a807f0596022a16cc0dd215107461e281d107290afe0af8161017d0a362b486b08363141c1a383f303610a0e20b858508350a0618b8279011509b625783ea84cf0d9419a42658782229a009c013082d098e1fa84010519070e0a682fe8027004c1fd41a18026068203cc01300f106c600988b0834b004c1324197802613120bbc0130ce503fe00980fe823b004c0cb410b8026281a084c0130385041e00982be8057004c01541058026167a07cc0130a7d031e0098536817f004c19540678d7201567ec81ee80a3004c1b08501161a105c26a83aa8097093c0a08637050217f424a8652808b12bc0f04043849207c2020c3c1072100ee0a28024804715241a440178b4e164a009c42b002e23fc00985510c5a186200bc00b0026014400b85390a56042c084800517b218b40338c8908da09b4223802300a2037461840238216041408389370076269a009c5330a7a0eb402880451892037402081870026008c1e381f303620b8481688ff023a31f2009c0bf008605dc0094043808a331c6248051017e042c06e8105008624cc08389a100760aec3df849f071e01540ba8a0c808701440228023017e312406e856d074633c40c98c7d00160b8c840804b0086016402d819d076e0f1467a85c70b164342025c05105b21ca402540bf8082) (q (ReplayFast.packedGroup 6 0x64719844b1c8224bc1dc444b884607ec569844b104d138e27182779cba09dc71044e38f9200642b6883509c6139400781490b1d13962728e4e89c71f2400c856d106a0524007892f0b1e05240078e530846182c27181c31b8e0d8c2d68d66906b39341148835125e3a0c1ce82b1058a0ae4824882b20b23fe414286e518521eb241ace8710ae108c41a48579c9a0f4474347c99c4e006470f87c91c5a21461d290d08f9308a41b5860b0f06358c6e18759887e29ba0e5c1cb1c5e390c7328e7f1d12003c0a480191caa12a43ac8dd68397072c72e8e211c6a09de0a480190f92391a0e5c1cb07ca09dc424ce3b0773139471e427780320ee486882770f1739dc3e88e4a84ef12a442487d10f1609da424ce4d1b8e052411680748fa308a400d43e5a1a20e942a941cb909224bc0e58e3b1c7239042548dc5003238cc1928b8d0eca20ac4288b4c839724bc424800f039600641dcc00f07ca08a40fd83b9029239dc25487d11b9d0f967268e4b029212a46e383e510a310fc02841cb9d0e39f40a484a91baa072c0f981ed0eb2394a424c5651c3a3894713854509520e946e18e2d045a18f4006805105c610fc4fd483588961daa3c3c4230f0d1f063e082b48f9308a403a477d8a9206ac0d886b30a6f04fc06184c6815302d4165807f0106411c0c240a3814626e4054450f8d9211a4055850f0a6d14e629c81a68eeb001c21544f5847a02fc27a814289f7108c00781fb0efa13ea39cc145027e05040ce82230e711cee10f816d005e1dd22fbc3510d020e5c5a785f68ddb051401046738aa210ec12e46038c064302033c2a300cd02f6223822701790b1e2a680b508760d2c4c78083058e43ca336c147059a01d43a1822316821bea13ac1fb04e919ae41a8ce08c730ddc2f746238aa2242c311462b888a0da441a8b128c471544032803919c1075633981d51661182e224822d0f0517be3398b310b5a07560ea827302d116b653783cf08ce03da271c7c909c63f4a2c7c6a11ff5012e36e824f0096106c31c85450a0619b481f4547816a29bc21984ea84a725b405a8a6f05e6094a282c50512d914ae219852a8a533f4c39d858e88bf07c42a6843103fe106430584ff09be19aa207c45f08b211442a68431106e20b406341078426041a1a9c19310b909d6003862a806f07b40f782e904b209cc13a803684cf211421f84471b86099c1a08a6f1ac50d061588fe706d215d2133cdc305623f6c2f38223047e093c1248e1d026a2eec0a28d63016a2cc42948363083a099c18a8e3084cf099c71082b11fce12b41a9834106aa38ac1db8e2f087e41e41c5c5490c45099e15a9137058a4164211840f04ce0e2c2f743a5874a388c2a38e290b5a1bb2189c0c706260de41ae43a58a8e38a437683a506fb0034191437b86fa0dea422cba50569210e21f8419093e1cc2420c14d087e118c22f8dc31c46089c1b480bc892b1ae43d984950c1120fe7228dc50546010a41ccaa704d51b3e1cf8daa8c8b089c41c41f78d9e07ec0fb86449077141c0634839a10a04d239bc4af096a392a318c0f30149182631887370c7106961fc81a48927319c0d340ab88d202aa1b9c28f03c509ee2198329068a0ddc41c843308b211841a2837306b2182413d80c686eb0dd42498344907310a41ba83448a03105421984dd0a02441220ac433082920c6219883084f7138413d48378a9a182c26f85f290630ddc1f983450c1e00b22e8d0fd0ba2296a416c37306910fce1b9834507e62d9a36dcbc70db62eaa290c52101090dee1bd80c6903f37d406e8e48903312dc5da43a7874e0dec1b84721854607c40f78fd904461c8240ac34b072e0d9a406c55105fd202e1118018900b152417f4105818e041422e841a8f131efc3c447fb86ee2dcc03d88568fe7111c39847ef86ee05b213dc08504f602023f6c00b000a35fa183c14d0abd09ee13d830682b305640ad80be8fd3161461485a28fbb07247e7429f8a860a7c0f881ef05ea0fec7ec47d5888a1fda3e9c19b03091f1e475895d03e11f162a185c5165e1ef628686c282c706340b14779852e1de23dac297017d1ec61b283408d0b1134565422f845e41ec109868521811e7e1b2879f05691ebe116844d0c4f189c58c47a38e9a1e7e84885748f2f1e5c598479b816a0c7a225d13720be3134225479786ba1a1c3394795887e168a3c8c24903c91036211840c80db00cc01b806d02d1006e00d86788f0727843c18b4c8e431a942cb470b82920002383c3c10af9120e0fd82ab090503de05a8673006e07540b4830f01ed18a683d815d0282088c166876d1faa07cc0ba8b0e887b02d4254831f810601fc249843c858703743f2425384a60c7c33b41e58fd608043ea41cb829208b43144031806e00c40e5872080fb01f40f24217842e0b0a359c6d7121e0d82300c3c10c190b660cf82d90edd0dfe1e5837e882707ec20942778c020e7c385800f0f221f1c13b826f00060d8c20e87bf06ba0edc1c7849f08321c1c25886b28f2318041cf87908f27036c1e747918e16180400783c1080a09bc00187910f7e1c1c205838e8f2310147f7826e866b0e7415a913706691e2e00782df00061ee43c4c79f20251dee15f813e81c709d40714779830a03e40f74777853a043405f46238a9a166429a89528b2f18f42cb86228eeb10ec041477382a2) (ReplayFast.packedGroup 6 0x215c0a48ff3095e0b1482c882b07720fa420683d1055239c2206ce531b8e16141fdc36303a90ee61dc83d121ee11d46ba43b99ace18e46e34181859a1db442b814907020b1482c82b11fb6060429e8e530b0a0d8c21343819cae0f4474e416d87720e041fd84af02da0d8c2068149059a0ae416286f10fbe416409a85610c3a43da206c16d06c635bc73582c70bae373a1fdce571cea3a2c0b982b0877315340d883811ade1f446b343818702153421d88148703001c72b83fb1d150b961b1816c852306f407b840901c206cc068821705ca0a441dc82cd095e0ac4378882b07d2103416686f11fe60ac441582b90fbe102403a894d0446067418e8dcf1baa372c814863d0c1a111445c85cd0c420edc1c086a50b910c761e78a6f03aa123418e440d858a41640a4844b1cd50fa60b58d6b1aea0dac6b784450292103488843b99af23a7473a8e8b088a052433583e906c637640eac1d50a150a460088147000e05ac1488e9d1cea18ac74542e5836603440de80f708120384172821707720b3425782c50e864164209845d86ee109a209c16b1aea35bc31e81490016046c105ca8703e6082a1dccd791d3a3a2c5758377087e17bc1f48dd885cb0b940d94291859a12bc09087430446104c08d427786ce2d4c18a40f7836603442948291077214040c082b11fb603dc33c82cd0eda39345928e8681ef088c11482771c9a394c6b381490b0a151c1e7836308ba03da0c0c12104520ac472681811c9114062808277024220c46b78d671aea196c6ab450184f611842809116852306cc06881bd0a52114c73b8e7d059a05242c286f11fe60d8c6e682911cd204d41b482231ada142e1e78a6f0a1603da148c5ef0521114e2bc83878866427420b811108a61174260852f0c1e13841a2898f070d15e613d8433213a183c20b8459098114a606881bd036614a43c585d301a114a629481d31cee39a40a482b100ea06041168d6d058e3732294c54d06da06c414843b99cfa0ee4725429185ca35b20d9c1bd01a20cb471885291c4e06cc70f82290522358c1548e2303622bac3ca868e855311140b987c321ed0a46114840e8367389c10b8e2d058a1fd40ee84af219e426c3f8863d186630bc8898e290366147c68a85790cbe17c415486a90d56107c2108785052114a60de80d11c4a389c2948e1f045216b471685a3087e0ca22d6c5d31c4914a67138e3103a638b431e82c50fea444c0d98d150be207cc20e81ed082e088c3ca44318a9229a20e9c431174e17cc41b85fa837b03440e981bd1d1205240aa85c71d2114660a484e5901601d20dec1d301a20c0c29485ad0a32052427281bd0c17393c2e3c2cd0e8629522d6c0190546088c0f781f30036163e03b8e828a53055406845199c9a0ee474344e59d0e1f4472944c99ade0b961668743028e001c0908b430235074e0688e2f1c4e074c71282e51c4e05541588fdb10a238b42208e1f05f614f46e186391ac511062b68720881f053403a41d39c4e38bc0e982e59c4605547148c2f05620b347f38fdb0eda15b44288e2d0e42387c1148fd51ff612743fb82991fae165c0fc81f5029613241cc844105c9074e71381d31c5d0db62078ba683a7074c1b690d081a3034408b8e651cce388471a84e51cba0b1482c8519057240b40a482c520b21f7c21383630b0a157c73181490a5239842528a551cbd14a62e7911d1cbd14662258e5889cb045c7328e351c42396c2728e591cb613f61588fe709f70a6424f872f0835139672e8149059a1bc47f984a91b91112e22290f6884f0f941af441383e607a4142832b081b186c30f8a8710de2a021fdc6a10a790f9621f90f6874b1f0471e436d874a01443ca8e2c86d719e46b7433983e602a2179ce8f1ba20cbc7274277845208b46e341d3845a12a46e1413795921d22068c0d1044604dc72e8e21003638d209bc0d1026e38bc7218e890292070e1118074826f09dc06881c303a60bcc7208e3b08460ce4719844b026e38da19cc423054607bc0f98ad3073e0db441342f38386074c179800f04461c2a179c00f1d0e108c1f2856d04460a8c0f781f3073e2adc27e8799030e3f6c5de818483a7088c49781d3109215b41798149001e0002179c83506d639aa0e9c1d321a1070e70e8e2708262144716860b1b86108c0e18d6304461e0c21f896d06c20bcc7f5427781a2088c13b8e2f1c8639fc744800f0292184c09a81f30e9a0f1c848913704ae0ce42548e7284ef0344213827683a715b415181ef03e609c430281e707f608440f582f500f202fc24f818503a6061c2e38bb1076e1d04806893a84ef3894713822310a238b41cf85a3226a04020e5d0d105460a7c0df40d181a238bc2138e6481a3072c13b8e1d1c6a38dc0078e3b06ca034471c840d097639044978e3c81a338dc71a8e3b06ca003c00c8e33097638f44978e410c7a07ec29480d10a3205146e2837f1ac90dae22282b1058a10dc415905906d63932271c1451661104e7108e270f62388a1b5c2290c8e1eb213bc277084e0daa1f2ce87082639321b5ce271c460f944978e2d0f5e370c00c8e1f04520dac31387591ac5104e1148412877307ec11482fc8397072c1dc8e2f1c86399474480191caa138c74d892f1d220e7415882b91fb63fe42f48ccb0dca375c6bb83630b59138e0a484fa8773138c71d8e1d1c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f6c8168a5502921c6c746410d850e055400d80c51c4e3a1c72681fb0219048614380d102aa004c00d80c50242060c0a481b305220ae4162902d0ed2295417941b381a20a1c009801b018a0554090818303662bac1bb843f08ca0d741eb86df07e506ce15c902d05623f6c0a481b3037b295474787251ae106ce728872b1acd060e0aa81211c3e0ac47ed80911ac606f45dd8291036504867138e871c9a07ec17e82230b8607946e740c58036004c14380d10a9a048418190ab2226060c10b81490c1608cc16380c4846715340a482c520b20ae481682b10fce3f6c11984af062a43dc20e843f0fb204d411181df0c6e1bec31d8d711ae6173c2ae42338eea35e210bc4091c4638c40948e2b062a0404256841d072e0d0a0c1ce6b1d163a140b5c3bf04d9048614380d10a9a151400d8013081206c40b5856d2156444c0708183037a05241588fdb0fce0e040908315095e107441685dd150a082c2f48dd30b9e3742105ce4f0b9e39420dece1f1ac638ac714814d0d2601d40ab81b3844e370a0c1ce271ade3a2c742800700cf12bc1ff401b80260a1c19680d100ce104c00d818305620ae47ed902d037a06cc0a48135044607b40f981f78016046a0eac4af0fe506f6735853b1d15060e00d85452156060c0ea81bd037107567358e8b1d0a1d1c6e741bd829203120dcce2304ce38b200dc32d02aa4344151801903de088c0f9810d003606ce71182670d1d04362c78e26818b0ac416280750fce416411180c5062a43dc20e843f06920ff431b40c59cea37642068e9880cf0a1c033801301232bac1bb843f06ba0edc17c83b5072e10741a2406781a2004c143816b00ce024426482170a320ac47ed866d1af20dac2578223021a07c41e887a48123389c7118267042e38b2033c40900ce132406280e1042e0ac41628fdb20b21e440a4810d0cda35e46ab836b095e088c2088455012208cc50040c58a321322033c4091c4e358c0a684e5025238c410b90cf00ea426c111810d03e2115414283268027034430b801300ce03147128c4f1cee39a4725814905620ae44a680751fce1bfc3f3902d05ba088c11382251b9a06cc6b68a6f087e2b140ea41b38292001c1b486fb00520c1c2b08489037207da062c06700260a1c06880c5036611d40de8355041639aa0dec6dd08c610b4214841b0a021302072ce491ce203946b541b3850e06cc219909d093e12e425b837b08d60d120d9c28701a20314033801302aa06cc2ea81bd041610cc20b843f05620b147f3876916260aa2105ce491ce2196c6e541b39c4e387c7118e291ac621042258417092a38aa062c5d3050d019e009828701a2019c0d98e771c96031473e865b03f637342348aeb0d5e35b2062c54d03621dd46b6406786b63892009c28701a21234033820b002639dc73e8e69029203147409113058a01d473c884704461a0408681f10f4a0a1424c40c582aa0312009c0d1050e0b9419484eb0292004c2e38e6d07820ac403a8fe704460cbc1ab43a7833e2532009c549074e004c2168429018e116c3fc85018a061822275ce6b06ab0ac47f38433213a105c21f845b06aa13041b1860f06890ca614384c90292444c2e3866d1ae10b96068828702aa15b400c80f70c5e0ca2105c54d0ba639dc8898e79041642ac73d420b9cd2052417283bf0b79019e0688287091a085c2c58e771cfa05240338e81219e01d484d8223021a07c433681ed08aa0a146b687fb0d4a152433086811cf1019e0aa820b1cf615a4033420b82aa39e41058e76891b38942c584759c4611be2198843082d112e1df8610872b16a41ca443b8556193a20ac2991c45008e4748395083a1edc2ad80228307060c0214413842e0a1a206c3bf002d0bbe17781f08703055c1c083fd86c618521f4c6c9076e09b21e8c2850d4a0caa1dcc1470dc5048672b8d791bb2089c09043818d9211a4399432f887e098218ecb110ddd0aa66ab8d75065e359a143c0e9050d0a46234815703ca1ecc11f83fc850f045c71042758c7617c2105c149023106f67268e871b9e09d46b740c58ada0064151822303de3f6435286b90782031473d41b38b16034207bc07d20cd034606880f71c8606cc71c81bd1c8a038409d82cd058a1d0c82c828704161174148420b9c76390c720863d1c3a35940b5814f04161bea148c44b1c6d0a1e2a681d387ee1074235834a837b03dc72181b31c7206f471b81cb85623f9c3ea41bd81ee03440d981bd1aca0ddc1ae83b70bde083417c839706e906f607b80d11c860c0c7208e3b1c3a0554166874308821c9471940e581ca1c920d9c0f701a2114c7218e3b1c3a05540d98e370606390431e82c50ed215b42208e3308de213433f8285151e0a620d9c1551c8638741b684a91c8237141628769171a072c719416d887e127c20a40f781a206f407b8e9f1c5e05b472a8e8905620b147ed90590bd2375c0d98e7f095e0fdc87b841d087e1dd46bb80b5058e13ac53741b39c5e3a2472a82cd0e860ac47ed85e91bae074c74d87250a5635da0c0c41d07ed05b60de80f71d3e38bc06882171d363a2415882c51fb641642298e7f095e05b46bb845d1ce619e4111831d1bae111c87b416d859a1d0c867909b0df604840f9822303d20a14143866281ef06f406881b301ee1024070829102da0b343b6838103020ac47ed82cd0eda) (ReplayFast.packedGroup 6 0x39c47368e6f09f20b5c2e783c51201051e71181331c5503be0098287011e030c077858b04f903be123848104c2117c0e682ee8187023c143801303460c0c06180ef03aa077411281ab0ad60aa409f81610ffa095488985f481df030c047830303460a1c009831501de0acc1bb8aeb06ba0834283853507ad03be7188e2f1c4a370c0778e2a81870c0c0d1808f050e004c0d280c31ce63a7c29d8e7e81870b740618147035615ac3fe822306720bf20a3c2fb05720b1481687e10ed20b1c14481fb164a444c68a822303b605043408145028d0bee7458e6b0c0239da061c2dd01860aca0d2c3030346023c143801305f6077418381b10a9a0692183c31505670ad41598d791ada06e46b942fb80260a1c0478303062a0bce09484f91c550aa60d58508827b05c409e40c3835603ec2e08a5f01861ef414a426784ce03e2101c3c50709076e7498e8d1cf222e473641a3850e068c0ed8e4905620adc7f387b90aea01041b1839706e20aa20edc1a3011e004c19181db040607567398e9f1bae075473f420383b60b74101822505cb1ff41208306844b0bec6e582251cd1080e17282f283b709140a1814103b6028c02f82028647023c0d18387050d0c1e0d5856b07621de43bd41a3811e0a1c00981a31c3e395c18383150e6e13e47284307856a20c41598d668347004c143808f06060c540d1837715d618641ae820d0a0e23e41ba41a380260c0c0d180e9060d0c5607c877d0ff90c1e0478e2f1ac6370c7128129000a0c220d1c3e3048a068c051814100be05c2181c287011e114a172c2b11fce0f0417287f685f70ac47f382fb1d3239ec0ea8dd285f70efc1728b5e85e739cc73a81b71ad639a400383091b9609143fe81431cde06740e842e5979211146e642dd9c6238bc71186011c490aa67248e4f054f0e8c24e42899d3639f473884450016101213ec46f1c91097e74a825f0e45094673d8e7904a239f2047c0e9011d099e0d5854903621422068c00b01a1023e143832d0026023c86891130d5a19bc715825f856a0f148068824811f0a1c2b6847b1c5a004c717825f1c4e023c71182671b860f0432842678396097c0ee856d08f614cc712408f9c4e38bc12f81dd0ada11ec71682671b86023c17d843f00a23892133c56d03ba11ec0d28d6304c70014215425f8ada11ec7168e1f22261104713425183f6039607285d8812302446b842339722115a112c1ad0a2906961bb835d15d602d401984d308ce069210bc4af072907f61db826883ef0a6c3bd41e790720e520dec26d056a0edc82f83e506c106e61e2826c836b0e7c191418384da2a9c87b4181849e143a099c3c10aae44d41f54121854e44d41ca410d848e0062025c463009503e62b583b10ffa06ac49e86b30b89034e2b5840081a33a1c2418e4c811f389c7168dc309b2387a03bc56505460f1c00c90d914f601dc09f807d81f2061203bc1a304fa1a6405f402993f60ac200dc56d00fa0f1c0f38018802703440098e1d00ee391400d8029011e390471d8e45095e30dc30b80d31c7a1a040868e3702d60b1428f836704da1fd442383df07420ef432f82db0c96190420f85f0821b391415a905f08ba0acc6b240d3895e03161b3839703020942047c54d011e38dc0b590ab1c7d023e2a68e1d1c7606c46b2814f223a38f48558e3f056a1a4c82f84268037004c03b8e451c3a034471a801b01a612bc0478e35001e031471b80e7873e123a069ce3501a61e7c71b40d38b1638e2047c5171c8101de0098e1d187630dc0688617003600a404781551c7a15b4868847b1c8201dc71b82c5056a1da482c87f52122034c71981fb109a0a1413183c1093a0a643fb801707320e32069c655107e111c3fb40778ada11ec72081551c7a034c71981fb00ed039611182fc81a715b423d8155054600640f781f31fb21d443178606811f00a40098e1d0036023c7208e350846387400780d2811f38d400780c51c6e24bc04740c59c6a44741d2408f897638f2014c01301a238e4014835b08de38da014c0131c3a006c0688e350b1638dc1e080e6803738ec009c013050e034430b801b018a04340148121037204840a482b105720b147ed902d20b2023c07285e9028e0c5487b841d087e04cc16b8beb050a061c4a68367033a0e5c34e8184828f3a740fd81f682673754477813481cb395c29d8e48811f04841629059057240b41588fdb0292039409a813305ba023c10b8225062a43dc23b84430eea2f5c5e98d7505ae2fac2108289036a1d7c1b383df04d9023e16e8c43187e395c7298d67095e1bec555836904be07f40da85d7011d04867138e871d1639340fd84af05720bf4162902d0446170c82c8dcf082210fc53783b91add00a6009810d018a006c14380d1024200a415882c51fb641640c1814708ba2bac72b84690bd237620a3c2b9205a05240de8146842f3a743928d7883070b143b4854903621dd46bc83e90551051e3ba8d668243034414380130036031408680291c3e38c415882c51fb6416422e8d631776089c1f48dc28053389c7438e8b1c9a07ec15c82fd058a1bf411185c320b2373c22e87eb02ae35bc0568363028e001c014410d8026031414380d102aa048408681b90306052415882b9036640b452a8e6c83673f6c7f386b90ad204d40998223033a429436685ca830705240aa82b10572)) (q (ReplayFast.packedGroup 6 0x10ac115836b00d2003471a406982ba01a483d901f028105b6215816d03eb098c0068dac82db08ac1b58263085604de0068d6881f310ac07c81371bba003c0038df31062357209bc137001637b46f58013051e412209bc00b1bb637b46f581151bca0db46f482c5057220bc3ef81f504f2379a08ac00d1bbd03e621580f902da04540058ebf1d8a3b0c1e2819f026e2d5208ac11504f61d8477d416d81f210ac0b6826701d23a8475f8ec51d860f141b68ebb070a3b040ce828c84cf002c0068eb482db03e421582a501d2099c77d8eff06da3bd477e84f902da1362133c42b04ce00144188d8a854b002c1528381801a3b4a1bdcc251d450a960e8826784560dea07cc42b01f20db413382a500163b0c75d8ec1045a168c03a843f029a2bac6be42a586da1694005827b192e3bfc77e814b1de909ee113837a84cf10ac07c827b0016099c750427b885603e419681f500160a947598eb11d5208ac5ad859715ee1ee432e8393072e09ea07cc42b01f2045c1c0800b1d690e06113800b1da60dee009836b81ba0a3c1b540f98856045c1bd87fd076203e41118145094a0e0400581d08703002c76587e91d9d0dee215836f80163a8a1b5c4b50cad08460a28074803715b4108801a847304b411c812e815f159c0c983ab004202bc0eb881a85d3084c86084a903da0ba412c831701c6084c045435b87460be21abc6ed1fe50c76856904485df379c1778dec80ab01540cf8dfe85e30f140cf813710a90bbe1e2819f07090b6e2d18e170a82386210acf910b463e3a108c3c700320a8c10a8211037e0c4417887d2854b3a8c1b68eae81b315444188763218610cc13d90b901b20202146c143027e088c0a287e8850306742d04279856e2c7c31e86a706de1ce421f84871fa5098629283d6844b2064152410d801a089203bc10d00ed097614b8776849b09fc14042438ce61cec16a4237801a1fb2110c2790df1080e1fa8704809f003402741f98a9e09720fac58b04cd07563fe86b304d106d6147881d160d039e25a839480ab380c6ff82031c09000607481310002039c77380551d7210ac0da8de3001a001476486391b0506d616c801280ab03a40da80551dd6003411b8ec880ab03a40738ee7078a01520dac0e901ce093477340e781d2321c32a85a501ce3ae40da8eeb085600347648b9102963ba20e7c0051b05052e11482fd15ee168c2cb807503f207d416d84f7029618920dac42b001a03a40738eb900023b245c890cf058a0a4416687b90ed2378c37882271fae2d2c0ce828c81cf03a4000907905461a5c775823701ce003476440e7846e06d4764400181d20004764800d01d2000476480e71da900060748ed500023ae40e78ee703aa098411041d5877e0cb40028d83033e075412d83ed0b7d07560cf874d10221dbc38d85b31bc615640ea422181d2321c0cf87d7063a004a0e7c0e900023ae476a8569039e3bac11483c10486360c11082a71dc908860748eb91dd608a4098892f1dd218f43288bb91bc610fc05a8a6f04a6088414087dd0151090e1b487a31775073e07482b11fce3b543978288800303a476a80011dce073c775823782aa0cb42b690d108f6110436a41cf877e0156074801904460924009819f0c7e3042000c0e900aa3bac2b48ed505de378c0008019054608dc12180051b0605443b98079039d00060748ed500aa3bac1778de301d20064111870706c60da400084e31b050bbe00983c101ba0bba02ac56920f211ec35c8549054601521aac3c50c210d263588012851b0a141464343a0f23cfa19fc4b103a50ce619e8b5306010cbe2588012863b2c4440987ab077e0c745af83950afa0f9c27784a708f2113c36886cb0b5d0456113811486531d0c3c4426f80061efc1cf894f200a09ba193c445088e380a191c43f06c60c8a11fc23f05b90c8e5988ce714dd0a362b486b9101e0a3213ec5690d721e3c13e431989620efc1f543079b763e043f78fb486070f141c8402da13a12e4219841705fe20645d78473067e14d401642fb86220b72130c26105610bce6fb858b1c050b661e282d882430f0409042ef889a08b43f2402b886600aa16ec1690ced0ace18c84bf011503ce7ef8461016a0aa425c80f2855311844b642a589aa014422c8312839f06140e780f4851315a483c847b12a6167c1c5428787f6075213ec6b90ad20a3433a84df0d4509d680682b484c3067c1e08fe71fb620243fb85312089097e13a87b284a30edc412424d90161baa123c3a306790896463870311a5076e002806306d20534013411585fa045403a41d58792067c594864904461e4a0e8c00d1da1073606d896d1b05069620e840b0a41068e0cf81d082c3096c15a40ef86d212b2072c22916c9030e0a7811880570fcc01540918b4e16da009c0e90025023e12785830165004e00980ef011e04a420a40138186023c143801303fe02440d5856b07621ff412680d1098e0c640e782a5030903460d88aeb0a92034a048c08f01de004c14380c303fe0cb40b081a3034a0acc00881b106ee2bac2a6825f01a20d7421f81fb04a20edc453809101ca3a620d2c54903620aca0d1c08f01de0bca0b0ce511cae1cdc27c40ef8186023c1438013222603bc0a3c56b0356034c3d486bd14cd03be14380c3011e162c88980ef028e174c15a909109f60ac44048e751cd6) (ReplayFast.packedGroup 6 0x3d7a04ec053002206c42a4854d06ee0d745fc835f02120edc00d8033013a026c068801b07d603cc25a80f881a3026c1f580f3096a08a47df409d9d4e3cac79381fb03122094005817e806706c42a4854306ee2fe41af80d10ffa0ec42fa85d10cde09cc01982548023014c1bb801b00223d6404e80530036004475c81b100363d647aa83770a920d741af8f570a0e0f5c08c83f9028a1bca008c01100a603362a881b0813b069c1cb80ec813700040748ee28023014c066832d0022006c04d809d1dce3ee414782d7060d027602980cd013603341bb801b056e1ee404e80ed072e0dd4575877107a615341db879701e62c1c10680f9844e20f204ec13b2081026e00d809d04ea19541bb801b078a0c0c1cb8371104a026a066c377003606c41af835d0a9a15241db850703320f5c25e853507f213c43cb86f315120804106815f09ea0c3406686c508aa088c079c2c507d61da425a80fd164a3ef2066c5e50d4a18bc0a1819d056a0adc3868b1f0b6a443c70440c9856a00341cf8336813b3ca40008fa881373c9c7d380011f65014e28d80530036025608b8f3880d31db428940538a36014a02bc5cf0e31014e08b805280ab00343f1405380d2015c00d8f15003601547c2801b1efa026c7c0809d00a63e1c1f58095076e1b246fc409d803641e44f4869705220a144b18df88137006c0cf85a11efe15dc02984f880ab006c114894b1efe2b641d182b505fa01d47c3810105f240340f98145093e0edc02a812d1fd21e6c04d406980ae41ec034819702ea086c587406980d205740a08223013a201c2a7843c812b089c1b540818b722d2a03dc3c50dc101b686e81ab03ed00ce3fe83b1052a027c34382030065018616e824d0ced016e1e2868a80af045c02b40598ffa2b541d840578036015c28d8f3880af146c00d8ec9059a002c15d40559f023dfc1d18302806f003401b4051829a2532023c39d102d00fe006826e806f0e7c5be894e806b0e7c2b9402b80ae0d8200dc01b0af200ac00dc03f0036162c11782e8803700fc21582370b16006c112805108a211641898bb5085e138404080850176083c2b580790f8e17142e58a0306b200d439f80bf0cb20904316401b803600fc21582370b16028400982a900b2015401b841b082e127c0bd8047050a212c39382b6808f07bc0df820905f500de2158013007e08dc2c5801b01420aa402c805501ba10fc2288459006e031c5da842f09c2127c04080ad012a1c4439380cd050a07c411180dd01261c4439387b90192011c1c940378b1614bc1bc84c1006e1064104807b00d9016601f80512256114422c8241046a01641eb80c706ba2ed421784e101020214017820f090a04fa02cd12b048214bc1bc88cb06ba10641fc8033006a01ec5a282be803700fc21582370b16077432a8151103203e4050801301e615b41e380190036082411182590ade0b4c18883d905ea0b740b4887b093e12e4056849702f6031c20b83dd06f210fc01a806100b203a408a4059977e03740498711214e1c9c3dc805900b6032482083c3055a0a4c3c0877f0dee216c32186b514a5063e06e84b50e1105ee05d807b03da063c0f74055864a015400782ef1bd503e6028912b21b2114422c82350ef60afc06381a103b10396006827a807f162c01f4057961a098443a40099d9a00246c4403f80ae00ac1158057085608940bd84a900d200fc07c8391071a08b40068b651e7d00fe215822b02f612a40348057044a0d3401f8325001a0bcc0728dfe807f015c115817b085612a40348225001a10ac1c28f171c6a0f1406e82b705f2429c01f417b8856099c1158057044a20640bd80510952114422c80c706f20d741fc80351512057c2b6819b035205f451e82bf132219d4167828b0d321a545e18084833743442b6814304aa22ec18682a10cea06142ca819a82f708ac02b822502f610ac006801306de03a476682d9022908ae254842b022e09ec215838b03ea04dc11580dd00a210fc04c87170599015e2c5805686db08a41abc075167a0bf2129c00d000a36420bdc461055229bc0bd825280af12a402b416d82da003c0048d7c82db3ad40038d9881b32c9c1bd4057885605b402b80d901f300344188df281b300146ae405781f203640b6842b00d20d5c4188057001a380a02bc229001a38146e4828f096a40c481d86570ed6015c8068b0686af20c4192c00d1be103660b680f908560e2c2a880d906ae2bb41b6839710ba08a419285731c35036621580d9071700340028d5e86af00146ad416d871605b407c842b00d20e344188357072300347a14357801a3cec1ab80eb1e810d5e11690cf0b460b343dc843f0de20d841ab83b7104a3cf21c6c00d10623c021c5c16d08560e2c0028da4871705b407c842b001a09ec0028aed072e15cc6b34387800a367a13dc0051b3105b607c816d04f60e16113805100ea0b1417e843f028a1c4c0f98097024e02b43ce427b82da03e4215827b044e09e42a8885d06db10cc576878d204e1d14040427b82da03e4215822706d619f409bc005026d05b607c816d0aa209ec2198b7284f705b407c827b08560364152c0051b2d09ee07c816d01b210ac13d80051b2909ee215822b06d600146b2416d81f205b413d811700d23c6a13dc42b04f300340028dae82db03e4215816d04f201a40068f1884f3))) (q (q (ReplayFast.packedGroup 6 0x6c0368eb9000e3b1425780111afa00140f3406d8022029403680a501d200bc06c876b00260a3c42f8b4b0446050c0ce80b1000a0aea058cd89078a006c6c18d891ac612cc147908302a6032a052c01b01d2001c7768d8d014a3bec00283b1028a004c0078c2905d90296002801b06923bb2036c02f0ffa088c0998012809b15240e940458166093c051402d972200ae35c856904660a242a2858908da17942cc859f1675009e28b8ec6804b0e7c7b9400f80c6009a003c02d00563adc0038f37001e00947a380450bce01347a6907907621e840a2816a808b00947a38eb71e6e01146cd856d009a3d340d5907902f601b43fe83b102ea06140af8553032a08f2026c00f029501160228f48804b3adc79b800f004a3adc0078e4900061efc3a9892f1e9500967a7842306023922003c02d0056001c7a38f49004a366c4028f4b07460134868804b0cde12ac40f886b07aa3d3438e873c809b0be443581ab20f205ec0ba40259e923adc0a78eb7100a3d2c52a86d90099001e016802b0ada001c23d8f4e800f3adc0528d9b000e0092052cf491c921d6c7a681ab02f61ff40b48df5044610d47a840259c9212c435882e304d63d3437f843f12d606ac1448f51061237d4052813f015a0514012402b805a030c008801b00563ce40908f55008a3672015c0110162060c015843f002600440b686c08163004c008816d033625ac0d5850903320d7c0588874833700440158199887e1b02061c02d0036030c75c80111afa00140c78ebf1c3e10c41238ebc831f1d6c00940c38ada11ec00d801100e23d6c7aa80c30356060c1468f5c8187006c06181551ead00b6074818f005a033e08b8ec6805b063c0678ed50ba60bfc219909d0a92105c24f84d309f2378476d866f0059033e0c78197019e3b6c71181ab02f612c40b48de102ee3b7a0cbcd811c46001412381551db1063e00d807102410626291843f0c61060e35c81ab0a6d05ee0d5896b09a215b407d806d0ef602a40c2821d219905d600d84f30d7613343ab8a3a805b022400d802c82d70ca452a400980123b6a061cf591b3a030c7aa4169886215a435c87a8805311141f882fd0bda00a20aec4450f59011e7c080471f5d04ce489885e824300bc75c410d858a1da41478b4b06160caa079cf7d1efe05ec6d440cf8eb6388a065cd8b03023562058c49b0149023e0068ea28047023c0588023001a3b32011c46f004502c60908022801310ac0478ebf1df6008c71580b1051e0f0458386e90f76036c06e87290ed2379c06583731696033c0f98223079e409c004408f8266008e08b8022808704a41f5402380463b9c04780431bce111c1e088a71df6006411182c31c55010e0798ef90492006402140f3888a1f543d39059100238aa047c0231dce023c6f383c1002d023e0118ee71d9a0f0471584b120ea3be40478ead20e610fc77881db1b120b1c05a8a6f056608fa047c0b3049e067405180f3016a3622021c3c104da3bea011c023008605a475c8019077e088c009808f1bc603743f2844d1dd607fc000408f848a0002021c08f1dda3ae40218de3021a3a9c0c78012821b010c6f18eed03fe004c3428eea80870efc776834d07aa0434753819f02ba3bac021812901c205f4563415d8252068a086c3bf1dda07fc77586a7002604a40708acb173610fc1d98aba811f023c1df81291159023e047853b1bd9023e0ae808f0492010c142801302520efc46a82eb0dd1023e0b58ec48047008c1e4808f0ada15141ad85be811f04a427c402380460efc2c987a720b21c7c009402382ea008c7648ddf00261b4c25888d5087e1edc7ed808f1d461c2482280db211d023e059810d033a036c4e2402382ea008c2b681691bc63b8c04d8ea70a8a02cc14085be80033b8c0008ea68047008c6f1816b1bd9008e1df80231dda004c094828f159605fc374843f0399008e1a683d502520384011808f02d60a1c759402380260efc0c4828f164605f40598023030506260bf8d8c8307098c6bd8d8706aa36120bfc005072905ee1b483da82eb05d47648ed1077e2c5c710417582d20efc15a82f904b60e8c2df41698632004a0aec47d02d63bfa0a5c5a90b01046620c887d083504562c682b4821b10fc3808ec9088a3b42084c463083503f60028d8a81f3174c29540f3800a018c0dd82e281db194c3d285250945036682f8182819b036421540718a36004a017c42b01d2006c0ee802f039d01161cf810c80230114008802f022e391a017c02f008b0334022405386ee006c575805306b900be08b802e808b0044009402f808a004400981130036396c0388e6701da03cc01083530446089c1148dc91cca00bc0ab40f3813a397a076c6ad013b0e8c1b34071a1a2195472e8113188e1a3c2a586ad07460be41db83c506ba052c73085db1cc9014e283820d0a6a014a022c09d008a01c4008839f003638e41b390d11c89011604e80111c6900de257839f006e30a402240d1895e079a04ec0710022201c009407180e2004404e80131c6a153c2a58e410f0e38f204ec0110c52004a038c0110026006c71c80711cee19c483d82811cf500be01787ea80e3004c2a58e7880a7124429680708067069420840118022130c029401180a60ddc00d801117f20d741af81b1021215342a4809d1d723d6c7ab80331e0a0e8c0c4809b06a2) (ReplayFast.packedGroup 6 0x540138eb300023a942578043011e09ac553821680873a943e687ef072e35ec1c987bf000a000a015c549009900560008071002a00ac0218ec7001a0b7c3dc892f1db20e7419783928087153419781d2805700ac76d81b91dc100ae77085e70056010c2b5847a805712bc6408c8505be000c13582170f721f2c1e183bb072625a42678477129e43c200ac001004e01c40158edb033e0f1402d805d1d6e388c25886d305b22a544e287b71bc210fc06d90811fb625b400a405d8546388c0f886d304460c7202dc071000200ac07c8eda805710ac00080710056010e0068ec68057000403880270856010c75b8e230962016c76f80051b0200ac0bb8de080b712c4144843f00e5010e2b680011dba001c15181511c4607c40f7822304e201e400281851b02010c76f8ed7044210d407a8de080a71b1c25e81ea80871ae483c84c504f9009e000804300a612bc02d80271db9016e02181bd00a70e04215404d875210e41a540438086002409485e1009a3bda021c1bd0002010a00ac05d0e3600546c040439dc212bc2f080c51db100de11481730b561d943e187a7018640c2016c2310e99006616283b50fea132c21f825e80030064004800700460002015c007016a0acc0304023856a40341e088610025006600483c10085002600485d309fa006c0038ea5004600242048019005a006c27e8009004615b40038ea500323b5c4028ed91c46102405380f7006e1ae40bc8eda8033006c7528edd1dbe006475b82290866105c21f85a31dad006600c82a308660bfc40c84170a920a7c212809f037d008e27e801b000e3a940048409004600ac016ceb70866105c36e843f006e089c2c382c48057008c27e801b0012102405380370866427420b84ff087e388c26082b501ba138438a89248047114c004c01b09fa033a003c009000e008c0ff80528047002407480070812006c01580231db60bfc2a486191dae3b6401b85cf0e3a028471183d501ba0f14520402b800e0704058400980da01dc01580e9000e016c76a8ec9005a00240ea8e25001a3bb41db80e680b701b403b80e9000e006c76380b100b63b6a036c0e9004601dc00380b101d2008c03b802b0112001a01bcde300363782015c00703fe102401680e9000e00dc0368e2f00fa37ac0158eff09660744060406d9dbe00ac77f81d101a100de2048081005a03a4003806d00fa37b404680371bbd01b60748013010204a4016844901ba10443e1870f0b720262029c02d01d2001c029806d1daa0226775802b00fa378c094844d0e6101b6074805301123b7c0168007078200ac03e806c811300b404482e5000d022600380e9005a014c044802b011a091406f8141028605c413f80a2811b37843008dec811300b400382e50102014c044847101d202340168007002604a407080dd148e03c418783110482032a040c0810059014e052802d81d2008c06c802d01d2001c07e8ee71d923894006805281fb03a40c7851b1c5503e63588e2280a70f1407380091dd900b60748023000e00b402980d99daa388c3ad8eda805b03a4011802d1daa3b6c0cb81ad09f100b6009802d000e0d841db80e90012010a016c43f000e03a4004802d2256088c11a80d90e6a081a06cc0d91bca0b6c6f540d98a2203740e780990e2e217a058c02b0161032e0d7813c8163186400d81ab0ad6032c08880b1082d032e00d841b02160462058c28309b613042818268801307fc00c82a3005615b486881ef179a181400440538c32014a052c00703fe0c54040c02b000d01f612287fc80ef07fc003402d8c32001a015d0d90ad206ac15183b100fa0f1a004c077054615b400c8bcd0482244416481ee800f001c27e80e900123ae400380e90012008c00983c1096241d476186670fe63772004c081002600b4015800701d20aac15d876b0f7e0024090879f1de900260048ed2810300b4015800701d2008c3fe822300260e041e081b4805b036400380e90056004c08b80231d920f0425887f320e641d46ef843f0bd63b42015c00709fa03a4015802d000e008c1d8801302be04a4040843100450206011856b0356034c2fa87a901021b0c293850d21fa0a52040c2b5021a4034040402b82aa001c07480b10056008c2b485f50356029407c84f28057001c07480230ad202c42fa8b91069a06ac015817b09e502c600384fd005902060588ef680db3bfc0408dea805b001c074806d039e00b400280231b1a0994300844701fa199c6ac402d80da001c0748023005a152483c402d800e03a41e08023069a00b406580fc80db001c1e080e900da360c2b88ee280db01b40034121800e03a401187fd0026088c41140d989fa001a065c32f20e9030e417828502b902c61e08824814b19bc0a3406d80da004a040c447114d00ae0aa802a80db0f0400187bf060212c420e838f0b221c1a004c3c1160d001e074806d1d6e001c7708e23051e020400487fd04462d2c0da84b50ece0edc84d80a4810303a40368081016200347638eb7000e3b84711828f01860b1c07c82c51dba3b540db834681873b841478de101ba12d41e286e8816303a40368eb7000e3b84711828f01020cc46f080b5008a3b7c03d80090ffa25ac111896d036a1b5c0fe40a58b761992040c06d01d2001c7708e23096a3adc1478d8102fe00141e282ab00121dac040406d81d2)) (q (ReplayFast.packedGroup 6 0x5c00f82cd056a10ac1ab807307ee1cb482f813703e6077c0194073859a10ac3b6827906e604da036c3c1078a3dd2030c12d053a0514036405782c601240f7829d0f6901460f781ed053a0a5c111808b01c602fc0c68211024d00b6016808a809f0864126812c80930c5c05d808a8057150c05a8031010600ac054848b0a4a40e44b64031816a150c09181250062035415e8184807b178c40d852f038e00f2021c52509fe140201cc5670326008427481d7195d00b64868304802f434401680171032007c15a9137201a00e41cf8393093e106420e800d067500e6158882b0a9e152c00d81130eaa3ddc7b883a30202127c20d85e5087e1a9488880571ef21ae47ba402d89fa005e087802d002e007c04a402d821e005c01682b50022007c07282aa806f0394215402d822e007c00b80370a9600b201bce47096213e41a1402d9e6e0f041ad8f3c802f00b400b801f006e045c7c2822903ba00446d4840f1ef900de00b856d2132007c0ee8011005a045c6d48f7d029a01d4111822703ca37e2016c017022e007c2bb842b03ba00440028dab0bc212c409b402b816a0b2c041807f09ce230a00bc01f002e00ac08b8f6e8057005c01540199bee089c4a580191ee500ae08b8113003e00ac3aa8e590eb641e47ba402b803e00662f084b11cb1005e00c8017003e045c014cdf9044e252c7bf83a3216e0be200cc117002e15b400f8f7d0032152c0c9885d044601840ed8da88033007c7be8019029a01a46d44019803e0ac47ed8ffb00ea3e1411181b31f02155c3ac80f2802f005c57f821f030e00a400c839f006d00662b6821f05aa0514024802b15fe061c42985e7003e00b47018dfd0a9e00e44018019056100b600f8ced1f1233a46fd8447017a191401683a303c211fc1f083bd094243c201cc2b90b9e1f7c3ff8042805b089c016813480530b5457f854f026200e420e818d02620d5c1da8223087e29bc0144039843e340c0fc4037801a013c1704029849a05ba00bc1dd003e04c4028801708e2095c0148037044e111c4a583af00e62c04215836506661a2201bc037129608a43cf8e12806f15b4039803700723852014c1dd0262095c1938077044e252c1d7802916020e8c10a40779c0637ec70082290b45005e028801f002e152c010894b028a089c8558117074e37fa00bc051022e005a039c073022a10aa039ce0f1c22108c2aa8335069e0b9a00bc01f002d00660d98dfe802f0f0403980171bfa38042258299108a37fc205801880e7005c6fd405180a201ca01cc365007210da039c117003e00a40e583c1003e0c6c0348dac80533e347c58229005101462b6801f026201442a581930042252c097822303e6018465781d7039216742cd82af075a19a4142857f03c618d43b2843f1fce1fda030c0b501460352028c11700a2007c0ed806100d30ac47ed82b521222114191857480cb20a40c588d9017d01861538daa80a3007c1538f888093089c09a874d0e961c5482f8769088e025c4348411169602b420e849f050a021c081867a808715ec2ae867f0c762c12015c54f005500e619a840b07dd00ae1148065088a01a420e88330fb5007e0748001003e1544868401f8056203401584330832105c27f843f05fe152424f801b0002130427084dd010a0d140f983630d6e0ae40808079205a052400f8049023500ae09880610486018408980430aa200ac01c8fa7056205847ed8f930c0600447ab8db9100614f45dd8e071f62088c0ab8469015608141d9863480571544414802b0d3e158c057403980c21544039807700720184089804300ba3f0c6de80511f8d01de01c801100c2044c021855102c23e840dc8fa28073018403b81130086154413b8fc31b7a3a4c0a68005004e00e4180407780c2154441481130086236403b86030aa2004403e82771f4501f62a882771ed2188c7e440798bc23e72030c0e90001016e0f98372809b0e8c2b940438002013403080790086016c2a8816104ee0db47cc405b8aa2058402d40798aa201ce1099103028a093429f829d00db070c0f44061809a000430180110aa204c43018673215601840398551056209dc7ed807900da14f41788dba80db3eec0368fb680f33ea41788fac80e704c4339860300e601b404e8f5880c30ac41668fdb1012018403c807d0a7a21546df407d9b821cac7e5407980d23f12030cf6d1eca0f143e7404d800201340218131048601842a8816104ee3e5a030c5510ade20a4036816100c2236403b82771f2901de2a8818b017e15ac03c86bf0b8a344424940739b463d8c7b58051833e0142026c0010262090c3018551009a01740398f5b0746200c17c88211c1501ce301806d00e6154433e82b5201a20941db86c921563822039c7370bc101362a88603036201cc15b867d08561ee42a881b1009a0944364407384c63692038c0050fc501b62a882c5074e1fd40a2812d025607cc0c385f680c301741318db080bb154413b405b813a3d1a026c0051ac1010e2a881611f3606dc0e94027800a003a00ac00d06dd00260038ea68003002400a80071d4e026c00a80090002045c7644001801200540008ed504c6360c1bb812914ba0faa00ac015000e009c026816700023a9400880430199013600a80071d5e010c7518423011e0c0470e4043802a001c00984b1222617847554027800e) (q (ReplayFast.packedGroup 6 0x3c0028003045e0002002c00100060014003806b002600cc008830d032220a400f8aff161e435c0068667030202cc1278045002e05f405c82010dea0024063869b01ae0b42006c5430006044c00a800d09ae01442938b0d097a1b6c00c851b026e032473380671cc1006606484031efe01347c340158a860004001806b03561ea40c2802510ca1f1429390fc8023000c002800100d6004c01980bf0352092a006c2b50002000c03585df07aa01bc80682ab001a04dc036886100c20042009c001000a004c18b805f0115004e00a8001000600140038305005a040c160830d032220a406b803b15fe435c0938543030a06ac09c805300ca00dc004801300aa0c7a009c2b5201a10ac006813703ea09e4036886100f6011a004c6f50d8a18ca002c00700260004001806b0432086c05f82130012000c00081a903e641ec07f813f0446051409190d1003210ac17e838705721f7c00d803906c6157c002820b0a36367200dc86b07d606dc39b85ff063635e200cc2fd006d004e000800300d6086410d80bf0ac6004a003c003000208bc0034015800617e4000400789fa001a009c0010ad617d2004c003000201ac00940078006000403580070012004e0c9854b10a6158c08f801311c6010c01e40098036000c000800900d620341e58015103204140348017875e01bc1c18028802b006c00a83c500da39bc01a8fa480130004001804b0ad606ac3d480310322061414d81c501a6106a003c0030002001c2b1856b03561ff43d485f52132016433780170c5e299a003c003000201ac00380090bbd001e000800300d6004c0034011875e0044373801900c6256a00ac01b00320be2009c0030002064c2a588530092013a008c3af00322daa004c001000601ac4298021023e00f402740078bbe203400d83d5075e006401f8f751ee601b481e8f708007001c000c00100e2007415b800100e2004c78a839f00061ee40204001802200040098009022e38d2009c55102c2000a008c1130046000a004c4b10532000e00880130006146c02d40038022016c0388009000600541cb83a31e4e01c42a487711b260dc479283630b62009a00ac0030022016c01780710012002c00a83c703e63c943a88d9306ee16a44274015805601c42b98e388007016c001839f00b60df4001401180b6005402d855100ae041c008405780e2015c2a8805d21a200aa02dc0711e3a38dc08b805b00e60e8c78f8549067d01ce0388f1d022e016c039800b1d4a154419f8e3680e701c478e833d1c6d01c603884fd003610ac005880d1d4901c627e801b022e3c4a030cf7d1f0203bc6d4405b80063c4a02bc2631b2500ae015801b00b63c8a015cf2d005603a4759855100c2015c722402b805610aa034c5f9000d015602a90b8806300c4003406581da1932030c05b03623c8a02dc4fd02760a6202bc2a50671005608b800380ae38d400a801b00063c5202bc01100363c5412980031c69015685d849106bd000e001885e802b0054129821300ad00be00d802f1e09014626b838907ae149441d8874809f152c0c985670a39007e2a590c3023a007a024c8e300850086003804302b60082021c06b004a00ee035803b055e1d743a7403b83560aba01cc539000d00ce18b80b7011500c656680fb017e08ec018401f803e04aa018c0fb02b2050200fc54b003d00ae0068f1a804b0a6c1e6401f82b20474567401d8856002c004400f801e000200cc3a30049005e02187f8801f014402a800f0032006c00f802b1e6e006400d801f0062005c7bd8131003a37dc1138ad91cb100c64148017003e006400d8f7b059a200c3b68df7016a396402d808a803b150c00d80b500620dfc03f808301520594823801d05ee0e6c051401d82121b742318505207d003e01c80190036007c00e854b002e044c019800e807300e410c8317003e0b3438b808b015a02dc001838b026e089c0494039803e006400e80390036044c01d800f81ca1a346cc8321029a003a01dc039002e007400c854b003e00ea01cc01d002e00642a7801f085609e409b828f20922bdc0fa8223044e0e2c1e5865309d900760278131002e0064075801d0036007c11c803900923cdc6cc83411e75012600f80170032007401dc01b006700cc7248f530bfa3d2a019c3c105f2024417386ce803b007400f8019003600ac0388da6805713f400c40298bbe0f54203401d859a003415d4019802e007c0988033005200ac00c821303de07b40b18049053a097412c4019803e005c08b8029006600ac00c8f391f0e37e44b1828f1cb500660198011003e005c08b801900ea3d1200cc0290066004400f8017022e153c015854b0076007415a905f0822111c00c402980660194014821300c100a600f8117006601cc79c80111ede01a401440738066045c00b801f00e63d14008807480e7045c0198017003e004400e82b500e60fdc82f80b5083a10440c4842480e7005c00f88031bee14ec70240338066014610980508067045c00f803304c636a2019c0330a96005c00f8117022601dc00e82cd056a01cc21583f70e5a417c0f98279026e104414781a480ef1a4404e8f4480eb14ec79b403b9bfa38046e486831c0900ce4148017003e045c0198f391f0e36a472d8063000a0a3c171843b0dfe07cc045812d015a00ea019c01f006e007c08b8017003a) (ReplayFast.packedGroup 0 0x42b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33594 : (runProg 6 (evenMask 217) (s33594,get4 s33594 0) p33594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h6 h7 h9 h37 h50 h51 h53 h57 h69 h74 h85 h115 h116 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s33594 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1330 u10 10),Z5203,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2073 112),Z6238,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,Z7359,Z2988,Z2988⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4101,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1457 96),Z5403,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),Z6365,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3163,(R Z7473 u77 77),Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4689,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1629 32),Z5674,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),Z6574,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3357,Z7578,Z3357,Z3357⟩⟩,⟨⟨(R u85 (R u69 Z1084 69) 85),Z4947,(R u85 (R u69 Z1084 69) 85),(R u85 (R u69 Z1084 69) 85)⟩,⟨Z1866,Z5812,Z1866,Z1866⟩,⟨Z2763,Z6797,Z2763,Z2763⟩,⟨Z3594,Z7750,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z160,Z3832,Z160,Z160⟩,⟨Z1355,Z5259,Z1355,Z1355⟩,⟨Z2142,Z6280,Z2142,Z2142⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7401 u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z557,Z4245,Z557,Z557⟩,⟨(R u85 Z1507 85),Z5476,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u37 Z2300 37),Z6407,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3208,Z7490,Z3208,Z3208⟩⟩,⟨⟨Z922,Z4752,Z922,Z922⟩,⟨(R u96 Z1653 96),Z5726,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),Z6638,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3437,Z7603,Z3437,Z3437⟩⟩,⟨⟨(R Z1170 u21 21),Z5064,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1932 37),Z5835,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z2785,Z6834,Z2785,Z2785⟩,⟨Z3642,Z7787,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3866,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1397,Z5288,Z1397,Z1397⟩,⟨Z2197,(R Z6306 u77 77),Z2197,Z2197⟩,⟨Z3066,(R Z7420 u77 77),Z3066,Z3066⟩⟩,⟨⟨Z622,Z4405,Z622,Z622⟩,⟨(R u96 Z1548 96),Z5543,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6444,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3259,Z7519,Z3259,Z3259⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4794,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1752,Z5750,Z1752,Z1752⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z6680,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3495,Z7694,Z3495,Z3495⟩⟩,⟨⟨(R u32 Z1218 32),Z5110,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u37 (R u7 Z1990 7) 37),Z5867,(R u37 (R u7 Z1990 7) 37),(R u37 (R u7 Z1990 7) 37)⟩,⟨Z2833,Z6883,Z2833,Z2833⟩,⟨Z3697,(R Z7834 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z353,Z3885,Z353,Z353⟩,⟨(R u32 Z1419 32),Z5364,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2230,(R Z6338 u77 77),Z2230,Z2230⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7449 u77 77),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z737,Z4581,Z737,Z737⟩,⟨(R u32 Z1579 32),Z5600,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),Z6528,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3320,Z7538,Z3320,Z3320⟩⟩,⟨⟨Z1023,Z4874,Z1023,Z1023⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5785,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6778,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3538,(R Z7718 u116 116),Z3538,Z3538⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5147,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2035 48),Z5990,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2890,Z7311,Z2890,Z2890⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u74 Z1336 74),Z5224,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2083,Z6250,Z2083,Z2083⟩,⟨Z2992,Z7379,Z2992,Z2992⟩⟩,⟨⟨Z512,Z4169,Z512,Z512⟩,⟨Z1473,Z5410,Z1473,Z1473⟩,⟨(R u48 Z2261 48),Z6374,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3179,(R (R Z7477 u77 77) u116 116),Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4705,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1638 32),Z5683,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2433 112),Z6582,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3384,Z7583,Z3384,Z3384⟩⟩,⟨⟨(R u6 Z1114 6),Z5024,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R Z1870 u116 116),Z5816,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2771,Z6802,Z2771,Z2771⟩,⟨Z3614,(R Z7754 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3850,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1375,Z5263,Z1375,Z1375⟩,⟨Z2164,Z6288,Z2164,Z2164⟩,⟨Z3031,(R Z7406 u77 77),Z3031,Z3031⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4285,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1520 32),Z5483,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2305,Z6414,Z2305,Z2305⟩,⟨Z3223,(R Z7495 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R Z931 u81 81),Z4763,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1657 96),Z5731,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),Z6646,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3446,Z7614,Z3446,Z3446⟩⟩,⟨⟨(R u85 Z1185 85),Z5068,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1967,Z5852,Z1967,Z1967⟩,⟨Z2796,Z6841,Z2796,Z2796⟩,⟨Z3649,(R Z7819 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u6 Z266 6),Z3871,(R u6 Z266 6),(R u6 Z266 6)⟩,⟨Z1402,Z5303,Z1402,Z1402⟩,⟨Z2205,(R Z6310 u77 77),Z2205,Z2205⟩,⟨Z3078,(R Z7435 u77 77),Z3078,Z3078⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4449,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5562,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z6498,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,Z7524,Z3264,Z3264⟩⟩,⟨⟨Z993,Z4833,Z993,Z993⟩,⟨(R (R Z1762 u66 66) u97 97),Z5760,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2554 113),Z6692,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3501,(R Z7699 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u96 Z1232 96),Z5122,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u7 Z1996 7),Z5872,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2838 u115 115),(R Z7297 u77 77),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3704,Z7848,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u6 Z366 6),Z3985,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨(R u32 Z1426 32),Z5371,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,(R Z6346 u77 77),Z2235,Z2235⟩,⟨Z3135,(R Z7454 u77 77),Z3135,Z3135⟩⟩,⟨⟨(R u7 Z741 7),Z4605,(R u7 Z741 7),(R u7 Z741 7)⟩,⟨(R u96 Z1599 96),Z5624,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R Z6545 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3324,Z7549,Z3324,Z3324⟩⟩,⟨⟨(R Z1037 u116 116),Z4900,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1828,Z5791,Z1828,Z1828⟩,⟨(R u113 Z2718 113),(R Z6783 u77 77),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3559,Z7726,Z3559,Z3559⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5164,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2044 48),Z6002,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,Z7317,Z2958,Z2958⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨Z1340,Z5230,Z1340,Z1340⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6260,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2996 u121 121),(R Z7385 u116 116),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z531,Z4205,Z531,Z531⟩,⟨(R Z1487 u21 21),Z5415,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2275 112),Z6388,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3184,(R Z7481 u77 77),Z3184,Z3184⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4725,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1645 96),Z5700,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),Z6592,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3425,Z7587,Z3425,Z3425⟩⟩,⟨⟨(R u85 Z1126 85),Z5056,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z5826,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨Z2776,Z6808,Z2776,Z2776⟩,⟨Z3618,Z7761,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3856,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1382,Z5267,Z1382,Z1382⟩,⟨Z2170,(R Z6294 u77 77),Z2170,Z2170⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7410 u77 77),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z590,Z4337,Z590,Z590⟩,⟨(R u32 Z1530 32),Z5516,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u37 Z2313 37),(R Z6426 u116 116),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3233,Z7499,Z3233,Z3233⟩⟩,⟨⟨Z936,Z4774,Z936,Z936⟩,⟨Z1727,Z5742,Z1727,Z1727⟩,⟨(R u112 Z2479 112),(R Z6656 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3452,Z7626,Z3452,Z3452⟩⟩,⟨⟨(R Z1199 u71 71),Z5072,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5859,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6849,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3658,Z7825,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3876,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1407,Z5308,Z1407,Z1407⟩,⟨Z2217,(R Z6322 u77 77),Z2217,Z2217⟩,⟨(R Z3103 u116 116),(R Z7440 u77 77),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u6 Z679 6),Z4505,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1570,Z5574,Z1570,Z1570⟩,⟨(R u48 Z2360 48),(R Z6510 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7529,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1010,Z4854,Z1010,Z1010⟩,⟨(R (R Z1786 u33 33) u51 51),Z5766,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2558 113),Z6704,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3508,Z7703,Z3508,Z3508⟩⟩,⟨⟨(R u96 Z1241 96),Z5139,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2024 u101 101),Z5966,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2843,(R Z7302 u77 77),Z2843,Z2843⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z4005,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u96 Z1440 96),Z5386,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2239,Z6351,Z2239,Z2239⟩,⟨Z3151,(R Z7458 u77 77),Z3151,Z3151⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4625,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1603 96),Z5647,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),Z6550,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3328,(R Z7553 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z1041 u116 116),Z4905,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1844,Z5799,Z1844,Z1844⟩,⟨Z2748,(R Z6788 u77 77),Z2748,Z2748⟩,⟨Z3566,(R Z7735 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5178,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2050 48),Z6010,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7322,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨Z156,Z3828,Z156,Z156⟩,⟨(R u74 Z1347 74),Z5247,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6272 u116 116),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3005,Z7396,Z3005,Z3005⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4229,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1499,Z5455,Z1499,Z1499⟩,⟨(R u112 Z2285 112),Z6398,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3193,(R Z7485 u77 77),Z3193,Z3193⟩⟩,⟨⟨(R Z906 u50 50),Z4735,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1649 96),Z5713,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),(R Z6630 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3432,Z7595,Z3432,Z3432⟩⟩,⟨⟨Z1139,Z5060,Z1139,Z1139⟩,⟨(R u37 Z1927 37),Z5830,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2781,Z6829,Z2781,Z2781⟩,⟨Z3633,Z7780,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3861,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1390,Z5280,Z1390,Z1390⟩,⟨(R u74 Z2180 74),(R Z6298 u77 77),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7416 u77 77),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u74 Z595 74),Z4385,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1534 32),Z5537,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,Z6436,Z2333,Z2333⟩,⟨Z3248,Z7515,Z3248,Z3248⟩⟩,⟨⟨Z967,Z4779,Z967,Z967⟩,⟨(R (R Z1736 u33 33) u50 50),Z5746,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6670 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3488,Z7690,Z3488,Z3488⟩⟩,⟨⟨(R u32 Z1210 32),Z5093,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u37 Z1980 37),Z5863,(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨Z2822,Z6864,Z2822,Z2822⟩,⟨Z3665,Z7829,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z321 u3 3) u5 5) 7),Z3881,(R u7 (R (R Z321 u3 3) u5 5) 7),(R u7 (R (R Z321 u3 3) u5 5) 7)⟩,⟨Z1411,Z5351,Z1411,Z1411⟩,⟨Z2226,(R Z6330 u77 77),Z2226,Z2226⟩,⟨Z3109,(R Z7444 u77 77),Z3109,Z3109⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4553,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1575 32),Z5583,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),Z6518,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7534,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1016,Z4862,Z1016,Z1016⟩,⟨Z1796,Z5779,Z1796,Z1796⟩,⟨Z2647,Z6765,Z2647,Z2647⟩,⟨Z3515,Z7714,Z3515,Z3515⟩⟩,⟨⟨(R u96 Z1247 96),Z5143,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2028 u71 71),Z5974,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2866,(R Z7306 u77 77),Z2866,Z2866⟩,Z3756⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4033,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1450 96),Z5391,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),Z6359,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3155,(R Z7469 u77 77),Z3155,Z3155⟩⟩,⟨⟨(R Z775 u71 71),Z4641,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u96 Z1607 96),Z5658,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),Z6560,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3337,Z7562,Z3337,Z3337⟩⟩,⟨⟨(R u85 Z1077 85),Z4921,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1851,Z5807,Z1851,Z1851⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6792 u77 77),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3577,Z7739,Z3577,Z3577⟩⟩,⟨⟨Z1314,Z5186,Z1314,Z1314⟩,⟨(R u112 Z2065 112),Z6024,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,Z7355,Z2984,Z2984⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3816,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R Z1331 u10 10),Z5211,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u112 Z2074 112),Z6239,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2989,Z7360,Z2989,Z2989⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4121,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1458 96),Z5407,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z6366,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3165,(R (R Z7474 u77 77) u116 116),Z3165,Z3165⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4693,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1631 32),Z5678,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2430 112),Z6576,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3359,Z7579,Z3359,Z3359⟩⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z5001,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨(R Z1867 u116 116),Z5813,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2764,Z6799,Z2764,Z2764⟩,⟨Z3595,Z7751,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z161,Z3842,Z161,Z161⟩,⟨Z1360,Z5260,Z1360,Z1360⟩,⟨Z2144,Z6282,Z2144,Z2144⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7402 u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4249,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u85 Z1510 85),Z5478,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2302,Z6408,Z2302,Z2302⟩,⟨Z3210,Z7491,Z3210,Z3210⟩⟩,⟨⟨Z924,Z4757,Z924,Z924⟩,⟨(R u96 Z1654 96),Z5727,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),Z6640,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3439,Z7604,Z3439,Z3439⟩⟩,⟨⟨(R u85 Z1175 85),Z5065,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 (R u6 Z1934 6) 37),Z5836,(R u37 (R u6 Z1934 6) 37),(R u37 (R u6 Z1934 6) 37)⟩,⟨Z2786,Z6836,Z2786,Z2786⟩,⟨Z3644,Z7790,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3868,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1398,Z5291,Z1398,Z1398⟩,⟨Z2200,(R Z6307 u77 77),Z2200,Z2200⟩,⟨Z3067,(R Z7421 u77 77),Z3067,Z3067⟩⟩,⟨⟨Z628,Z4413,Z628,Z628⟩,⟨(R u96 Z1549 96),Z5547,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2346 u77 77) u101 101),Z6446,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3260,Z7520,Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4816,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1759 u97 97),Z5751,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2507 113),Z6684,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,Z7695,Z3496,Z3496⟩⟩,⟨⟨(R u32 Z1219 32),Z5111,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u37 (R u7 Z1992 7) 37),Z5869,(R u37 (R u7 Z1992 7) 37),(R u37 (R u7 Z1992 7) 37)⟩,⟨(R Z2834 u115 115),(R Z7293 u77 77),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3699,(R Z7836 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u7 (R u6 Z354 6) 7),Z3886,(R u7 (R u6 Z354 6) 7),(R u7 (R u6 Z354 6) 7)⟩,⟨(R u32 Z1420 32),Z5368,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2231,(R Z6340 u77 77),Z2231,Z2231⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7450 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u7 Z738 7),Z4589,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u32 Z1580 32),Z5603,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),Z6532,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3321,(R Z7546 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z1027,Z4875,Z1027,Z1027⟩,⟨Z1818,Z5786,Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R Z6779 u77 77),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3539,(R Z7720 u116 116),Z3539,Z3539⟩⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5152,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2038 48),Z5992,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2891 u116 116),Z7313,(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3821,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1337,Z5225,Z1337,Z1337⟩,⟨Z2084,Z6252,Z2084,Z2084⟩,⟨(R Z2993 u121 121),Z7380,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z518,Z4181,Z518,Z518⟩,⟨Z1476,Z5411,Z1476,Z1476⟩,⟨(R u112 Z2269 112),(R Z6378 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3180,(R (R Z7478 u77 77) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4713,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),Z5684,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z6584,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3385,Z7584,Z3385,Z3385⟩⟩,⟨⟨(R Z1117 u21 21),Z5027,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 Z1873 37),Z5823,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2773,Z6804,Z2773,Z2773⟩,⟨Z3615,(R Z7756 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z185,Z3852,Z185,Z185⟩,⟨Z1376,Z5264,Z1376,Z1376⟩,⟨(R u74 Z2166 74),Z6290,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3032,(R Z7407 u77 77),Z3032,Z3032⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4293,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1521 32),Z5501,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u37 Z2310 37),Z6416,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3224,Z7496,Z3224,Z3224⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4768,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),Z5733,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),Z6648,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3447,Z7615,Z3447,Z3447⟩⟩,⟨⟨(R u85 Z1187 85),Z5069,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z1971 u101 101),Z5854,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2797,Z6843,Z2797,Z2797⟩,⟨Z3651,(R Z7820 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3873,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨Z1403,Z5304,Z1403,Z1403⟩,⟨Z2208,(R Z6314 u77 77),Z2208,Z2208⟩,⟨(R Z3099 u116 116),(R Z7437 u77 77),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4477,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5563,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z6500,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7525 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z996,Z4840,Z996,Z996⟩,⟨(R (R Z1763 u66 66) u97 97),Z5763,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2555 113),Z6696,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3503,Z7700,Z3503,Z3503⟩⟩,⟨⟨(R u96 Z1235 96),Z5127,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u7 Z1997 7),(R Z5930 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2839 u115 115),(R Z7298 u77 77),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3706,Z7851,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z372,Z3989,Z372,Z372⟩,⟨(R u32 Z1430 32),Z5372,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2236,(R Z6348 u77 77),Z2236,Z2236⟩,⟨Z3141,(R (R Z7455 u77 77) u116 116),Z3141,Z3141⟩⟩,⟨⟨(R u7 Z742 7),Z4609,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u96 Z1600 96),Z5628,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R Z6546 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3325,Z7550,Z3325,Z3325⟩⟩,⟨⟨(R Z1038 u116 116),Z4902,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1834,Z5792,Z1834,Z1834⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z6784 u77 77),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,⟨Z3560,Z7727,Z3560,Z3560⟩⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z5167,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2045 48),Z6004,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,Z7318,Z2959,Z2959⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨Z152,Z3825,Z152,Z152⟩,⟨(R u74 Z1341 74),Z5231,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2110,Z6266,Z2110,Z2110⟩,⟨(R Z2997 u121 121),(R Z7386 u116 116),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4209,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1488 u21 21),Z5416,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2279 112),Z6392,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3189,(R Z7482 u77 77),Z3189,Z3189⟩⟩,⟨⟨Z883,Z4729,Z883,Z883⟩,⟨(R u96 Z1646 96),Z5704,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),Z6594,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3427,Z7588,Z3427,Z3427⟩⟩,⟨⟨(R u85 Z1128 85),Z5057,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z5827,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨Z2777,Z6811,Z2777,Z2777⟩,⟨Z3619,Z7777,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3857,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1383,Z5269,Z1383,Z1383⟩,⟨(R u74 Z2171 74),(R Z6295 u77 77),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7412 u77 77),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R Z591 u10 10),Z4349,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1531 32),Z5526,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,(R Z6428 u116 116),Z2314,Z2314⟩,⟨Z3234,Z7500,Z3234,Z3234⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4775,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1730,Z5743,Z1730,Z1730⟩,⟨(R u112 Z2480 112),(R Z6660 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3454,Z7629,Z3454,Z3454⟩⟩,⟨⟨Z1201,Z5077,Z1201,Z1201⟩,⟨(R (R Z1975 u70 70) u101 101),Z5860,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6850 u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3660,Z7826,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3878,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1408,Z5309,Z1408,Z1408⟩,⟨Z2219,(R Z6324 u77 77),Z2219,Z2219⟩,⟨(R Z3104 u116 116),(R Z7441 u77 77),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u6 Z680 6),Z4517,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1572,Z5576,Z1572,Z1572⟩,⟨(R u48 Z2361 48),(R Z6512 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7530,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1011,Z4857,Z1011,Z1011⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5767,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2574 u116 116),Z6708,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3510,Z7704,Z3510,Z3510⟩⟩,⟨⟨(R u96 Z1242 96),Z5140,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z5969 u77 77),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2852,(R Z7303 u77 77),Z2852,Z2852⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z4013,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u96 Z1444 96),Z5387,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2240,Z6352,Z2240,Z2240⟩,⟨(R Z3152 u121 121),(R Z7459 u77 77),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4629,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1604 96),Z5649,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),Z6552,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3331,(R Z7554 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u85 Z1070 85),Z4910,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1845,Z5801,Z1845,Z1845⟩,⟨Z2749,(R Z6789 u77 77),Z2749,Z2749⟩,⟨Z3572,Z7736,Z3572,Z3572⟩⟩,⟨⟨Z1307,Z5183,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z6012,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7343,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨Z157,Z3829,Z157,Z157⟩,⟨(R u74 Z1350 74),Z5253,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6274,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3006,Z7397,Z3006,Z3006⟩⟩,⟨⟨Z544,Z4233,Z544,Z544⟩,⟨(R u85 Z1501 85),Z5459,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2286 112),Z6400,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3194,(R Z7486 u77 77),Z3194,Z3194⟩⟩,⟨⟨(R Z907 u50 50),Z4740,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1650 96),Z5720,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2466 48),(R Z6632 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3433,Z7596,Z3433,Z3433⟩⟩,⟨⟨(R Z1147 u70 70),Z5061,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 (R u6 Z1928 6) 37),Z5831,(R u37 (R u6 Z1928 6) 37),(R u37 (R u6 Z1928 6) 37)⟩,⟨Z2782,Z6830,Z2782,Z2782⟩,⟨Z3635,Z7781,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3862,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1394,Z5281,Z1394,Z1394⟩,⟨(R u74 Z2182 74),(R Z6299 u77 77),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3052,(R (R Z7417 u77 77) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z605 74),Z4389,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1535 32),Z5538,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2342 u101 101),Z6438,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3252,(R Z7516 u116 116),Z3252,Z3252⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4780,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5747,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R Z6672 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3489,(R Z7691 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u32 Z1212 32),Z5097,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u37 (R u7 Z1981 7) 37),Z5864,(R u37 (R u7 Z1981 7) 37),(R u37 (R u7 Z1981 7) 37)⟩,⟨Z2823,Z6865,Z2823,Z2823⟩,⟨Z3666,Z7830,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z322 u3 3) u5 5) 7),Z3882,(R u7 (R (R Z322 u3 3) u5 5) 7),(R u7 (R (R Z322 u3 3) u5 5) 7)⟩,⟨Z1412,Z5360,Z1412,Z1412⟩,⟨Z2227,(R Z6332 u77 77),Z2227,Z2227⟩,⟨Z3115,(R Z7446 u77 77),Z3115,Z3115⟩⟩,⟨⟨Z724,Z4569,Z724,Z724⟩,⟨(R u32 Z1576 32),Z5585,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),Z6520,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3317,Z7535,Z3317,Z3317⟩⟩,⟨⟨Z1017,Z4868,Z1017,Z1017⟩,⟨(R (R Z1812 u97 97) u115 115),Z5780,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2648,Z6766,Z2648,Z2648⟩,⟨Z3528,Z7715,Z3528,Z3528⟩⟩,⟨⟨Z1250,Z5144,Z1250,Z1250⟩,⟨(R (R Z2029 u71 71) u101 101),Z5978,(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z2876,Z7307,Z2876,Z2876⟩,Z3758⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4037,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1451 96),Z5393,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z6360,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3156 u121 121),(R Z7470 u77 77),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z777,Z4645,Z777,Z777⟩,⟨(R u96 Z1608 96),Z5661,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),Z6564,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,Z7563,Z3339,Z3339⟩⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z4926,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨Z1857,Z5809,Z1857,Z1857⟩,⟨(R (R Z2756 u50 50) u53 53),Z6793,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3579,Z7740,Z3579,Z3579⟩⟩,⟨⟨Z1316,Z5189,Z1316,Z1316⟩,⟨(R u112 Z2067 112),Z6026,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2985,(R Z7356 u116 116),Z2985,Z2985⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3817,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1333 u10 10),Z5213,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2076 112),Z6242,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2990,Z7361,Z2990,Z2990⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4129,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1466,Z5408,Z1466,Z1466⟩,⟨(R u48 Z2259 48),Z6367,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3167,(R (R Z7475 u77 77) u116 116),Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4697,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1632 32),Z5679,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2431 112),(R Z6578 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3372,Z7581,Z3372,Z3372⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5003,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R Z1868 u116 116),Z5814,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2768,(R Z6800 u116 116),Z2768,Z2768⟩,⟨Z3596,Z7752,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3847,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1362,Z5261,Z1362,Z1362⟩,⟨(R Z2159 u10 10),Z6284,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7404 u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4277,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1515 u77 77),Z5479,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u37 Z2303 37),Z6410,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3211,Z7492,Z3211,Z3211⟩⟩,⟨⟨Z927,Z4759,Z927,Z927⟩,⟨(R u96 Z1655 96),Z5728,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),Z6642,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3443,(R Z7612 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u85 Z1178 85),Z5066,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u6 Z1943 6),Z5837,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2787,Z6838,Z2787,Z2787⟩,⟨Z3645,Z7793,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3869,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1400,Z5293,Z1400,Z1400⟩,⟨Z2203,(R Z6308 u77 77),Z2203,Z2203⟩,⟨Z3075,(R Z7422 u77 77),Z3075,Z3075⟩⟩,⟨⟨Z634,Z4417,Z634,Z634⟩,⟨(R u96 Z1556 96),Z5560,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6448,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3261,Z7521,Z3261,Z3261⟩⟩,⟨⟨Z989,Z4818,Z989,Z989⟩,⟨(R (R Z1760 u66 66) u97 97),Z5757,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z6686,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩,⟨Z3498,Z7696,Z3498,Z3498⟩⟩,⟨⟨(R u32 Z1221 32),Z5114,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u37 (R u7 Z1993 7) 37),Z5870,(R u37 (R u7 Z1993 7) 37),(R u37 (R u7 Z1993 7) 37)⟩,⟨(R Z2835 u115 115),(R Z7294 u77 77),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3701,(R Z7842 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u7 (R u6 Z356 6) 7),Z3977,(R u7 (R u6 Z356 6) 7),(R u7 (R u6 Z356 6) 7)⟩,⟨(R u32 Z1424 32),Z5369,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2232,(R Z6342 u77 77),Z2232,Z2232⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7451 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u7 Z739 7),Z4593,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u32 Z1581 32),Z5621,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),Z6534,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3322,Z7547,Z3322,Z3322⟩⟩,⟨⟨Z1029,Z4878,Z1029,Z1029⟩,⟨Z1821,Z5787,Z1821,Z1821⟩,⟨(R u113 Z2712 113),(R Z6780 u77 77),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3555,(R Z7722 u116 116),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5160,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2039 48),Z5994,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2892 u116 116),(R Z7314 u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3822,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1338,Z5226,Z1338,Z1338⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6254,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2994 u121 121),Z7382,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z519,Z4193,Z519,Z519⟩,⟨Z1482,Z5413,Z1482,Z1482⟩,⟨(R u112 Z2273 112),(R Z6380 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,(R Z7479 u77 77),Z3181,Z3181⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4717,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1643 96),Z5692,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),Z6586,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3388,Z7585,Z3388,Z3388⟩⟩,⟨⟨(R u85 Z1122 85),Z5028,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5824,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z2774,Z6805,Z2774,Z2774⟩,⟨Z3616,(R Z7757 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,⟨Z1380,Z5265,Z1380,Z1380⟩,⟨Z2167,Z6292,Z2167,Z2167⟩,⟨Z3035,(R Z7408 u77 77),Z3035,Z3035⟩⟩,⟨⟨Z565,Z4305,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5505,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2311,Z6422,Z2311,Z2311⟩,⟨Z3225,Z7497,Z3225,Z3225⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4769,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,⟨(R u112 Z2477 112),Z6650,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3449,Z7617,Z3449,Z3449⟩⟩,⟨⟨(R u85 Z1189 85),Z5070,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5855,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2807,Z6846,Z2807,Z2807⟩,⟨Z3654,(R Z7821 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u6 (R Z270 u5 5) 6),Z3874,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨Z1404,Z5305,Z1404,Z1404⟩,⟨Z2209,(R Z6316 u77 77),Z2209,Z2209⟩,⟨(R Z3100 u116 116),(R (R Z7438 u77 77) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4481,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5564,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),Z6506,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7527,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z999,Z4848,Z999,Z999⟩,⟨Z1765,Z5764,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6698,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,Z7701,Z3505,Z3505⟩⟩,⟨⟨(R u96 Z1236 96),Z5133,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2009,Z5934,Z2009,Z2009⟩,⟨Z2840,(R Z7300 u77 77),Z2840,Z2840⟩,Z3708⟩⟩,⟨⟨⟨Z398,Z3993,Z398,Z398⟩,⟨(R u32 Z1431 32),Z5374,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2237,Z6349,Z2237,Z2237⟩,⟨Z3145,(R Z7456 u77 77),Z3145,Z3145⟩⟩,⟨⟨Z743,Z4613,Z743,Z743⟩,⟨(R u96 Z1601 96),Z5629,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R Z6547 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3326,Z7551,Z3326,Z3326⟩⟩,⟨⟨(R Z1039 u116 116),Z4903,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1839,Z5794,Z1839,Z1839⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z6786 u77 77),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,⟨Z3561,Z7729,Z3561,Z3561⟩⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5171,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2047 48),(R Z6006 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,Z7319,Z2962,Z2962⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨Z153,Z3826,Z153,Z153⟩,⟨Z1342,Z5236,Z1342,Z1342⟩,⟨(R (R Z2131 u73 73) u97 97),Z6268,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2998,Z7390,Z2998,Z2998⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4217,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1490 u21 21),Z5417,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2280 112),Z6396,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3191,(R Z7483 u77 77),Z3191,Z3191⟩⟩,⟨⟨Z897,Z4733,Z897,Z897⟩,⟨(R u96 Z1647 96),Z5706,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),Z6596,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3428,Z7590,Z3428,Z3428⟩⟩,⟨⟨(R u85 Z1130 85),Z5058,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z5828,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨Z2778,Z6816,Z2778,Z2778⟩,⟨Z3620,Z7778,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3859,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1388,Z5271,Z1388,Z1388⟩,⟨(R u74 Z2172 74),(R Z6296 u77 77),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3048 u121 121),(R Z7413 u77 77),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4353,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1532 32),Z5529,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u37 Z2315 37),Z6432,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3235,Z7512,Z3235,Z3235⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4776,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5744,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R Z6664 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3456,Z7631,Z3456,Z3456⟩⟩,⟨⟨(R u32 Z1203 32),Z5083,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1976 u70 70),Z5861,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6851,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3661,Z7827,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3879,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1409,Z5312,Z1409,Z1409⟩,⟨Z2223,(R (R Z6326 u77 77) u116 116),Z2223,Z2223⟩,⟨Z3105,(R Z7442 u77 77),Z3105,Z3105⟩⟩,⟨⟨(R Z694 u10 10),Z4521,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1573 32),Z5577,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),Z6514,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7532,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1014,Z4858,Z1014,Z1014⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5773,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2645,Z6712,Z2645,Z2645⟩,⟨Z3512,(R Z7712 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u96 Z1244 96),Z5141,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2026 u71 71) u101 101),(R Z5970 u77 77),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2864,(R Z7304 u77 77),Z2864,Z2864⟩,Z3719⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4017,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u96 Z1445 96),Z5388,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2241,Z6357,Z2241,Z2241⟩,⟨(R Z3153 u121 121),(R Z7460 u77 77),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z773 u77 77),Z4633,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1605 96),Z5651,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),Z6554,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3333,(R Z7556 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4912,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1846,Z5803,Z1846,Z1846⟩,⟨Z2750,(R Z6790 u77 77),Z2750,Z2750⟩,⟨Z3574,Z7737,Z3574,Z3574⟩⟩,⟨⟨Z1311,Z5184,Z1311,Z1311⟩,⟨(R u112 Z2061 112),Z6014,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7344,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨Z158,Z3830,Z158,Z158⟩,⟨(R u74 Z1352 74),Z5257,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2136,Z6276,Z2136,Z2136⟩,⟨Z3009,(R Z7398 u77 77),Z3009,Z3009⟩⟩,⟨⟨Z545,Z4237,Z545,Z545⟩,⟨(R u85 Z1503 85),Z5472,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2287 112),Z6405,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3206,(R Z7487 u77 77),Z3206,Z3206⟩⟩,⟨⟨(R Z908 u50 50),Z4746,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1651 96),Z5723,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2467 48),Z6634,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3434,Z7598,Z3434,Z3434⟩⟩,⟨⟨Z1148,Z5062,Z1148,Z1148⟩,⟨(R u37 Z1930 37),Z5832,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2783,Z6832,Z2783,Z2783⟩,⟨Z3639,(R Z7782 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3863,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1395,Z5283,Z1395,Z1395⟩,⟨Z2183,(R Z6300 u77 77),Z2183,Z2183⟩,⟨Z3054,(R Z7418 u77 77),Z3054,Z3054⟩⟩,⟨⟨Z616,Z4397,Z616,Z616⟩,⟨(R u96 Z1546 96),Z5540,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6440,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3254,Z7517,Z3254,Z3254⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4782,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1749,Z5748,Z1749,Z1749⟩,⟨(R u112 Z2485 112),Z6674,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3491,Z7692,Z3491,Z3491⟩⟩,⟨⟨(R u32 Z1215 32),Z5100,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u37 Z1988 37),Z5865,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2827,Z6877,Z2827,Z2827⟩,⟨Z3668,Z7831,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z323 u3 3) u5 5) 7),Z3883,(R u7 (R (R Z323 u3 3) u5 5) 7),(R u7 (R (R Z323 u3 3) u5 5) 7)⟩,⟨Z1413,Z5362,Z1413,Z1413⟩,⟨Z2228,(R Z6334 u77 77),Z2228,Z2228⟩,⟨Z3121,(R (R Z7447 u77 77) u116 116),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z735 7),Z4573,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u32 Z1577 32),Z5586,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),Z6524,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3318,Z7536,Z3318,Z3318⟩⟩,⟨⟨Z1018,Z4870,Z1018,Z1018⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5782,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6768,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3531,Z7716,Z3531,Z3531⟩⟩,⟨⟨Z1254,Z5145,Z1254,Z1254⟩,⟨Z2030,Z5980,Z2030,Z2030⟩,⟨(R Z2887 u116 116),Z7309,(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4041,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1452 96),Z5394,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z6362,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3157 u121 121),(R Z7471 u77 77),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4673,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1627 32),Z5662,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2411 48),Z6566,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3351,Z7565,Z3351,Z3351⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4932,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1859,Z5810,Z1859,Z1859⟩,⟨(R (R Z2757 u50 50) u53 53),Z6795,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3589,(R Z7748 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z1325,Z5192,Z1325,Z1325⟩,⟨(R u112 Z2070 112),Z6028,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2986,Z7357,Z2986,Z2986⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1335,Z5217,Z1335,Z1335⟩,⟨Z2079,Z6244,Z2079,Z2079⟩,⟨Z2991,Z7378,Z2991,Z2991⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4153,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1472,Z5409,Z1472,Z1472⟩,⟨(R u48 Z2260 48),Z6373,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3175,(R (R Z7476 u77 77) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4701,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1633 32),Z5681,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2432 112),(R Z6580 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3378,(R Z7582 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z1095,Z5007,Z1095,Z1095⟩,⟨(R Z1869 u116 116),Z5815,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2769,Z6801,Z2769,Z2769⟩,⟨Z3613,Z7753,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3848,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1374,Z5262,Z1374,Z1374⟩,⟨(R Z2162 u10 10),Z6286,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7405 u77 77) u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z561 u73 73),Z4281,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1519,Z5480,Z1519,Z1519⟩,⟨(R u37 Z2304 37),Z6412,(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3222,Z7494,Z3222,Z3222⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4760,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1656 96),Z5730,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),Z6644,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3445,Z7613,Z3445,Z3445⟩⟩,⟨⟨Z1181,Z5067,Z1181,Z1181⟩,⟨Z1962,Z5849,Z1962,Z1962⟩,⟨Z2795,Z6839,Z2795,Z2795⟩,⟨Z3647,(R Z7818 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u6 Z265 6),Z3870,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨Z1401,Z5298,Z1401,Z1401⟩,⟨Z2204,(R Z6309 u77 77),Z2204,Z2204⟩,⟨Z3077,(R Z7434 u77 77),Z3077,Z3077⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4433,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z5561,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),Z6494,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3262,Z7522,Z3262,Z3262⟩⟩,⟨⟨Z992,Z4821,Z992,Z992⟩,⟨(R (R Z1761 u66 66) u97 97),Z5758,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2553 113),Z6688,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,Z7698,Z3500,Z3500⟩⟩,⟨⟨(R u96 Z1229 96),Z5116,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1994,Z5871,Z1994,Z1994⟩,⟨(R Z2836 u115 115),(R Z7296 u77 77),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3703,Z7845,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u7 (R u6 Z357 6) 7),Z3981,(R u7 (R u6 Z357 6) 7),(R u7 (R u6 Z357 6) 7)⟩,⟨(R u32 Z1425 32),Z5370,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2233,(R Z6344 u77 77),Z2233,Z2233⟩,⟨Z3133,(R Z7452 u77 77),Z3133,Z3133⟩⟩,⟨⟨Z740,Z4601,Z740,Z740⟩,⟨(R u32 Z1582 32),Z5622,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),Z6536,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3323,Z7548,Z3323,Z3323⟩⟩,⟨⟨Z1036,Z4882,Z1036,Z1036⟩,⟨Z1822,Z5788,Z1822,Z1822⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z6782 u77 77),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,⟨Z3557,Z7723,Z3557,Z3557⟩⟩,⟨⟨Z1281,Z5163,Z1281,Z1281⟩,⟨(R u48 Z2041 48),Z5996,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,Z7316,Z2946,Z2946⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u74 Z1339 74),Z5227,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6258,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2995 u121 121),(R Z7383 u116 116),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z522,Z4197,Z522,Z522⟩,⟨Z1485,Z5414,Z1485,Z1485⟩,⟨(R u112 Z2274 112),Z6384,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3182,(R Z7480 u77 77),Z3182,Z3182⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4721,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1644 96),Z5696,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z6588,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,Z7586,Z3424,Z3424⟩⟩,⟨⟨(R u85 Z1125 85),Z5053,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z5825,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨Z2775,Z6807,Z2775,Z2775⟩,⟨Z3617,Z7760,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z187,Z3855,Z187,Z187⟩,⟨Z1381,Z5266,Z1381,Z1381⟩,⟨(R u74 Z2169 74),(R Z6293 u77 77),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3044,(R Z7409 u77 77),Z3044,Z3044⟩⟩,⟨⟨(R Z588 u10 10),Z4333,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1523 32),Z5508,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u37 Z2312 37),Z6424,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3229,Z7498,Z3229,Z3229⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4773,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨(R u112 Z2478 112),Z6652,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3451,Z7623,Z3451,Z3451⟩⟩,⟨⟨Z1192,Z5071,Z1192,Z1192⟩,⟨(R (R Z1973 u70 70) u101 101),Z5856,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6847,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3656,Z7823,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z3875,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨Z1406,Z5306,Z1406,Z1406⟩,⟨Z2212,(R Z6321 u77 77),Z2212,Z2212⟩,⟨Z3101,(R Z7439 u77 77),Z3101,Z3101⟩⟩,⟨⟨Z671,Z4493,Z671,Z671⟩,⟨(R u96 Z1561 96),Z5572,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),Z6508,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7528,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1005,Z4850,Z1005,Z1005⟩,⟨Z1770,Z5765,Z1770,Z1770⟩,⟨(R u113 Z2557 113),Z6700,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,Z7702,Z3506,Z3506⟩⟩,⟨⟨(R u96 Z1238 96),Z5137,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2020,Z5942,Z2020,Z2020⟩,⟨Z2841,(R (R Z7301 u77 77) u116 116),Z2841,Z2841⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z4001,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u32 Z1432 32),Z5381,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2238,Z6350,Z2238,Z2238⟩,⟨Z3147,(R Z7457 u77 77),Z3147,Z3147⟩⟩,⟨⟨Z747,Z4617,Z747,Z747⟩,⟨(R u96 Z1602 96),Z5631,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),(R Z6548 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3327,(R Z7552 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z1040 u116 116),Z4904,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1843,Z5798,Z1843,Z1843⟩,⟨Z2734,(R (R Z6787 u77 77) u116 116),Z2734,Z2734⟩,⟨Z3564,Z7734,Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5173,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2048 48),(R Z6008 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,Z7321,Z2965,Z2965⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨Z154,Z3827,Z154,Z154⟩,⟨(R u74 Z1343 74),Z5242,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6270 u116 116),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2999,Z7392,Z2999,Z2999⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4221,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u85 Z1497 85),Z5453,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2281 112),Z6397,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3192,(R Z7484 u77 77),Z3192,Z3192⟩⟩,⟨⟨(R Z905 u50 50),Z4734,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1648 96),Z5707,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),Z6600,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3430,Z7593,Z3430,Z3430⟩⟩,⟨⟨Z1134,Z5059,Z1134,Z1134⟩,⟨Z1924,Z5829,Z1924,Z1924⟩,⟨Z2780,Z6817,Z2780,Z2780⟩,⟨Z3632,Z7779,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3860,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1389,Z5272,Z1389,Z1389⟩,⟨(R u74 Z2177 74),(R Z6297 u77 77),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7414 u77 77),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u74 Z594 74),Z4361,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1533 32),Z5531,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,Z6433,Z2327,Z2327⟩,⟨Z3236,Z7513,Z3236,Z3236⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4778,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5745,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R Z6668 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3460,Z7688,Z3460,Z3460⟩⟩,⟨⟨(R u32 Z1209 32),Z5091,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z5862,Z1977,Z1977⟩,⟨Z2821,Z6852,Z2821,Z2821⟩,⟨Z3663,Z7828,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 Z320 7),Z3880,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨Z1410,Z5326,Z1410,Z1410⟩,⟨Z2225,(R (R Z6328 u77 77) u116 116),Z2225,Z2225⟩,⟨Z3108,(R Z7443 u77 77),Z3108,Z3108⟩⟩,⟨⟨(R u74 Z716 74),Z4533,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1574 32),Z5580,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),Z6516,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7533 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1015,Z4860,Z1015,Z1015⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5778,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2646,(R Z6764 u77 77),Z2646,Z2646⟩,⟨Z3514,Z7713,Z3514,Z3514⟩⟩,⟨⟨(R u96 Z1245 96),Z5142,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2027 u71 71) u101 101),(R Z5971 u77 77),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2865,(R Z7305 u77 77),Z2865,Z2865⟩,Z3724⟩⟩,⟨⟨⟨(R Z405 u70 70),Z4029,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1446 96),Z5389,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),Z6358,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3154 u121 121),(R (R Z7468 u77 77) u116 116),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4637,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1606 96),Z5652,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),Z6556,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3335,Z7560,Z3335,Z3335⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4916,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨Z1848,Z5805,Z1848,Z1848⟩,⟨Z2754,(R Z6791 u77 77),Z2754,Z2754⟩,⟨Z3575,Z7738,Z3575,Z3575⟩⟩,⟨⟨Z1312,Z5185,Z1312,Z1312⟩,⟨(R u112 Z2064 112),Z6020,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7353,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨Z159,Z3831,Z159,Z159⟩,⟨(R u74 Z1353 74),Z5258,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2139,Z6278,Z2139,Z2139⟩,⟨Z3018,(R Z7400 u77 77),Z3018,Z3018⟩⟩,⟨⟨Z548,Z4241,Z548,Z548⟩,⟨Z1505,Z5473,Z1505,Z1505⟩,⟨Z2295,Z6406,Z2295,Z2295⟩,⟨Z3207,(R Z7488 u77 77),Z3207,Z3207⟩⟩,⟨⟨Z920,Z4751,Z920,Z920⟩,⟨(R u96 Z1652 96),Z5724,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2468 48),Z6636,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3436,Z7600,Z3436,Z3436⟩⟩,⟨⟨(R u7 Z1167 7),Z5063,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u37 (R u6 Z1931 6) 37),Z5833,(R u37 (R u6 Z1931 6) 37),(R u37 (R u6 Z1931 6) 37)⟩,⟨Z2784,(R Z6833 u116 116),Z2784,Z2784⟩,⟨Z3641,(R Z7784 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3864,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1396,Z5287,Z1396,Z1396⟩,⟨Z2189,(R Z6305 u77 77),Z2189,Z2189⟩,⟨Z3055,(R Z7419 u77 77),Z3055,Z3055⟩⟩,⟨⟨Z621,Z4401,Z621,Z621⟩,⟨(R u96 Z1547 96),Z5541,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2344 u77 77),Z6442,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3255,Z7518,Z3255,Z3255⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4788,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1750,Z5749,Z1750,Z1750⟩,⟨(R u112 Z2487 112),Z6676,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3493,Z7693,Z3493,Z3493⟩⟩,⟨⟨(R u32 Z1216 32),Z5104,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u37 Z1989 37),Z5866,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2828,Z6880,Z2828,Z2828⟩,⟨Z3670,Z7832,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z326 u3 3) u5 5) 7),Z3884,(R u7 (R (R Z326 u3 3) u5 5) 7),(R u7 (R (R Z326 u3 3) u5 5) 7)⟩,⟨(R u32 Z1414 32),Z5363,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2229,(R Z6336 u77 77),Z2229,Z2229⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7448 u77 77),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z736,Z4577,Z736,Z736⟩,⟨(R u32 Z1578 32),Z5597,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),Z6526,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3319,Z7537,Z3319,Z3319⟩⟩,⟨⟨Z1021,Z4871,Z1021,Z1021⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5784,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6769,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3536,Z7717,Z3536,Z3536⟩⟩,⟨⟨Z1255,Z5146,Z1255,Z1255⟩,⟨(R u48 Z2032 48),Z5986,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2888 u116 116),Z7310,(R Z2888 u116 116),(R Z2888 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4045,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1456 96),Z5398,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z6364,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3158,(R Z7472 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4685,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1628 32),Z5671,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2428 112),Z6568,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3352,Z7566,Z3352,Z3352⟩⟩,⟨⟨(R u85 Z1083 85),Z4941,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1865 u116 116),Z5811,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6796,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3591,Z7749,Z3591,Z3591⟩⟩,⟨⟨(R Z1328 u10 10),Z5197,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2071 112),(R Z6234 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2987,Z7358,Z2987,Z2987⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33594 ok33594)
