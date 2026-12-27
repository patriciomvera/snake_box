import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s35416 : Store4 := (node (node (node (node (node (node (lf 303117) (lf 3359103) (lf 303117) (lf 303117)) (node (lf 135252682408119) (lf 9372026940224896368670) (lf 135252682408119) (lf 135252682408119)) (node (lf 134705007206611) (lf 9371909876321398472788) (lf 134705007206611) (lf 134705007206611)) (node (lf 132507192107241) (lf 801730896981164054) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1515673) (lf 9298122862643030704144) (lf 1515673) (lf 1515673)) (node (lf 12684992669) (lf 9297969755648862617644) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357895706) (lf 141303082745878) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9372063017957968232630) (lf 9002920919765170602010) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 98967590600869) (lf 7600770212876601507868) (lf 98967590600869) (lf 98967590600869)) (node (lf 116561924391109) (lf 7896161322331974303790) (lf 116561924391109) (lf 116561924391109)) (node (lf 1056863) (lf 107756703236129) (lf 1056863) (lf 1056863)) (node (lf 139104664527037) (lf 9076870031144286797860) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3288703017) (lf 9150566931048665137180) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132676) (lf 9298077849736501100602) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250187) (lf 1126027460996972648) (lf 16846250187) (lf 16846250187)) (lf 3424553))) (node (node (node (lf 3020038157) (lf 9371630615761105649680) (lf 3020038157) (lf 3020038157)) (node (lf 12416524441) (lf 8855256902879259574312) (lf 12416524441) (lf 12416524441)) (node (lf 7986667603) (lf 9372063002007264231514) (lf 7986667603) (lf 7986667603)) (node (lf 16309182643) (lf 130849265991702) (lf 16309182643) (lf 16309182643))) (node (node (lf 981886983952629915) (lf 6641539518842936737816) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325103) (lf 9298086849239174463532) (lf 12819325103) (lf 12819325103)) (node (lf 8191345281055680184474) (lf 882794047985975322) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554777) (lf 9076870025646728658970) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 128104984289445) (lf 9371702679952213475356) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101532535098593321028) (lf 9372080992216517935150) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1826977) (lf 882803388063301665) (lf 1826977) (lf 1826977)) (node (lf 115457138711704186097745982) (lf 1071964470836232230) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1466419) (lf 6862972508620426952734) (lf 1466419) (lf 1466419)) (node (lf 122059751022794) (lf 9298239979323086733370) (lf 122059751022794) (lf 122059751022794)) (node (lf 130307900154029) (lf 738667307118805004) (lf 130307900154029) (lf 130307900154029)) (lf 3440961))) (node (node (node (lf 918828892453732493) (lf 7526983229984559317008) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8254873627) (lf 9150512894450206359592) (lf 8254873627) (lf 8254873627)) (node (lf 5973385289) (lf 137449759055994) (lf 5973385289) (lf 5973385289)) (node (lf 136905641074869) (lf 8781388854094412939290) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8117414157133615939724) (lf 6862972505321892069400) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499745) (lf 7600869301964008489006) (lf 499745) (lf 499745)) (node (lf 16980353243) (lf 1071945232335880218) (lf 16980353243) (lf 16980353243)) (node (lf 140204713140467) (lf 7748434241857140441124) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 90673421238059478307602444) (lf 7379517370382741323804) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129207314800843) (lf 9371783759039157452854) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577798375) (lf 1157552660737228868) (lf 16577798375) (lf 16577798375)) (node (lf 2105599) (lf 1126015363751493670) (lf 2105599) (lf 2105599))) (node (node (lf 64325524299827) (lf 7527109338470707314718) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948559) (lf 9371927884122838220872) (lf 16174948559) (lf 16174948559)) (node (lf 69276682272814) (lf 8781388846397831544844) (lf 69276682272814) (lf 69276682272814)) (lf 3359067))) (node (node (node (lf 14295670937) (lf 9371729694952907980816) (lf 14295670937) (lf 14295670937)) (node (lf 4094124085) (lf 6641611587432091074604) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 1098966829160628236) (lf 1794139) (lf 1794139)) (node (lf 136905775538391) (lf 7748434236359582302234) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1318945) (lf 9371864807339775852568) (lf 1318945) (lf 1318945)) (node (lf 2105533) (lf 9297996778346138517550) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 909817295487451172) (lf 8523604047) (lf 8523604047)) (node (lf 68727732084797) (lf 9002920925262728740900) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 61026184060967) (lf 7896107269240841109532) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114897932) (lf 9150548930943806783542) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915945) (lf 1157555959674814538) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408153) (lf 8707908145663846449220) (lf 3408153) (lf 3408153))) (node (node (lf 1499191) (lf 8855364983772758523934) (lf 1499191) (lf 1499191)) (node (lf 133605361377491) (lf 9298276018015710412876) (lf 133605361377491) (lf 133605361377491)) (node (lf 9372026984762366017710) (lf 8707664920497642422284) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3506545)))) (node (node (node (node (lf 1253521) (lf 3473791) (lf 1253521) (lf 1253521)) (node (lf 8120639543) (lf 6715398561528040243240) (lf 8120639543) (lf 8120639543)) (node (lf 16443416787) (lf 8855419057754612645974) (lf 16443416787) (lf 16443416787)) (node (lf 9445818464107209818288) (lf 1044925280483049494) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 50029859676187) (lf 9372062961325334003728) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 7527109346167288709164) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 141303619682326) (lf 121510733373595) (lf 121510733373595)) (node (lf 2039929) (lf 8781596019677272358938) (lf 2039929) (lf 2039929))) (node (node (lf 30239724216359) (lf 8855148809891132719132) (lf 30239724216359) (lf 30239724216359)) (node (lf 5839118409) (lf 8855401021365870575662) (lf 5839118409) (lf 5839118409)) (node (lf 1056861) (lf 111061479538726) (lf 1056861) (lf 1056861)) (node (lf 9445872513900345131196) (lf 909824986230177830) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7583703081) (lf 9372062967922403770396) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 9371873833230728282170) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 1108015261510713452) (lf 68727060930605) (lf 68727060930605)) (lf 3457325))) (node (node (node (lf 42334217707533) (lf 7379400270195359711248) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094124083) (lf 8043618178033072422952) (lf 4094124083) (lf 4094124083)) (node (lf 103367511432038939215151126) (lf 9372081028500401651824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867061) (lf 882803388063301654) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 33537051025421) (lf 7822131139562495524888) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292319) (lf 9298122878036193493036) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 909811795781828634) (lf 6241869909) (lf 6241869909)) (node (lf 9445854497302812229816) (lf 801730896981180452) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1044936280432255140) (lf 8043555121041219354652) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14564270277) (lf 9371783757939645825076) (lf 14564270277) (lf 14564270277)) (node (lf 1810593) (lf 945853789087875122) (lf 1810593) (lf 1810593)) (node (lf 140204578889919) (lf 945866977925742630) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 3892756531) (lf 9297942726354516951070) (lf 3892756531) (lf 3892756531)) (node (lf 5436465229) (lf 9371864833728054919240) (lf 5436465229) (lf 5436465229)) (node (lf 139104127393965) (lf 693631310979350540) (lf 139104127393965) (lf 139104127393965)) (lf 3547567))) (node (node (node (lf 5301985311) (lf 8855148803294062952464) (lf 5301985311) (lf 5301985311)) (node (lf 138001394393243) (lf 9298113868637915480104) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973286937) (lf 738667307118895116) (lf 5973286937) (lf 5973286937)) (node (lf 1117027414004367540) (lf 801725399423041562) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 52228882915351) (lf 9371729699350954491928) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056825) (lf 7600878309163263246382) (lf 1056825) (lf 1056825)) (node (lf 14832803997) (lf 1157559254988521498) (lf 14832803997) (lf 14832803997)) (node (lf 139105067163835) (lf 9002812838871671652388) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 103915460010125) (lf 8855256896282189807644) (lf 103915460010125) (lf 103915460010125)) (node (lf 128657491853515) (lf 9298059833138968330294) (lf 128657491853515) (lf 128657491853515)) (node (lf 66528037642313) (lf 1098986072023400516) (lf 66528037642313) (lf 66528037642313)) (node (lf 3416479) (lf 1108013059601661990) (lf 3416479) (lf 3416479))) (node (node (lf 12416622771) (lf 8043618172535514284062) (lf 12416622771) (lf 12416622771)) (node (lf 14027432081) (lf 9372081006510169096264) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735783) (lf 882782497342275596) (lf 140203907735783) (lf 140203907735783)) (lf 3375457))) (node (node (node (lf 14228553880) (lf 9297978747454954586128) (lf 14228553880) (lf 14228553880)) (node (lf 4094074909) (lf 9297942734051098345516) (lf 4094074909) (lf 4094074909)) (node (lf 51133398212635) (lf 88521021014038) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204444672183) (lf 9224173762259030786074) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270353) (lf 8855419023669752184856) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 8855337970971087274030) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 945846092506480676) (lf 14967070927) (lf 14967070927)) (node (lf 68727329366109) (lf 8707809048879858073636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 909359) (lf 9371864809538799108124) (lf 909359) (lf 909359)) (node (lf 121509793849541) (lf 9150666024534118629430) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789159081) (lf 1044950569250865185) (lf 132506789159081) (lf 132506789159081)) (lf 3522841)) (node (node (lf 30239992635415) (lf 8043735266125826129950) (lf 30239992635415) (lf 30239992635415)) (node (lf 133055538446547) (lf 9150548944137946316878) (lf 133055538446547) (lf 133055538446547)) (node (lf 9372022478413690945710) (lf 8707908114877520871436) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3424633)))) (node (node (node (node (lf 1646745) (lf 5829855753602429288464) (lf 1646745) (lf 1646745)) (node (lf 8120639529) (lf 7895990182247599030312) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 9372026971011221946454) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846332147) (lf 1107975676205760534) (lf 16846332147) (lf 16846332147))) (node (node (lf 49481915793435) (lf 6862891440528599253016) (lf 49481915793435) (lf 49481915793435)) (node (lf 8523341883) (lf 9371783753541599313964) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356811) (lf 738678859909857306) (lf 138003676356811) (lf 138003676356811)) (node (lf 66528440295513) (lf 8781695098869074690074) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3624255527) (lf 6715371533333206204444) (lf 3624255527) (lf 3624255527)) (node (lf 704584) (lf 9150566940944269787182) (lf 704584) (lf 704584)) (node (lf 729121) (lf 141302814277670) (lf 729121) (lf 729121)) (node (lf 2089087) (lf 1071954575231434790) (lf 2089087) (lf 2089087))) (node (node (lf 11879702673) (lf 7822176178857304195102) (lf 11879702673) (lf 11879702673)) (node (lf 7449731147) (lf 9371900854828492554298) (lf 7449731147) (lf 7449731147)) (node (lf 68177238007852) (lf 1157559260625666158) (lf 68177238007852) (lf 68177238007852)) (lf 3424567))) (node (node (node (lf 95118293082253) (lf 8855139796094808195088) (lf 95118293082253) (lf 95118293082253)) (node (lf 67624059232283) (lf 7896107275837910876200) (lf 67624059232283) (lf 67624059232283)) (node (lf 122060287959250) (lf 141300398063649) (lf 122060287959250) (lf 122060287959250)) (node (lf 68177774944308) (lf 1071986461069115414) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 85837127663781805736280076) (lf 9297870665461944008728) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 9298140892434703007788) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 945840592800858138) (lf 6241820749) (lf 6241820749)) (node (lf 69827377979483) (lf 1044925280483065892) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 475180) (lf 7600842270470639566876) (lf 475180) (lf 475180)) (node (lf 1663051) (lf 9298239976024551850036) (lf 1663051) (lf 1663051)) (node (lf 2105553) (lf 1157554858552557618) (lf 2105553) (lf 2105553)) (node (lf 9445881521099733975230) (lf 1098989367538040870) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 133603213631667) (lf 7379517371482252951582) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448841) (lf 9371873840927309676616) (lf 5436448841) (lf 5436448841)) (node (lf 1135037413930401964) (lf 9076491715581447454732) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3391821))) (node (node (node (lf 1187857) (lf 7895963147455695224848) (lf 1187857) (lf 1187857)) (node (lf 138001260109979) (lf 9298122875837170237480) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885015) (lf 882794047046451212) (lf 16711885015) (lf 16711885015)) (node (lf 69827109511255) (lf 1044919782924927002) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 4228112407) (lf 9371765728147973521432) (lf 4228112407) (lf 4228112407)) (node (lf 1564861) (lf 9150404811357684154414) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1157562553523453978) (lf 1826911) (lf 1826911)) (node (lf 9372081034555501134042) (lf 7748515306650433257508) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 846773498580074636) (lf 7600896313666168111132) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928820162635) (lf 7896134305132256542774) (lf 59928820162635) (lf 59928820162635)) (node (lf 65978214719560) (lf 1126007669787672644) (lf 65978214719560) (lf 65978214719560)) (node (lf 3490053) (lf 1108015258624950310) (lf 3490053) (lf 3490053))) (node (node (lf 134702322573477) (lf 9371783745845017919518) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 9371900864724097204300) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 1062926485121449996) (lf 140203907735727) (lf 140203907735727)) (lf 3490145))) (node (node (node (lf 47830836387863) (lf 7896044212248988041232) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 7379508371979579588652) (lf 8389107741) (lf 8389107741)) (node (lf 52232909840411) (lf 97867339808790) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310421719) (lf 8707745992987516633114) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1319057) (lf 6198817663272125448220) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 9298077843139431333934) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 1157554857613033508) (lf 17114587351) (lf 17114587351)) (node (lf 114852675792889672658288700) (lf 9224317882944665042980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15973351599) (lf 7896161312436369653788) (lf 15973351599) (lf 15973351599)) (node (lf 121509793849485) (lf 9372062982216054931510) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080992019110232232) (lf 1157559258746617938) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3473693)) (node (node (lf 65424633159703) (lf 8855401012569777553438) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 9298239990318203011150) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856946225) (lf 882790193923571734) (lf 62129856946225) (lf 62129856946225)) (lf 3539321)))) (node (node (node (node (lf 13490266265) (lf 6862873421732043227152) (lf 13490266265) (lf 13490266265)) (node (lf 12416639129) (lf 9371729708147047514152) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 9150666044325327929434) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 111055640772630) (lf 16577880275) (lf 16577880275))) (node (node (lf 120409073885339) (lf 8043483061248158040088) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 9150503889449974857772) (lf 4228243487) (lf 4228243487)) (node (lf 120410684874907) (lf 801729254693158938) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950812216) (lf 8781713113267584204826) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 57728185999399) (lf 7822176177757792567324) (lf 57728185999399) (lf 57728185999399)) (node (lf 5973286981) (lf 9298239972726016966702) (lf 5973286981) (lf 5973286981)) (node (lf 1827037) (lf 141303619682342) (lf 1827037) (lf 1827037)) (node (lf 69826975227999) (lf 909834881834975270) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 16174686381) (lf 6641602572536254922782) (lf 16174686381) (lf 16174686381)) (node (lf 909391) (lf 9150566947541339553850) (lf 909391) (lf 909391)) (node (lf 132507057873101) (lf 1157560360539963508) (lf 132507057873101) (lf 132507057873101)) (lf 3506491))) (node (node (node (lf 94568470151309) (lf 6420178585559972954128) (lf 94568470151309) (lf 94568470151309)) (node (lf 67624193450011) (lf 9371864816135868874792) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401685) (lf 141303216980001) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576213) (lf 7453223280784909303834) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14832345243) (lf 7822194189957278826520) (lf 14832345243) (lf 14832345243)) (node (lf 516129) (lf 9372026947921477763116) (lf 516129) (lf 516129)) (node (lf 6241755165) (lf 1157552657918656538) (lf 6241755165) (lf 6241755165)) (node (lf 69277555056730) (lf 1107975676205776932) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 3020201997) (lf 9297942725255005323292) (lf 3020201997) (lf 3020201997)) (node (lf 6040436811) (lf 7896044233139708969014) (lf 6040436811) (lf 6040436811)) (node (lf 1990887) (lf 1157562555134066738) (lf 1990887) (lf 1990887)) (node (lf 1056895) (lf 1062964968028782630) (lf 1056895) (lf 1056895))) (node (node (lf 133053390684339) (lf 8043600158137004769310) (lf 133053390684339) (lf 133053390684339)) (node (lf 5436416017) (lf 9150548940839411433544) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574767) (lf 7231862344203410636812) (lf 69826572574767) (lf 69826572574767)) (lf 3424597))) (node (node (node (lf 114910844559501) (lf 8043555114444149587984) (lf 114910844559501) (lf 114910844559501)) (node (lf 1126004373065261210) (lf 9298239969427482083368) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 1157540562351046668) (lf 14564368537) (lf 14564368537)) (node (lf 69277286588502) (lf 1107970178647638042) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 104464343359642) (lf 8043618169236979400728) (lf 104464343359642) (lf 104464343359642)) (node (lf 2105535) (lf 7600896323561772761134) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 801730896981164065) (lf 6376087583) (lf 6376087583)) (node (lf 9298289549712696230074) (lf 7748542328248197529636) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1062952877763625100) (lf 8855274910680699322396) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 7896161326730020814902) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803303) (lf 1044946175029739594) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440913) (lf 1108019656671526950) (lf 3440913) (lf 3440913))) (node (node (lf 12685058213) (lf 8043699237328807100446) (lf 12685058213) (lf 12685058213)) (node (lf 6040485971) (lf 9298140910026889052236) (lf 6040485971) (lf 6040485971)) (node (lf 140203773452495) (lf 1125976880844161036) (lf 140203773452495) (lf 140203773452495)) (lf 3408241))) (node (node (node (lf 1261038684137005078) (lf 9371783738148436525072) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16980091067) (lf 7896017206044386557996) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 141301337702422) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204310192311) (lf 9224254827052323602458) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3557105701) (lf 6715326497336932417564) (lf 3557105701) (lf 3557105701)) (node (lf 5704884293) (lf 8855364992568851546158) (lf 5704884293) (lf 5704884293)) (node (lf 17114587295) (lf 1157560355171254308) (lf 17114587295) (lf 17114587295)) (node (lf 139105067245757) (lf 8781713118765142343716) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1450033) (lf 8855401011470265925660) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 9298059835337991585850) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846266603) (lf 1157554862176436328) (lf 16846266603) (lf 16846266603)) (lf 3408159)) (node (node (lf 135802505322675) (lf 9150566932148176764958) (lf 135802505322675) (lf 135802505322675)) (node (lf 12544308438262711230532) (lf 8043744303011894837332) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 111225898279995991999184944) (lf 1071941381091704854) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3441021))))) (node (node (node (node (node (lf 565261) (lf 3383707) (lf 565261) (lf 565261)) (node (lf 3825655861) (lf 9372062969021915398174) (lf 3825655861) (lf 3825655861)) (node (lf 14832804051) (lf 9298239993616737894484) (lf 14832804051) (lf 14832804051)) (node (lf 132507192107185) (lf 882795691481792534) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1777817) (lf 9298140877041540218896) (lf 1777817) (lf 1777817)) (node (lf 16980091053) (lf 9371756731943835041836) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439179) (lf 130852689133590) (lf 121510733439179) (lf 121510733439179)) (node (lf 9150697582724241866934) (lf 9076707896060143026202) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11544101029) (lf 7822131141761518780444) (lf 11544101029) (lf 11544101029)) (node (lf 13691846853) (lf 9150539919346505515054) (lf 13691846853) (lf 13691846853)) (node (lf 778273) (lf 107762944606246) (lf 778273) (lf 778273)) (node (lf 139104664395965) (lf 9224443983734231646244) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3288702993) (lf 9298140883638609985564) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 9371864826031473524794) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1126030764565946570) (lf 1157562558757945448) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 3457321))) (node (node (node (lf 5167521805) (lf 5829873768000938803216) (lf 5167521805) (lf 5167521805)) (node (lf 16711622825) (lf 9150404808059149271080) (lf 16711622825) (lf 16711622825)) (node (lf 5839151127) (lf 9372081016405773746266) (lf 5839151127) (lf 5839151127)) (node (lf 9224480056519836713138) (lf 134148203528214) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119859250954395) (lf 6862900447727854010392) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819325087) (lf 9371873825534146887724) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675162) (lf 882790198017556506) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456473) (lf 9224443978236673507354) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416524453) (lf 6641602571436743295004) (lf 12416524453) (lf 12416524453)) (node (lf 128107132035269) (lf 9371765743541136310324) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810649) (lf 882803394304573490) (lf 1810649) (lf 1810649)) (node (lf 115457138711701987074490430) (lf 1098986069003108390) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 32439284441139) (lf 7600842271570151194654) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978771065200842) (lf 9372026955618059157562) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 139104396091597) (lf 76968364261388) (lf 139104396091597) (lf 139104396091597)) (lf 3473729))) (node (node (node (lf 3154370577) (lf 7822131135164449013776) (lf 3154370577) (lf 3154370577)) (node (lf 94905178124558541550665754) (lf 9298086847040151207976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 88520081457164) (lf 8120901717) (lf 8120901717)) (node (lf 139104664330421) (lf 9002749782979330211866) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 7379481339386699038744) (lf 1302559) (lf 1302559)) (node (lf 1056829) (lf 7822230230848925761582) (lf 1056829) (lf 1056829)) (node (lf 14832853149) (lf 1071941382367461402) (lf 14832853149) (lf 14832853149)) (node (lf 140204713140459) (lf 8560090981101837107236) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 97318390243469) (lf 7822239228152575868956) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173398221003) (lf 7896107283534492270646) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577847527) (lf 1062957275004371012) (lf 16577847527) (lf 16577847527)) (node (lf 2105597) (lf 1062977062656868390) (lf 2105597) (lf 2105597))) (node (node (lf 64324987412517) (lf 7600896314765679738910) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448465) (lf 9298239987019668127816) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735787) (lf 9076536751577721241612) (lf 140203907735787) (lf 140203907735787)) (lf 3391835))) (node (node (node (lf 14295670941) (lf 6862999522521609830416) (lf 14295670941) (lf 14295670941)) (node (lf 4094124077) (lf 6862972516317008347180) (lf 4094124077) (lf 4094124077)) (node (lf 51133398278219) (lf 1157559254048997388) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775538359) (lf 8560090975604278968346) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 270367) (lf 7896134288639582126104) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 9371783754641110941742) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 909817293339967524) (lf 6375989279) (lf 6375989279)) (node (lf 68727732019293) (lf 9076707901557701165092) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 385063) (lf 8043681221830785957916) (lf 385063) (lf 385063)) (node (lf 114912724082885) (lf 9298122883533751631926) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608430249) (lf 1157559258209747018) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424537) (lf 9076861041537218084932) (lf 3424537) (lf 3424537))) (node (node (lf 31339772796967) (lf 9298086841542593069086) (lf 31339772796967) (lf 31339772796967)) (node (lf 119861130461395) (lf 9372062994310682837068) (lf 119861130461395) (lf 119861130461395)) (node (lf 8855513644349823500462) (lf 9076599801972504543244) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539313)))) (node (node (node (node (lf 1384593) (lf 3506559) (lf 1384593) (lf 1384593)) (node (lf 3825639449) (lf 7379481348182792060968) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 9371927891819419615318) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445818464106941382832) (lf 1062939679260966934) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738724379) (lf 9372080975723843518480) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 8043618180232095678508) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139035) (lf 141303753916438) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528440393833) (lf 9002956948562189631514) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29689901285415) (lf 9150296715071022415900) (lf 29689901285415) (lf 29689901285415)) (node (lf 5772001352) (lf 9150548926545760272430) (lf 5772001352) (lf 5772001352)) (node (lf 761889) (lf 141300800765990) (lf 761889) (lf 761889)) (node (lf 9445872513900345000124) (lf 945853783786012710) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7583703057) (lf 9372080982320913285148) (lf 7583703057) (lf 7583703057)) (node (lf 5436465227) (lf 7896161328929044070458) (lf 5436465227) (lf 5436465227)) (node (lf 62129722466349) (lf 1157560360003092588) (lf 62129722466349) (lf 62129722466349)) (lf 3391797))) (node (node (node (lf 5167620109) (lf 7600761199080276983824) (lf 5167620109) (lf 5167620109)) (node (lf 33539064487963) (lf 9297996775047603634216) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804250415315) (lf 9372081032898448162936) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528305913909) (lf 945863679390810134) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478020867438799962124) (lf 7895918115857467949080) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 17114325175) (lf 9371909854331165917228) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 1157536165243994138) (lf 6241869901) (lf 6241869901)) (node (lf 9445854497302006923448) (lf 882795691481808932) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3959808045) (lf 9297933718055750565916) (lf 3959808045) (lf 3959808045)) (node (lf 15638012101) (lf 9371864822732938641460) (lf 15638012101) (lf 15638012101)) (node (lf 1777873) (lf 1157540564901183538) (lf 1777873) (lf 1777873)) (node (lf 140204578824415) (lf 1044946171204288550) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 102816619602099) (lf 6862999530218191224862) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465225) (lf 8855365006862502707272) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063399416012) (lf 6567734521552385032204) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3457353))) (node (node (node (lf 5234737168) (lf 9297870661063897497616) (lf 5234737168) (lf 5234737168)) (node (lf 105015911276699) (lf 9371900844932887904296) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901657) (lf 738678858970333196) (lf 8120901657) (lf 8120901657)) (node (lf 1135041812513849524) (lf 882790193923670042) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 4228112411) (lf 7379517368183718068248) (lf 4228112411) (lf 4228112411)) (node (lf 401441) (lf 7822239238048180518958) (lf 401441) (lf 401441)) (node (lf 16980353229) (lf 1107974029354909722) (lf 16980353229) (lf 16980353229)) (node (lf 139105067032763) (lf 9076599815166644076580) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 130304812884133) (lf 9371765730346996776988) (lf 130304812884133) (lf 130304812884133)) (node (lf 128657491869899) (lf 9371846809433940754486) (lf 128657491869899) (lf 128657491869899)) (node (lf 66528037642281) (lf 1157559257807093828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424517) (lf 1126027458379579430) (lf 3424517) (lf 3424517))) (node (node (lf 103915996995749) (lf 8855274911780210950174) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948553) (lf 8855365009061525962828) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058063) (lf 909804095509151756) (lf 132507192058063) (lf 132507192058063)) (lf 3408225))) (node (node (node (lf 14228553884) (lf 9371765723749927010320) (lf 14228553884) (lf 14228553884)) (node (lf 8389107765) (lf 9371729710346070769708) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978075) (lf 141297579147286) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905775440087) (lf 7453367395972985421850) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1319071) (lf 9372026936926361485336) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 9150485876150976970798) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 1157552658589745188) (lf 17114587355) (lf 17114587355)) (node (lf 68727329366077) (lf 8781596025174830497828) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7449468967) (lf 7896134290838605381660) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871749) (lf 9298239977124063477814) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835670185) (lf 1157552661676752978) (lf 136904835670185) (lf 136904835670185)) (lf 3375389)) (node (node (lf 65424633258023) (lf 8855392005370522796062) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 9371909873022863589454) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 9076861010750892507148) (lf 1974385) (lf 1974385)) (lf 3449251)))) (node (node (node (node (lf 1646761) (lf 6346364587667236257808) (lf 1646761) (lf 1646761)) (node (lf 8120639513) (lf 8855220874082240544808) (lf 8120639513) (lf 8120639513)) (node (lf 14832804037) (lf 9298276023513268551766) (lf 14832804037) (lf 14832804037)) (node (lf 16443662547) (lf 1125990074983677974) (lf 16443662547) (lf 16443662547))) (node (node (lf 49481915809819) (lf 7379400274593406222360) (lf 49481915809819) (lf 49481915809819)) (node (lf 4228309039) (lf 7600977387255553949740) (lf 4228309039) (lf 4228309039)) (node (lf 122610245001371) (lf 88521021112346) (lf 122610245001371) (lf 122610245001371)) (node (lf 66528440295481) (lf 9003056027753991962650) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1384489) (lf 6862945485923151052828) (lf 1384489) (lf 1384489)) (node (lf 704590) (lf 9298140893534214635566) (lf 704590) (lf 704590)) (node (lf 1056849) (lf 129749620146209) (lf 1056849) (lf 1056849)) (node (lf 69827243729007) (lf 1098976173398310950) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 16174686383) (lf 7895963155152276619294) (lf 16174686383) (lf 16174686383)) (node (lf 647243) (lf 8043744288718243676218) (lf 647243) (lf 647243)) (node (lf 61579966644268) (lf 1157560360137310318) (lf 61579966644268) (lf 61579966644268)) (lf 3522871))) (node (node (node (lf 112710479126669) (lf 9371648630159615164432) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228341811) (lf 8855337967672552390696) (lf 4228341811) (lf 4228341811)) (node (lf 1108007568621101266) (lf 141300800765985) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 65978550091828) (lf 738675003834531866) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 10478164998020239958028) (lf 9371657641756916432920) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516157) (lf 9371927868729675431980) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 1157540563290570778) (lf 8389369941) (lf 8389369941)) (node (lf 69827377979451) (lf 1062939679260983332) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 475182) (lf 7822203199355556839452) (lf 475182) (lf 475182)) (node (lf 50033081294923) (lf 9372026952319524274228) (lf 50033081294923) (lf 50033081294923)) (node (lf 1712289) (lf 1157555958064201778) (lf 1712289) (lf 1712289)) (node (lf 9445881521099197104318) (lf 1107996566926999590) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 102266796671155) (lf 7600878300367170224158) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965261) (lf 8855392028460266979400) (lf 7583965261) (lf 7583965261)) (node (lf 1135039063399170220) (lf 9224065668171392303116) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3457357))) (node (node (node (lf 10035389090458612408332) (lf 9297915697060171284496) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 855787295844221082) (lf 9371909852132142661672) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564384921) (lf 882782501436162060) (lf 14564384921) (lf 14564384921)) (node (lf 69827109511223) (lf 1062934181702844442) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6375596055) (lf 7379535382582227583000) (lf 6375596055) (lf 6375596055)) (node (lf 1564857) (lf 9297978763947629002798) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 90162503909409) (lf 6376087639) (lf 6376087639)) (node (lf 9372081034555501134010) (lf 8781532974780047196196) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1062952877965025444) (lf 7822257242551085383708) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928551710789) (lf 9150512902146787754038) (lf 59928551710789) (lf 59928551710789)) (node (lf 65978214719528) (lf 1157562556342026308) (lf 65978214719528) (lf 65978214719528)) (node (lf 3514795) (lf 1099009158747635750) (lf 3514795) (lf 3514795))) (node (node (lf 16443154611) (lf 7896107270340352737310) (lf 16443154611) (lf 16443154611)) (node (lf 50033618231379) (lf 8855401037858544992332) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507191861423) (lf 1071933684510408716) (lf 132507191861423) (lf 132507191861423)) (lf 3514795))) (node (node (node (lf 47832447000599) (lf 8043618164838932889616) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 7527082324569524437036) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195803) (lf 141299189956630) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204310421687) (lf 8781532969282489057306) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1351717) (lf 6346391615862070296604) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 9371864819434403758126) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 1071946878649925665) (lf 14967038111) (lf 14967038111)) (node (lf 114852675792889672121417788) (lf 8781695104366632828964) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 130854635831471) (lf 8043735265026314502172) (lf 130854635831471) (lf 130854635831471)) (node (lf 130305886871693) (lf 9372080996614564446262) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117020816129196200) (lf 1157560358258262098) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3490077)) (node (node (lf 93696104730989123407855638) (lf 9298122870339612098590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544200349672429731908) (lf 9372026966613175435342) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 62129722695761) (lf 909811792090447894) (lf 62129722695761) (lf 62129722695761)) (lf 3375485)))) (node (node (node (node (lf 109962438312080) (lf 7600743184681767469072) (lf 109962438312080) (lf 109962438312080)) (node (lf 16711622839) (lf 7379517376979811090472) (lf 16711622839) (lf 16711622839)) (node (lf 5973401683) (lf 9298239996915272777818) (lf 5973401683) (lf 5973401683)) (node (lf 16577880243) (lf 115454224154646) (lf 16577880243) (lf 16577880243))) (node (node (lf 120409073901723) (lf 6198817661073102192664) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 9298077842039919706156) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855771) (lf 801725404724740122) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955258445145505848) (lf 9003074042152501477402) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10920940896786848227366) (lf 7895963154052764991516) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7047028805) (lf 9372026949020989390894) (lf 7047028805) (lf 7047028805)) (node (lf 1827033) (lf 141303753916454) (lf 1827033) (lf 1827033)) (node (lf 69826975227967) (lf 945863679390810150) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11879653521) (lf 6862963501421172195358) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967755) (lf 9298140900131284402234) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873069) (lf 1157562559563251828) (lf 132507057873069) (lf 132507057873069)) (lf 3522875))) (node (node (node (lf 112160656195725) (lf 6641539514444890226704) (lf 112160656195725) (lf 112160656195725)) (node (lf 3959840795) (lf 7822347321140702724136) (lf 3959840795) (lf 3959840795)) (node (lf 5973401673) (lf 141303619682337) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576181) (lf 7748371185964799000602) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 121506572230797) (lf 7895981166252251250712) (lf 121506572230797) (lf 121506572230797)) (node (lf 1056831) (lf 9298276000423524368428) (lf 1056831) (lf 1056831)) (node (lf 8389369885) (lf 1062938033081122842) (lf 8389369885) (lf 8389369885)) (node (lf 69277555056698) (lf 1125990074983694372) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 7315234853) (lf 6862999529118679597084) (lf 7315234853) (lf 7315234853)) (node (lf 120410416455883) (lf 8043618185729653817398) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990891) (lf 909834887673495620) (lf 1990891) (lf 1990891)) (node (lf 1056893) (lf 1071972167417741350) (lf 1056893) (lf 1056893))) (node (node (lf 133053390700723) (lf 9297978755151535980574) (lf 133053390700723) (lf 133053390700723)) (node (lf 7583965201) (lf 9298122893429356281928) (lf 7583965201) (lf 7583965201)) (node (lf 62129856700463) (lf 7453223273088327909388) (lf 62129856700463) (lf 62129856700463)) (lf 3490133))) (node (node (node (lf 936845490254913676) (lf 9371720687753653223440) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1126003273486450842) (lf 9372026945722454507560) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711885001) (lf 1062926485121409036) (lf 16711885001) (lf 16711885001)) (node (lf 69277286588470) (lf 1125984577425555482) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 999903581619609754) (lf 8855274908481676066840) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1548473) (lf 8043618181331607306286) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 801730902282879012) (lf 6376054863) (lf 6376054863)) (node (lf 9372076526007534436538) (lf 8560199067492894195748) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8707709976289488437388) (lf 9150422815860589019164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 9298113876334496874550) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 1157552661139882058) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457297) (lf 1126034055449444390) (lf 3457297) (lf 3457297))) (node (node (lf 16443220149) (lf 9371864810638310735902) (lf 16443220149) (lf 16443220149)) (node (lf 6040502355) (lf 9371927886321861476428) (lf 6040502355) (lf 6040502355)) (node (lf 140203773452463) (lf 7231925394598193938444) (lf 140203773452463) (lf 140203773452463)) (lf 3441009))) (node (node (node (lf 10330573028833030774806) (lf 9298059812248247402512) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685058221) (lf 8043591158634331406380) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 127554154201110) (lf 67626072629275) (lf 67626072629275)) (node (lf 135805189939383) (lf 7748542322750639390746) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3557138469) (lf 6862900449926877265948) (lf 3557138469) (lf 3557138469)) (node (lf 46184589230149) (lf 9150512897748741242926) (lf 46184589230149) (lf 46184589230149)) (node (lf 778333) (lf 1125990077601628196) (lf 778333) (lf 778333)) (node (lf 139105067180253) (lf 9076861023945032040484) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3288719401) (lf 9298122869240100470812) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629957) (lf 8043699252721969889338) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 1157555961688080488) (lf 15906726091) (lf 15906726091)) (lf 3440927)) (node (node (lf 104465954169010) (lf 9298140884738121613342) (lf 104465954169010) (lf 104465954169010)) (node (lf 119311307530437) (lf 8855401042256591503444) (lf 119311307530437) (lf 119311307530437)) (node (lf 111225898279995991998988336) (lf 1107970178647539734) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3473789))))) (node (node (node (node (node (lf 565285) (lf 3408255) (lf 565285) (lf 565285)) (node (lf 3825655849) (lf 9372080983420424912926) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 9372026969911710318676) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057856721) (lf 909817289648668694) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269787) (lf 9371927853336512643088) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 9297978762848117375020) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139091) (lf 141303216979990) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372063017957162926262) (lf 8560235090792355086362) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12080971941) (lf 7895918118056491204636) (lf 12080971941) (lf 12080971941)) (node (lf 14228717765) (lf 9298113871936450363438) (lf 14228717765) (lf 14228717765)) (node (lf 761945) (lf 107760797122598) (lf 761945) (lf 761945)) (node (lf 139104127525053) (lf 9224480012531250675748) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7583703085) (lf 9371927859933582409756) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132620) (lf 8043708259921224646714) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1157555961956515948) (lf 1941613) (lf 1941613)) (lf 3506473))) (node (node (node (lf 24740957921293) (lf 6198808649475800924176) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622809) (lf 9297978760649094119464) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 9298276037806919712880) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 135247849373718) (lf 2007157) (lf 2007157))) (node (node (lf 119859250970779) (lf 7379409281792660979736) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325179) (lf 7896161321232462676012) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029609626) (lf 1157532866709061658) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238745) (lf 9224470999834437779482) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 128105521160357) (lf 6862963500321660567580) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027399365) (lf 8043618184630142189620) (lf 14027399365) (lf 14027399365)) (node (lf 1810641) (lf 1157532868319674418) (lf 1810641) (lf 1810641)) (node (lf 140204578889967) (lf 1107993268392067110) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 3624304691) (lf 7895990176750040891422) (lf 3624304691) (lf 3624304691)) (node (lf 130856783577295) (lf 9298276008120105762874) (lf 130856783577295) (lf 130856783577295)) (node (lf 139104396091565) (lf 882782497342144524) (lf 139104396091565) (lf 139104396091565)) (lf 3506497))) (node (node (node (lf 5301854225) (lf 7895918111459421437968) (lf 5301854225) (lf 5301854225)) (node (lf 103916399648923) (lf 9371873823335123632168) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385241) (lf 693631310643806220) (lf 5973385241) (lf 5973385241)) (node (lf 1135043461982863572) (lf 9076536759274302636058) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 2080595991) (lf 7600842268271616311320) (lf 2080595991) (lf 2080595991)) (node (lf 466993) (lf 9297969756748374245422) (lf 466993) (lf 466993)) (node (lf 14832804045) (lf 1157555956453589018) (lf 14832804045) (lf 14832804045)) (node (lf 140204713140443) (lf 8707664933691781955620) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 130304007577765) (lf 7896026204447548293148) (lf 130304007577765) (lf 130304007577765)) (node (lf 119860593524939) (lf 8855337975369133785142) (lf 119860593524939) (lf 119860593524939)) (node (lf 135255904026855) (lf 1157554859760517188) (lf 135255904026855) (lf 135255904026855)) (node (lf 2105593) (lf 1071984262045827110) (lf 2105593) (lf 2105593))) (node (node (lf 11363716799950966136882) (lf 7822257243650597011486) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027432137) (lf 9372026963314640552008) (lf 14027432137) (lf 14027432137)) (node (lf 132507192090831) (lf 9224110704167666089996) (lf 132507192090831) (lf 132507192090831)) (lf 3490139))) (node (node (node (lf 12080873624) (lf 6863008529720864587792) (lf 12080873624) (lf 12080873624)) (node (lf 4094124061) (lf 7600842279266732589100) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978131) (lf 1157560353560641548) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204444672231) (lf 8707664928194223816730) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 270365) (lf 7896161310237346398232) (lf 270365) (lf 270365)) (node (lf 1515681) (lf 7600959373956556062766) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 1157536165915082788) (lf 8523603999) (lf 8523603999)) (node (lf 68727732019261) (lf 9224281854147646013476) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7449468967) (lf 9371846795140289593372) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323595) (lf 9371909859828724056118) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803273) (lf 1157560357721391178) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473689) (lf 9076870052035007725642) (lf 3473689) (lf 3473689))) (node (node (lf 65424767508519) (lf 9371873817837565493278) (lf 65424767508519) (lf 65424767508519)) (node (lf 133055269994707) (lf 9372081008709192351820) (lf 133055269994707) (lf 133055269994707)) (node (lf 9372026984762365821102) (lf 9076680866765797359628) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3375481)))) (node (node (node (node (lf 1646737) (lf 3539327) (lf 1646737) (lf 1646737)) (node (lf 8120639541) (lf 7600842277067709333544) (lf 8120639541) (lf 8120639541)) (node (lf 14564368581) (lf 9150666042126304673878) (lf 14564368581) (lf 14564368581)) (node (lf 9445818463007429755056) (lf 1071946878649925654) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50031738740763) (lf 5829873772398985314328) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 8855274919476792344620) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066955) (lf 137449758998550) (lf 122610245066955) (lf 122610245066955)) (node (lf 66528440393817) (lf 9224317877447106904090) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3087335463) (lf 9297870667660967264284) (lf 3087335463) (lf 3087335463)) (node (lf 5772001352) (lf 9298122879135705120814) (lf 5772001352) (lf 5772001352)) (node (lf 729169) (lf 115459526115366) (lf 729169) (lf 729169)) (node (lf 9445872513899808129212) (lf 1044932977064558630) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11879702701) (lf 6862945487022662680606) (lf 11879702701) (lf 11879702701)) (node (lf 663631) (lf 8043735281518988918842) (lf 663631) (lf 663631)) (node (lf 68726792233005) (lf 1126029660020228204) (lf 68726792233005) (lf 68726792233005)) (lf 3424565))) (node (node (node (lf 5167751181) (lf 7895909104260166680592) (lf 5167751181) (lf 5167751181)) (node (lf 4094124059) (lf 9371783751342576058408) (lf 4094124059) (lf 4094124059)) (node (lf 135804653068499) (lf 88520082333708) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727329169461) (lf 1044942872669356054) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164982626875817996) (lf 8043492068447412797464) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819226783) (lf 8855419034664868462636) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 945840589646340122) (lf 8389369947) (lf 8389369947)) (node (lf 9445854496202495295672) (lf 909817289648685092) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3892690988) (lf 9371720694350722990108) (lf 3892690988) (lf 3892690988)) (node (lf 15638077641) (lf 8855364995867386429492) (lf 15638077641) (lf 15638077641)) (node (lf 2105561) (lf 1044932980890206258) (lf 2105561) (lf 2105561)) (node (lf 140204578824383) (lf 1062960569982205990) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 133602945179827) (lf 8043591150937750011934) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965263) (lf 9150512912042392404040) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063399415980) (lf 8559982881516640485388) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3490121))) (node (node (node (lf 5234868240) (lf 7379454313390888255504) (lf 5234868240) (lf 5234868240)) (node (lf 138001528610995) (lf 8855401018067335692328) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384981) (lf 88520081588236) (lf 14564384981) (lf 14564384981)) (node (lf 1135043461982617780) (lf 909811792090546202) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 6375596059) (lf 7600878297068635340824) (lf 6375596059) (lf 6375596059)) (node (lf 1056817) (lf 7896026214343152943150) (lf 1056817) (lf 1056817)) (node (lf 14832738461) (lf 1157560354500165658) (lf 14832738461) (lf 14832738461)) (node (lf 140204578660539) (lf 9224173767756588924964) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 130303739076749) (lf 7379535384781250838556) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 9371864823832450269238) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 1157560357318737988) (lf 62129453998121) (lf 62129453998121)) (node (lf 3449251) (lf 1071986461069115430) (lf 3449251) (lf 3449251))) (node (node (lf 12685058227) (lf 9150422816960100646942) (lf 12685058227) (lf 12685058227)) (node (lf 14027399313) (lf 9371873843126332932172) (lf 14027399313) (lf 14027399313)) (node (lf 132507192058031) (lf 945832893064986636) (lf 132507192058031) (lf 132507192058031)) (lf 3440993))) (node (node (node (lf 116560313417880) (lf 7527109330774125920272) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094009373) (lf 6715425585324827770924) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 90170758299670) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905775440055) (lf 7748515301152875118618) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1319069) (lf 9372062965723380514840) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 9298059828740921819182) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 1062939679260966945) (lf 14967070879) (lf 14967070879)) (node (lf 114852675792889672658419804) (lf 9002956954059747770404) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12752126127) (lf 8043708243428550230044) (lf 12752126127) (lf 12752126127)) (node (lf 112713566560397) (lf 9372026953419035902006) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621465800) (lf 1157554860700041298) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3391773)) (node (node (lf 65424633258007) (lf 9298113863140357341214) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610195) (lf 9371927887421373104206) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129856946281) (lf 738675003700232214) (lf 62129856946281) (lf 62129856946281)) (lf 3473785)))) (node (node (node (node (lf 13490135185) (lf 6420151563962208682000) (lf 13490135185) (lf 13490135185)) (node (lf 12416639157) (lf 9150368779262130241576) (lf 12416639157) (lf 12416639157)) (node (lf 16443416773) (lf 9372062999808240975958) (lf 16443416773) (lf 16443416773)) (node (lf 16443662515) (lf 97859890626582) (lf 16443662515) (lf 16443662515))) (node (node (lf 102815008792731) (lf 7600761203478323494936) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309023) (lf 8043699245025388494892) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356763) (lf 141297579245594) (lf 138003676356763) (lf 138003676356763)) (node (lf 66528306077785) (lf 9076843004048964386842) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 57727112241189) (lf 7379454319987958022172) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 9371927869829187059758) (lf 1646665) (lf 1646665)) (node (lf 663585) (lf 141303082745894) (lf 663585) (lf 663585)) (node (lf 69827243663455) (lf 1107983372787269670) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 11879686313) (lf 8043537107742221467678) (lf 11879686313) (lf 11879686313)) (node (lf 7449731147) (lf 8855401027962940342330) (lf 7449731147) (lf 7449731147)) (node (lf 68177036410924) (lf 1126030759531855982) (lf 68177036410924) (lf 68177036410924)) (lf 3359035))) (node (node (node (lf 112711552868493) (lf 6198817656675055681552) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341787) (lf 9298059825442386935848) (lf 4228341787) (lf 4228341787)) (node (lf 135254830153943) (lf 141302814277665) (lf 135254830153943) (lf 135254830153943)) (node (lf 68177573347380) (lf 6567779565245240213530) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 10537361549) (lf 6641602569237720039448) (lf 10537361549) (lf 10537361549)) (node (lf 516153) (lf 9150666019036560490540) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 1044919782924886042) (lf 6241820701) (lf 6241820701)) (node (lf 68727731871803) (lf 1071946878649942052) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1417261) (lf 7895990175650529263644) (lf 1417261) (lf 1417261)) (node (lf 5235114059) (lf 9372062981116543303732) (lf 5235114059) (lf 5235114059)) (node (lf 9445732885817342951584) (lf 1157559256599134258) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 9445881518900173848766) (lf 1126010965704917030) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1089973376620331187) (lf 7822239229252087496734) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436448785) (lf 9298113886230101524552) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 738667307253137420) (lf 1957999) (lf 1957999)) (lf 3375445))) (node (node (node (lf 11879456909) (lf 6641602564839673528336) (lf 11879456909) (lf 11879456909)) (node (lf 1126004373065261234) (lf 9298140890235679752232) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564368585) (lf 1157536164304470028) (lf 14564368585) (lf 14564368585)) (node (lf 66528440148023) (lf 1071941381091803162) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52231030431767) (lf 7600896311467144855576) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564849) (lf 9371765740242601426990) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 90168610832420) (lf 6376087631) (lf 6376087631)) (node (lf 9372081034555501002938) (lf 9076680879959936892964) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1062946280693858444) (lf 7896044218846057807900) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 42336231399437) (lf 9298086854736732602422) (lf 42336231399437) (lf 42336231399437)) (node (lf 61579698176040) (lf 1157540566511796298) (lf 61579698176040) (lf 61579698176040)) (node (lf 3547567) (lf 1108016358136594470) (lf 3547567) (lf 3547567))) (node (node (lf 12416622757) (lf 8043681222930297585694) (lf 12416622757) (lf 12416622757)) (node (lf 49483795300435) (lf 9371909871923351961676) (lf 49483795300435) (lf 49483795300435)) (node (lf 140203773485263) (lf 1098955282677284876) (lf 140203773485263) (lf 140203773485263)) (lf 3539297))) (node (node (node (lf 47832447049751) (lf 8855274904083629555728) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 7600869300864496861228) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694859) (lf 107762944606230) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204310323415) (lf 9002893898167406329882) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 29140078370853) (lf 6420178592157042720796) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167980613) (lf 7896134300734210031662) (lf 5167980613) (lf 5167980613)) (node (lf 17114587343) (lf 1157555957124677668) (lf 17114587343) (lf 17114587343)) (node (lf 114852675792886373586534460) (lf 9076843009546522525732) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 130854635831471) (lf 9371900838335818137628) (lf 130854635831471) (lf 130854635831471)) (node (lf 130306155323589) (lf 8043681238323460374586) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117024664621220008) (lf 1126015366369067090) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3522845)) (node (node (lf 93696104730989123407757334) (lf 9371909846634584522782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262711230546) (lf 9372062995410194464846) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129722695729) (lf 945840589646282774) (lf 62129722695729) (lf 62129722695729)) (lf 3391869)))) (node (node (node (node (lf 1155085) (lf 7895891089861657165840) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 7822239234749645635624) (lf 12416622761) (lf 12416622761)) (node (lf 5973401623) (lf 9372026973210245202010) (lf 5973401623) (lf 5973401623)) (node (lf 16846315731) (lf 127550328455190) (lf 16846315731) (lf 16846315731))) (node (node (lf 102265185861787) (lf 6346391613663047041048) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523341855) (lf 9371864818334892130348) (lf 8523341855) (lf 8523341855)) (node (lf 138003407790235) (lf 1157522971104264218) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955257345633878072) (lf 9224434971037418749978) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10920940896786848227364) (lf 8043537106642709839900) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 7047094345) (lf 9298276001523035996206) (lf 7047094345) (lf 7047094345)) (node (lf 1827025) (lf 137449758998566) (lf 1827025) (lf 1827025)) (node (lf 115457138711704186634747966) (lf 1044942872669356070) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 16174686377) (lf 7527046288075924013086) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491851) (lf 9371927876426256826426) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104127639757) (lf 1126035157578367094) (lf 139104127639757) (lf 139104127639757)) (lf 3375425))) (node (node (node (lf 112161729937549) (lf 6862900443329807499280) (lf 112161729937549) (lf 112161729937549)) (node (lf 8254873651) (lf 7896134297435675148328) (lf 8254873651) (lf 8254873651)) (node (lf 8120901719) (lf 134151224172660) (lf 8120901719) (lf 8120901719)) (node (lf 139104933028053) (lf 8560027925209495666714) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12684861581) (lf 8043555118842196099096) (lf 12684861581) (lf 12684861581)) (node (lf 499769) (lf 9372062976718496792620) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 1157554856941944858) (lf 14832853205) (lf 14832853205)) (node (lf 68177976049722) (lf 7231925407792333471780) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 7315365933) (lf 8043591149838238384156) (lf 7315365933) (lf 7315365933)) (node (lf 129206509478091) (lf 9150422830154240180278) (lf 129206509478091) (lf 129206509478091)) (node (lf 16242262246) (lf 1157536168062566468) (lf 16242262246) (lf 16242262246)) (node (lf 1056889) (lf 1098993765584617510) (lf 1056889) (lf 1056889))) (node (node (lf 1482805) (lf 9371765731446508404766) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 9371909869724328706120) (lf 14027448525) (lf 14027448525)) (node (lf 69826438094895) (lf 7748371178268217606156) (lf 69826438094895) (lf 69826438094895)) (lf 3424599))) (node (node (node (lf 12147990681) (lf 7600842263873569800208) (lf 12147990681) (lf 12147990681)) (node (lf 1126004372998078618) (lf 9372062974519473537064) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564270233) (lf 1157554856002420748) (lf 14564270233) (lf 14564270233)) (node (lf 65978684325942) (lf 7231925402294775332890) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 999903581619609754) (lf 9150422813661565763608) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1548465) (lf 8855274920576303972398) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 882795697723179044) (lf 8523604055) (lf 8523604055)) (node (lf 2072701) (lf 8707773020082839044132) (lf 2072701) (lf 2072701))) (node (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 9371900852629469298742) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404841) (lf 1062960573539254346) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490065) (lf 1126035154961088550) (lf 3490065) (lf 3490065))) (node (node (lf 16443154597) (lf 7896134291938117009438) (lf 16443154597) (lf 16443154597)) (node (lf 120410953392339) (lf 9150666036628746534988) (lf 120410953392339) (lf 120410953392339)) (node (lf 140203773255855) (lf 7748434228663000907788) (lf 140203773255855) (lf 140203773255855)) (lf 3457393))) (node (node (node (lf 10330573028833030774806) (lf 9371864802941729341456) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685058205) (lf 8855247897879028072492) (lf 12685058205) (lf 12685058205)) (node (lf 104575551798932480008470554) (lf 141302814277654) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9372063017957968363734) (lf 8560199061995336056858) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 28590255439909) (lf 7379409283991684235292) (lf 28590255439909) (lf 28590255439909)) (node (lf 117111747322053) (lf 9298086850338686091310) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 1157562554194542628) (lf 778329) (lf 778329)) (node (lf 139105067180221) (lf 9224434976534976888868) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3288719377) (lf 9371909845535072895004) (lf 3288719377) (lf 3288719377)) (node (lf 130305886822541) (lf 8855355991966666555450) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846282987) (lf 1157559260223012968) (lf 16846282987) (lf 16846282987)) (lf 3490079)) (node (node (lf 1107989974287311026) (lf 9371927861033094037534) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14564368595) (lf 9150548947436481200212) (lf 14564368595) (lf 14564368595)) (node (lf 111225898279995991730552880) (lf 1125984577425457174) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3506557))))) (node (node (node (node (node (lf 142941075308556) (lf 3441023) (lf 142941075308556) (lf 142941075308556)) (node (lf 3825655833) (lf 6641602578033813061672) (lf 3825655833) (lf 3825655833)) (node (lf 14295916741) (lf 9372081013107238862932) (lf 14295916741) (lf 14295916741)) (node (lf 132507057856689) (lf 945846087204503574) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 32437673631771) (lf 9372026932528314974224) (lf 32437673631771) (lf 32437673631771)) (node (lf 9298010295745849426076) (lf 9371765739143089799212) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003542139083) (lf 134151224066070) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372058511608756486326) (lf 8707809043382299934746) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12081004709) (lf 8043492070646436053020) (lf 12081004709) (lf 12081004709)) (node (lf 14228750533) (lf 9371900848231422787630) (lf 14228750533) (lf 14228750533)) (node (lf 761937) (lf 141300398063654) (lf 761937) (lf 761937)) (node (lf 9445872513900345131228) (lf 882803388063301670) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3288670225) (lf 9372026939125384740892) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898083468) (lf 8855364999165921312826) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 1157559260491448428) (lf 68727060930637) (lf 68727060930637)) (lf 3522857))) (node (node (node (lf 42333143965709) (lf 6862891436130552741904) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 9371765736944066543656) (lf 1531963) (lf 1531963)) (node (lf 7986667543) (lf 9372063014101892137072) (lf 7986667543) (lf 7986667543)) (node (lf 68727597867093) (lf 137447141064726) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1286173) (lf 7600770210677578252312) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 9150548925446248644652) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 909815645750247450) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 9224480007033692536858) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15637749925) (lf 7527046286976412385308) (lf 15637749925) (lf 15637749925)) (node (lf 128107668906181) (lf 9297996781644673400884) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105565) (lf 1157536166854606898) (lf 2105565) (lf 2105565)) (node (lf 140204578889951) (lf 1126007667169984550) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3892740147) (lf 8043564129339985739806) (lf 3892740147) (lf 3892740147)) (node (lf 1712209) (lf 9372062984415078187066) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 6051225687487578062860) (lf 132507057627309) (lf 132507057627309)) (lf 3522881))) (node (node (node (lf 5301985297) (lf 8043492064049366286352) (lf 5301985297) (lf 5301985297)) (node (lf 138001394393267) (lf 7896161319033439420456) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901705) (lf 725164211797442572) (lf 8120901705) (lf 8120901705)) (node (lf 1135043461982863540) (lf 9224110711864247484442) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 34636696870935) (lf 7895990173451506008088) (lf 34636696870935) (lf 34636696870935)) (node (lf 466977) (lf 6863008546213539004462) (lf 466977) (lf 466977)) (node (lf 16980353237) (lf 1098966830100152346) (lf 16980353237) (lf 16980353237)) (node (lf 139105067163867) (lf 8781451909986754379812) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 130304007577741) (lf 8043600157037493141532) (lf 130304007577741) (lf 130304007577741)) (node (lf 128656686547147) (lf 9150485880549023481910) (lf 128656686547147) (lf 128656686547147)) (node (lf 1908841) (lf 1157555959272161348) (lf 1908841) (lf 1908841)) (node (lf 2105585) (lf 1099005860212703270) (lf 2105585) (lf 2105585))) (node (node (lf 11363716799950966136868) (lf 7896044219945569435678) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948557) (lf 9372062992111659581512) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090799) (lf 801717702841647116) (lf 132507192090799) (lf 132507192090799)) (lf 3539291))) (node (node (node (lf 14228357272) (lf 7896026197850478526480) (lf 14228357272) (lf 14228357272)) (node (lf 8389107771) (lf 8855220876281263800364) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278171) (lf 1157562552583929868) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204444672215) (lf 8781451904489196240922) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270361) (lf 9298122867041077215256) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 7896107279136445759534) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 945846087204503585) (lf 14967070935) (lf 14967070935)) (node (lf 68727731888189) (lf 8560235096289913225252) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 7449600047) (lf 8043699236229295472668) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082829) (lf 9371927874227233570870) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 1157562556744679498) (lf 136905372803241) (lf 136905372803241)) (lf 3490073)) (node (node (lf 34638307680295) (lf 7896161313535881281566) (lf 34638307680295) (lf 34638307680295)) (node (lf 133055538430163) (lf 8855401038958056620110) (lf 133055538430163) (lf 133055538430163)) (node (lf 9372026984762097385646) (lf 9076743917160580661260) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3408249)))) (node (node (node (node (lf 1384601) (lf 5756068777307456864272) (lf 1384601) (lf 1384601)) (node (lf 3825541145) (lf 7822203205952626606120) (lf 3825541145) (lf 3825541145)) (node (lf 16443449557) (lf 9298239994716249522262) (lf 16443449557) (lf 16443449557)) (node (lf 16577896691) (lf 1098968476816801814) (lf 16577896691) (lf 16577896691))) (node (node (lf 31887850700827) (lf 6715317487938654404632) (lf 31887850700827) (lf 31887850700827)) (node (lf 4228341791) (lf 9297996777246626889772) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 141304022384662) (lf 122610245066907) (lf 122610245066907)) (node (lf 66528440393785) (lf 8707908122574102265882) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3624206375) (lf 9371657643955939688476) (lf 3624206375) (lf 3624206375)) (node (lf 639048) (lf 9371909855430677545006) (lf 639048) (lf 639048)) (node (lf 1056857) (lf 141301337702438) (lf 1056857) (lf 1056857)) (node (lf 9445872510601273245884) (lf 1062947375842476070) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11879702697) (lf 7600815249972386922526) (lf 11879702697) (lf 11879702697)) (node (lf 6375989323) (lf 8855392020763685584954) (lf 6375989323) (lf 6375989323)) (node (lf 68177238007884) (lf 1157562559026380908) (lf 68177238007884) (lf 68177238007884)) (lf 3359031))) (node (node (node (lf 42334217805837) (lf 8043483056850111528976) (lf 42334217805837) (lf 42334217805837)) (node (lf 8254890043) (lf 7600959370658021179432) (lf 8254890043) (lf 8254890043)) (node (lf 1108007568621101266) (lf 88521021857818) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68177774944340) (lf 1107993268392067094) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 10478164998020239958042) (lf 8855148807692109463576) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325167) (lf 9150566939844758159404) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 945844442769276954) (lf 6241869853) (lf 6241869853)) (node (lf 2056315) (lf 945846087204519972) (lf 2056315) (lf 2056315))) (node (node (lf 376876) (lf 6862972507520915324956) (lf 376876) (lf 376876)) (node (lf 1044953874766045380) (lf 8855419039062914973748) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1777825) (lf 1157552659529269298) (lf 1777825) (lf 1777825)) (node (lf 140204578693311) (lf 1071967769371164710) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 133603213615283) (lf 6863008537417445982238) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465169) (lf 9298086864632337252424) (lf 5436465169) (lf 5436465169)) (node (lf 1080994218401956012) (lf 8707556834106585333772) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3539273))) (node (node (node (lf 5234868254) (lf 7600815242275805528080) (lf 5234868254) (lf 5234868254)) (node (lf 138001528610971) (lf 9150548923247225389096) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384969) (lf 801729253753634828) (lf 14564384969) (lf 14564384969)) (node (lf 2023543) (lf 945840589646381082) (lf 2023543) (lf 2023543))) (node (node (lf 52231030431771) (lf 9297978751853001097240) (lf 52231030431771) (lf 52231030431771)) (node (lf 96718788214909369626001440) (lf 8855256906177794457646) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 1125988427864424474) (lf 16980353181) (lf 16980353181)) (node (lf 138004481663163) (lf 7453367401470543560740) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 130304812884109) (lf 7527109337371195686940) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388921925) (lf 7822347328837284118582) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 1126007667169984545) (lf 66527500509225) (lf 66527500509225)) (node (lf 3482023) (lf 1099008059235991590) (lf 3482023) (lf 3482023))) (node (node (lf 12148170917) (lf 9297996769550045495326) (lf 12148170917) (lf 12148170917)) (node (lf 16174948497) (lf 7896161338824648720460) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735759) (lf 1044912086343532556) (lf 140203907735759) (lf 140203907735759)) (lf 3473761))) (node (node (node (lf 30238650343447) (lf 7822257235954015617040) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 6862999537914772619308) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195859) (lf 17247289366) (lf 67626341195859) (lf 67626341195859)) (node (lf 136905775308983) (lf 8560172040397571784730) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319065) (lf 9372080980121890029592) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 9371846805035894243374) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 1062939682818326564) (lf 14967038159) (lf 14967038159)) (node (lf 114852675792889672658419772) (lf 9076743930354720194596) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 130854635831471) (lf 9298086840443081441308) (lf 130854635831471) (lf 130854635831471)) (node (lf 130306960629963) (lf 9298276005921082507318) (lf 130306960629963) (lf 130306960629963)) (node (lf 1117024664621465768) (lf 1157555960211685458) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3440925)) (node (node (lf 65425170161703) (lf 8043744273325080887326) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327672045651) (lf 9150666037728258162766) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129856946257) (lf 84664945688598) (lf 62129856946257) (lf 62129856946257)) (lf 3506553)))) (node (node (node (node (lf 13490266257) (lf 6715299469142098378768) (lf 13490266257) (lf 13490266257)) (node (lf 12416639145) (lf 9297942731852075089960) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406084) (lf 9372081014206750490710) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846348531) (lf 107756703236118) (lf 16846348531) (lf 16846348531))) (node (node (lf 120407194837147) (lf 7895909108658213191704) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341879) (lf 8855355984270085161004) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 801725399423000602) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950943320) (lf 9224416956638909235226) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 57727649128487) (lf 7600815248872875294748) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436416069) (lf 9150666020136072118318) (lf 5436416069) (lf 5436416069)) (node (lf 106390194915959185433296928) (lf 141303216980006) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 69827243663423) (lf 1125997771565187110) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 11879686289) (lf 9297915704756752678942) (lf 11879686289) (lf 11879686289)) (node (lf 778319) (lf 8855419042361449857082) (lf 778319) (lf 778319)) (node (lf 139104396091627) (lf 1157562559160598638) (lf 139104396091627) (lf 139104396091627)) (lf 3391803))) (node (node (node (lf 112711552966797) (lf 6346391609265000529936) (lf 112711552966797) (lf 112711552966797)) (node (lf 8254906427) (lf 9371846801737359360040) (lf 8254906427) (lf 8254906427)) (node (lf 1777753) (lf 141303082745889) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 7231862351899992031258) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12684861595) (lf 6862963498122637312024) (lf 12684861595) (lf 12684861595)) (node (lf 516145) (lf 9298239971626505338924) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 1044923634571608090) (lf 8389369933) (lf 8389369933)) (node (lf 69827243499579) (lf 1098968476816818212) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7315267629) (lf 8043564128240474112028) (lf 7315267629) (lf 7315267629)) (node (lf 6040420427) (lf 7527109351664846848054) (lf 6040420427) (lf 6040420427)) (node (lf 1925351) (lf 1157560356110778418) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 1044950569250865190) (lf 2105473) (lf 2105473))) (node (node (lf 133053122248883) (lf 7896026205547059920926) (lf 133053122248883) (lf 133053122248883)) (node (lf 7583965257) (lf 8855401035659521736776) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574799) (lf 6567779557548658819084) (lf 69826572574799) (lf 69826572574799)) (lf 3391829))) (node (node (node (lf 14026940557) (lf 6862963493724590800912) (lf 14026940557) (lf 14026940557)) (node (lf 9224227824150620029082) (lf 9371927866530652176424) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885013) (lf 945844441829752844) (lf 16711885013) (lf 16711885013)) (node (lf 69826975031351) (lf 1098962979258679322) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572614550798358) (lf 7896044216647034552344) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564833) (lf 7527109347266800336942) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 141298250334244) (lf 8523604059) (lf 8523604059)) (node (lf 9372081034554964132026) (lf 9224254832549881741348) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1062952877965025420) (lf 8043618171436002656284) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 59928551710733) (lf 9371873831031705026614) (lf 59928551710733) (lf 59928551710733)) (node (lf 65977744687144) (lf 1044946171204288545) (lf 65977744687144) (lf 65977744687144)) (node (lf 3408145) (lf 1126030756914511910) (lf 3408145) (lf 3408145))) (node (node (lf 16443187381) (lf 9298059819944828796958) (lf 16443187381) (lf 16443187381)) (node (lf 5772050515) (lf 8855419052257054507084) (lf 5772050515) (lf 5772050515)) (node (lf 140203773485231) (lf 1107962482066243596) (lf 140203773485231) (lf 140203773485231)) (lf 3375473))) (node (node (node (lf 47282624118807) (lf 9297996761853464100880) (lf 47282624118807) (lf 47282624118807)) (node (lf 12685107357) (lf 7822230229749414133804) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 141300800765974) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310323383) (lf 9076680874462378754074) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3020234789) (lf 6641539521041959993372) (lf 3020234789) (lf 3020234789)) (node (lf 5704851525) (lf 8043708253324154880046) (lf 5704851525) (lf 5704851525)) (node (lf 14966972575) (lf 1157559255659610148) (lf 14966972575) (lf 14966972575)) (node (lf 139105067245805) (lf 9224416962136467374116) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15973466287) (lf 8043744272225569259548) (lf 15973466287) (lf 15973466287)) (node (lf 114912724033677) (lf 9150485882748046737466) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 1157562557281550418) (lf 16040960235) (lf 16040960235)) (lf 3359007)) (node (node (lf 135802102669491) (lf 8855419026968287068190) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262509879364) (lf 9372081009808703979598) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 111225898279995991999184976) (lf 1044919782924828694) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3416479)))) (node (node (node (node (lf 1946296333) (lf 8043465042451602014224) (lf 1946296333) (lf 1946296333)) (node (lf 16711622837) (lf 7896026211044618059816) (lf 16711622837) (lf 16711622837)) (node (lf 6376054867) (lf 9298276025712291807322) (lf 6376054867) (lf 6376054867)) (node (lf 16846315699) (lf 129749620146198) (lf 16846315699) (lf 16846315699))) (node (node (lf 119857371906203) (lf 6420178589958019465240) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819325111) (lf 8855364991469339918380) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 882790193923629082) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 9003083049351756234778) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11879653541) (lf 9297915703657241051164) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 9372062977818008420398) (lf 7047159881) (lf 7047159881)) (node (lf 2105567) (lf 141304022384678) (lf 2105567) (lf 2105567)) (node (lf 115457138711704186634616894) (lf 1062957271447273510) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 16174686353) (lf 8043555122140730982430) (lf 16174686353) (lf 16174686353)) (node (lf 1071978771065200842) (lf 9150666026733141884986) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 139104127639725) (lf 1157562559697469558) (lf 139104127639725) (lf 139104127639725)) (lf 3408193))) (node (node (node (lf 112161730035853) (lf 7379409277394614468624) (lf 112161730035853) (lf 112161730035853)) (node (lf 67623924949019) (lf 8855364989270316662824) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401625) (lf 141303753916449) (lf 5973401625) (lf 5973401625)) (node (lf 139104933028021) (lf 8707601877799440515098) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14832345229) (lf 9371720692151699734552) (lf 14832345229) (lf 14832345229)) (node (lf 499761) (lf 9372080991117006307372) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 1071941381091762202) (lf 14832853197) (lf 14832853197)) (node (lf 69277487677498) (lf 7453286336677250744356) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 7315234829) (lf 6863008536317934354460) (lf 7315234829) (lf 7315234829)) (node (lf 129207314784459) (lf 9297996782744185028662) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040927463) (lf 945863684692525124) (lf 16040927463) (lf 16040927463)) (node (lf 1056881) (lf 1108000964973576230) (lf 1056881) (lf 1056881))) (node (node (lf 64325255864371) (lf 7379535385880762466334) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448521) (lf 9298140907827865796680) (lf 14027448521) (lf 14027448521)) (node (lf 61580100878382) (lf 8560027917512914272268) (lf 61580100878382) (lf 61580100878382)) (lf 3539287))) (node (node (node (lf 14295474329) (lf 7895990169053459496976) (lf 14295474329) (lf 14295474329)) (node (lf 1548349) (lf 9372080988917983051816) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 1157555955514064908) (lf 16711884953) (lf 16711884953)) (node (lf 140204444672243) (lf 7453286331179692605466) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 122058542678175) (lf 9371783742546483036184) (lf 122058542678175) (lf 122058542678175)) (node (lf 1548449) (lf 9150422825756193669166) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 909817289648668705) (lf 6376054815) (lf 6376054815)) (node (lf 68727732084845) (lf 8781559996377811468324) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3288719399) (lf 9371783744745506291740) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939109294114947084) (lf 8855401025763917086774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 1157554860163170378) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522833) (lf 9224254840246463135794) (lf 3522833) (lf 3522833))) (node (node (lf 9002857885867424759972) (lf 8043708244528061857822) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133605361361107) (lf 9372026965513663807564) (lf 133605361361107) (lf 133605361361107)) (node (lf 9372026984762366017742) (lf 8560090967907697573900) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3482023))) (node (node (node (lf 1261056277933719577) (lf 9298086833846011674640) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16980091061) (lf 9150395803058917769260) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961242) (lf 129753177489430) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372063017957968363702) (lf 8781559990880253329434) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 99517413531813) (lf 7526983236581629083676) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924391109) (lf 9371873826633658515502) (lf 116561924391109) (lf 116561924391109)) (node (lf 778321) (lf 141299189956646) (lf 778321) (lf 778321)) (node (lf 139105067049149) (lf 9003083054849314373668) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7583703087) (lf 8855419025868775440412) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629901) (lf 9150503897146556252218) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943819) (lf 1157560359734657128) (lf 16040943819) (lf 16040943819)) (lf 3522847)) (node (node (lf 1107989974287311026) (lf 9298239963929923944478) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 121510330785989) (lf 9298122900026426048596) (lf 121510330785989) (lf 121510330785989)) (node (lf 111225898279994892218925104) (lf 90162503909398) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p35416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c63145e798ba04e467845e58bce14dc2f250938e821d1c5b685310a3e0bac16c85b502e60e8c56a85bb16ad318e631874105d60b8467b815102722a1a843c61d210d424630f82510375423e6c281651a2942361c88d969f0f18547c3508b8e8e1d0c2bb85aaa113150c2ef50878e861d04368849b1ed942160f48110a1071d0427a8534a103159c356507f895e134c83c492ba0fe099c131892aa0ff2494137895ca0fb10f439e82090526195483dc2cf0d3640d43d05079a06602ca821c51f0e82410a83bc1631b9141d616c851f01b940ae254851720560fe2839c73909521adc836c51720da1c7a838c5b720df145c7fa906d90021f2282ec0ed09864172835c78b038d063e153818f02d941a60768277053e0bba833c41500d14196153903ca0c7187c0db50618c2214f282fc2a102d941762748534a09b0efc2749053209a14d419d905b88aa0c1a82cc1ed0351415e28f852105dd415617e84c5070518363a3860ca0a712f425f8306a0a31e7c167504f8bda16fa826c3bf0741412e19d83a0a0930cec1c2504783560952813d027059d4116307867ea0870e841d290418afe1782342c5830a791a0634085390d0940fe30d81b8a07b07ec0dc861b040140ee30b867ca0731d543ea50378b6a05ca81ac74d0fd140ce28b876d0fee1f2a504ca2705362822816c4a9205940c680380aaa05b134c816502f81da133401b80c0a05b10e41e9851707e640ae3e590298fee1eda3e8c7530fa2145a813c79d1003200c40050259de211dc772502388b61aaa810c5790b61407e20a81dea03b15ac356501b8af216ba80cc19504f603fc0a850178b020e0280accfb19fa0bba809c0b3038e1dbc808c7eb0f19403e30b853ca01b03fc805c27b03bd036607580d8a01315e429e50078ee60b3c3a987a4a00b0a7c1295003826a04ba800c1cf03713ffe0e780649ffb09c47f94ffb8a8614f27fcc1cf036d1e5640187949fef15f429e47238e7213843914ff58e721c8a7f9c73b09760b3c059879f1fe31fdc3b64fef8e7e17f47f6c2cf0fba1f7c3d14feb8e761cfc2c84fe9880e0f9a7f3c61907d13f9630d853c9fc707740834fe182c604327efc7470e861d045fb85b917e12bc63a18f8315e13f7617582d90afe05ba7edc1cf02093f660ae81329faf19542a783109fab147c29883a09f7f0e2419c4f7b8e8e1d147df4f6d9eda15f43a187411ef6187c3698fd3844e3f460b181329ef73db42be87470e8a1d047bd86170a86177c33e8fcf87123f3620c83129f5b03140494f7b85b23db42be87470e861d041708f7b1f593e7e1c983389ef70b647b6857d0e861d041708f9f1ef53f063a387450ada3eee18a830e9f3f0e247cf82d905ce07f47b687470e8a3eec24b833b1f820c3c18a8fc51afe3f1e29f856c9f8b0c5418d83031a993f060f587470e8a043c189830f0226108418a8b690aea35aa7ddc2d91eda15f43a187410a4e147c1708fbb09412da63a387450a9a153c5b44fbf8a9a153c6064f9f9eda15f43a1874105c20b647cf8d2b1f7718747dd4f9f9a6e3db47cf857d0e8e1d0c3a082e105b23eb67df85de9f3f0e247cbc42106253dee12986d69edb1d0c3a082e105b23dec7b686d70da2187c1294f6d9eda3eb47cf84611ef60bac16c8fc102de14f430f8d330e8a1d0417382d90c2e187c69b81fd02ca3f147cb83da9f8334ac7bbc61f0a793db67cf8f7b0e861d0429c86d3044e3ddc7b64fbd8e8e1d0c7e04f9986da0c1a7bbcf7b0e861d0429c86d31f7a149c28f8f9f09421d147be822708c23e646c883d907d60fc47e38d47060e0db47bb4fcb87e20f627decf7b0e861d0429c8fbc9f7f14e47dd4fb58c52069a7d6cf9f1f7e184430b8fad19663ed46b94fad9f5a33246cc8fb584763ea27d6cfb503420b6417381fd1f593f260b2812e9f8f1d1c3a18d851f82351a7d6c4610e8a1d0c0d28fad07b13f163a2874102ca2b545688fc38ca20f6a7e0c36b0b553efe0d08f7b0e861d047dec2e105b23eee12986d29f7305ac0884fb79b320fc46a64f9f9ef61d0c3a0861d092e3e7c3694fb583d63eaa7d9c115021d3ec61c88d929f5f1d0417382d903f619fa7d6c62b0c5a2dba7d5c1e919153ea60f581a89503070c5398a7d0b0e2a027d3c1c3034d3e863a28743081219127cfc22708c21d1c3a182e105b2094c7cc8f9f0b5636147d08fa5826a04c27d0cfa102613e8e20383069f4304ec7bf8cf49f3f35847cec34d066d3e6e2a08d929f33089c7b44f978caa3e5632b8b1e9f1719545fa4f878e8a1d0c0e886469f071d1c3a18f871f053e161a983369ef71d0c3a0853b0af216047bd86d51f0a11847c58d851f270e4419c4f9183763e3e0f081109f173e1423082d905d605bc29d8537066e3e3c0b28f8b1f193e3e7c3812e9f1b058c0884f8b8e8a1d040f0867f1b2607ac0dd8d329f130bf41c04f878e8e1d0c2c5858d16313e1629d8cab1ac2357c0b28133025e08ec09a813b1a4e33940dd810303c2044c0854f8394d2161c5334f7b8af2089c17082d904a63da41138d8502623dec7c0c1351eff073c0834f7d83a6191a7bdcf6902623de609d8cf49eef317c7bac13f02613dce6628d6108ee35ba560c7450e862b0457d862915f93dc6218867c9edf162c2c68c1a9edb3da46b74f6b87220c4a7b4c16502653d9e6b781651a1d) (ReplayFast.packedGroup 6 0x2dc42a48d79214f16245438035006e21ac4a590a70422084c513800f11a142ce3a387450e86191429c856ca15b161c1798d44937b1d0c3a08b7304e212ec3a38b6d077603a43a28b710e6e0bb44de50a78e861d045b9827109761d1c5b683bb01d21d145b8873705da189c22189bd8d3a1f9c3f487490e9a1db43e680b10a2e02140669075137917e63a0874716da1d145b885f90a96004c5134b6780a61d645b2c74d0ec601fa06ac7430e822dcc39b851f05da0b6425d82710a2e02c416780d5010a036c4de45f982821d043a38b6d0e862dcc29885270bf216242c38a87169a429c5b28b67070e007401a803710d6252c074818b097609c40b087570e921db405950a78e821d148538b70a13f03fc2b74b658e821d145b88b5d08861d0c5b986270e6e1a743f6874f0f061fa43a687590e8e2db42fc8587169a162454381410a62149c17582e1213e05841c3815b065603cc6be811d0c9a03fc5134161803a00d443580e902c117e63a0874516e21d1c5b6874316e61cdc84f85f90fb61d343f490a716ca2d7431384430d392d963a0874516e2429c18a8b65087a0c42853c2110426289c00c88d096cb05043a0874716da427c2fc87db0e9a1fa43b18c370e8a2dc43a18b730e6e1a7434d862916ca2c8c03e90aa8bf31d043a38b6d0e6e14c428f85ff0bf20eb42da83a516ad427e0c4818b144e005c4354b658c9e1d04296851f086a109c5b24b6782821d043a38b6d0e862dcc17e8b4d0b0e0cac6bc41618776014a0a0c1410e821d145b887470e8614b4293851f0b5605845b3843d0886111c2258b6516ba2d2c46882fd082e0184323860f08652d9e0b087470e8605042d5909f0b0a1d043a28b7116e61cdc29685270a3e429c31286270c522d74591841700c2018c1b588d11296039c25d8271215a1d243b687f5015e1bcc04284a116ce11e423d8d54a15b1d043a28b710426039c39b852d0a3e1d843f3807b0d36109c327843316c9429e84f85850e821d145b8874716da1d0c5b98737214e252c25d827121461bd4162821104261fd451388d10e921f642ff83b700322d2a853d09f0b0a1d043a28b710e6e429c34e87e70fde1d243a987f50ece42b446890b181ce01fa857c18b077617fa856c7430e822dcc39b805f00ba2d7459184b3215309ac37a50a784260834468805d1645428e13884bb0d3a1bd43f38cf78fee1fd20b0c7410e8a2dc40b08a2704220f443a1909f16e61cdc8518cf7214e42a2855c06111a142a63a0874716da06243a28b710422427c2c28737023a1e043c1874d0e9e1f6c3b285ff0a2a0edc1dd807f169621ac00a88d0a14f1cdc3a1874116e61d145b8909f07a205845138211214633dc3a38b6d0312161428685ff214b1f6c3a687810239428e313844309661a74814c3f520521f9a67bc1610e8e1d0c0a085ab213e1d045ae8cf7080e00146a04cf78e822d74079874516e2289c108834d0e862dcc3a3856f0a8215d429c831505fa428c0de86290c8e33da851c74116ba1d145b8874316e62c8c17d8d4d18623e8403080631a9623444a5868d00fe12ec13887610e921db400080b282c3058484ac6131f4105863a0874516e2004c5a584470e8e044c3a181410b5a04d484f8b7302c22c8c07f90a30c4e2d74030806311a2252c84a80fd19d542563a1874116e609c425d874516e2084c07381410e8e16b407f807f0ec21d243b680b3003a4252851c10f1a312b56230841907d105863a0874516e22d2c223874716da0edc3a1909f0b0a2dcc39b82eb05b218a41068d7d0d3a15b429f87e91a3236443a687db0bfe05840b78ad4a1430bf4197509f8e821d145b8874716da152c513854900262d2a849c78d20ab1fac3fc47698eaa1da2631c0ff02512d062bd85370e8e1d143a185310ade15b407f90550b6505062c287410e8a2dc43a18b730e6e318c07981411646041c314826b041a16840e38b4d0f1a12dc3a687f90de905066319093028215e42bd85370e821d145b8874716da1d0c5b9853105c20b640e782551682425c3138b5d213e41542d980ff144e15bc2a5909ca13f1d0416c82e104aa2d043a28b710e8e2db45a5856d0a924276697823d1b05424e29d87450e8607743234c638af214ec2c287410e8a2dc43a18b730e6e0b8416c90931646191c314826b041a366c63185a1169a12dc37a87f90e9a1e340e281a1047a09545a04c638e821d145b8874316e6318c8498b230c5214ec32387470b660df467b4c638af614ec3a387450e8614c429382eb05c205442d9838318c610543224c63a13a318a849c57b0aee14ec3a28743213e191484e90931b21427e2bc857b0e861d045b985270a3e0b8416c806100c623444a5909f04b212945a08b6701161ad4668509d8af214ec3a0874516e21d0c5b982e705c20b64313862916ba2c8c030806303be06ec468894b04b2039c109844b2139427e3a0874516e2112c10980e70e862dcc4a5909d897609c4042909b815e1e263b687490ec201fa0a0c579003a16143a0874516e21d1c5b6874316e60b8416c80f3029a2a1c083818504de05040e7878904aa1d3c5a08771212e189c5ae806100c623444a580e7213312ec05950979b3608f469a4cf79a96001467b50958e821d145b8874316e61d1c298852705d60b840a885ad0b6614dc29d857b0ada0e0c17e864516ba)) (q (ReplayFast.packedGroup 6 0x29c67885e7060e1f6a2f3c789014e33c42f387db800a35122f3c7890bce029c3a2874117c61d0c5f287db165618a420a8d868fb70b9c170901e8bf30cac18145e78bce00743c487450e8617e46c387ab8c2a3df23cfcd3105ce0b6468a81fb19021e2e0f480d48ebf1d543af45e785d6029c3a087890e862f943a38bdf05c2056c54e85890bcd029e3c58103014e07743cf40a78f3e04d40de87450e822f8c3a38bdf0f1628e42a587890e862f943d5862717a21f6c6bc86df0dd6360c4ed80a715e625a42be853d0c3e185c30e8d2f1afe21ac6b5496985d60b640b740a78e8a1d045f1874717be1e2c51c854b014e15f40b3c1691af5029e0ae87450e822f8c3a38bdf0f1628e42a58c350f3e062410880a7003a1d0c5f285e11af6059c0318ff312d1276e3a187410a6e14e44dec6d311c3089c09847db8e821d145f1874317ca1eac3138bd10f3e029c3a38bdf0f1628e40c48211003a1e2417582e705b215bc29f854102de2bcc84786eb039e018c0fe896901aa03941498ff28f571d143a08be30e8e2f7c3c58a390a9635f42b7853f0fb51e7e3c581048f1b14e4323478b814e1d043a28be30e862f943c586290c4e2cac5e880ff00c600fa3c5c0a7003a03cc3a2874117c61d0c5f2878b10fa1e344b4803f097609c407f8b2b041a0394809478d814e1e243a0874317ca1d1c5ef80310f551e2e3c487410e862f943a38bdf0f1603fc54e858903ba361a3c5c7470e822f7c0c580e9014e0074079874517c61d0c5f28737165609ac10689bd11c2071c3c5878d0e921d343cf876f059e276c84c896893b71d143a1874105da02d402f90750c9a276c0658cc8937b1d143a08be3089608343a18be504d61d1c5ef818b01d203cc39b851f05da0b640e3878b0e921d843cf807b059e034406f89da814f1e2417582e102ae029c3a0874717be1e243a18be50f572a742c48fe31b0d029e3a0874517c61d1c5ef89bd0a922ea42a58a39002e21f43c4874317ca18a43138b2b17a203fc54e80a70f5526f64de878905d60b840ab8102937b049c4de4a279a2a07f40f580d4937b0b843c482eb0e821d1c5ef874317ca35e42c48157153921ae0d2865507ad1e263a2874117c61d1c5ef874305d60b8416c85b30f1226f443585ab0a6e15e40a890190ade3e1c51c82550a9642745c1486b8f121d0c3a385b305d60b8443581510e821d145f1874317ca189c5e889bd0f121d1c2d98bdf0e6e0bac16c80f301fe28e42d5908b042206242a58579168230d46bd8d830dc204743c0874d0f420b3c0b3817315e526f63a187410e8a2f8c5f28b2b0f5e18a4435d08b0fb736443a082eb05b205bc68c816515e506163a18747030a16ca3d7c7470e8a1d0c323853b0b551eae03189688f1300743c485f98e8a1d045f1874317ca18a431385f916551e8e3b687f70ec11e263a187470b6600742c287410a62147c17582d90b56422c2bc857b0f1225a4018887d02e60e8c579804717991e263a0874317ca1cdc293851f05c20b6407284bb04e21bd43fe87530ee602c40428259094a2e0c0458bda8eaf1d3c3ee45f997a2018c030896911c2039425d82710166112c1098788830b0bac170815082c30bac1708152814f029c09a8589004a010462e41418e8e1d143a187411856309c55e8587006a2f8a06ac7470e8a1d0c3a0873716e62db45b885f916960edc2238549137a2344073821301aa2a1c0c285890bfe2d943ed40d58e821d1c5b6874516e217e45a5854902821d0c5b982eb05c21eac3148b2301aa2d342c38d7902a61d1c3a280ff0ae903563a0874516e226f4468821301ce17e45a584470e8e2db41db87af003a00dc01a894b10d6062c0b087570eb21d6c3a4874d0e9e1db43b187a30f9e035403e47af8e821d145b8874316e61eac3148b23137a2344109874716da17e45a58549088e0edc0a085310a4e0bac170838702b60bc407980ff0642289c3d78189023a1e1e3aa87868f571d043a28b71137a234410990a70e8e2db42fc8b4b0a92111c1db81410e862dcc39b85310a4e361c34e85870fda2d343a787ab064242d41788386937b2d743a0874716da1d145b885f91696152422381410e862dcc39b82eb05c242b4855806100be2c8c4a5826b041a1a744de87e702b61d24079906aa1572d743a0874516e21d0c8558b72a15b429c5ae87410e8e2db43a28b7102821d0c5b98a870b12361c855c6292159429e5ae87410e8e2db43a28b710bf22d2c2a483b70e862dcc39b8625214e15b429c864721562a1c0c2858904de17fc3ec87490fea1bd425d8063129542ae85387450e861d1c2fc856d0a72191c2ba862516ba05043a082eb05c203fc0ad90ab216b00743a0874716da1d145b885f91696152422383b70e6e084c34e87e90e9a26f40738759129600c4435818b00a526f600e87410e8e2db43a28b710bf22d2c2a484470e862dcc39b90a3137a161c43580351699429e3128b5d0e821d1c5b6874516e217e45a58549088e05043a18b730a62149c6bc85890b0e2a1c5a690a7070e007401a803710d6252c4de8213041a2344856c0611645429e20a8b5d8bf20c143a1874116e61d145b88b5d0c4e1d1c5b685f9169615240a085310a4e42b45a68387003a42d485990a71b0d42d6293853102821d043a18b730e8e2db42fc8b4b215a2d341c3801d0e8a) (ReplayFast.packedGroup 6 0x34600e87470e821d0c6148745184e003c008847d0012296c2ba838f1402221c1088c3518fa061c06880c51ffa32e405a8986946f039404484d9206602c2501c7370a62149c3b687f50f161bd400e8585070d23b61098699111301fc3f787678fa61d9a3edc17f0bfd1ede3db831b02cd1ede6a381651a0d1e2e13880b28e9f1d1c3a083b307522fca2f3c62921510e2e3a980e70ece01fa06dc0db0c4e0e2c1f587470e8a179c3a7878b0a822a723c5cd1919120b9c16c82011b3207c406a474f8e8e1d143a18645216614e4009856e8bcf14c429682e705b20cbc3a7838f1afa31f468887ab0bce34ba3a7c2eb05ce0b64007812900d207740e78c891a3234d42f3c1fb0f150e3e3a38741071e15243ed438f8e8e1d042f38bc481b70e2c51b84b307d61d143a0838f01b623b422280670e9e0dcc01980b511121d143a085310a3e0bb483a83a1140601145fa474f8f6e1d143a085310a4e0bb417582e1070603042bd874f00b60d2c5fa8889012e0114501474f8e821d143a38c270e6e14c428f82ed05b20cec6108a871112062c1d285b50bf61f743a787cf0a2e136406f8a02950f14c417682eb00b51ede3a087450e8e309c29882ed05d60eec543888906e6016a0a0c7630fd61f3206dc38f0e8a1d041c58a37096605044c4827101b61eda3adc74f0eb5036e3a0874508fa280c4c485310a3e2afc5fa83a106760dcc04f80da88fb147c17682d901bd036e298852707060cc43a2874101b6280c55f8bf50676308404484d9194a02bc1f8877508fa1f1e3aa87c6957f1d043a28009008a222206dc51f05da0b6406d47b78e8a1d041c58141131209c41c784b307d61d0c39b85270a3e0b8416c86f50ffa1d4c3b980af010a1edc3d586450c22184c12b84a3174e022c61041418e8a1d040a0805d166a18b43dbcd4b00221d1c3a28741178e0c6c6be800f0ae90e3e3a2874101ca039c4c488ed0282017461d862d16690e2e1f587450e820c141c5838f01ce03a4476801511110e3e3a2874107160fac182838f088a0044476477790061dda1c7c38b146e0dac17884b30e6e2afc3db838f150e145a1c7ca3705e20dac1c58abf07d60c1457987450e8214c428f8b2318422d0450184e3071d2d0604b8b2b8022019a591c7450e8214c428f84d5071d2bce25987450e821cdc293851f15e6308425084a507a21abc1f986f320aa1ee2579c7450e82147c17682d909b2036c50147b789661d143a087370a5a149c28f87cb0e921edc3fa83f30de60f44357849f18420f4c2188c14957f1d143a084b30e6e14b428f82e104e2099c1378989174e2af48178099012a308450184d9150e145c81687cb182a1d243db83f307a210c2543c7410e8a1d1c61385310a3e0eb41c7c3a117e90e2e1f58a3706fa0dac178834d09661d1c3a287430e6e0bac170862708860fe43db87b90e921d343e587f90dea0b041c5864d0c8a077429d81510b590e2e39b8d63066a0e2c1c78516946f0fac18380d30e861d1c05387450e8214c428f85ab211614dc2bd839f150e189c5fa8abf146e351c1c88d3c957f1d1c3a28a9d8ade004c2b64a878a62147c1cf87410a5a352c6c88d6305e60e445d88fc1065d28de3a287410a6214b417882f3065e2f1a513c07f0f4602ca11fc23f0351276e3a287410c1e19f420c83d68f5f424c0e247898e8e1d0c3a087890f5e30a24c5c23d034d1eae3a287430f5521ae6988d8b05ce0b6451347db8a9e296a3cfcd4d06a635922f3c54b146d05063a2874300be017432640d381a6029c3a387450e861d04296851f05ce0b640a0853b0c1e184c30a85ab085e08043cf80d51472179c2c38c270caa30422f3c7450e861d046158655182d05063a287430c8e018c32240d382c2189405387470e8a1d0c3a08141185230ac4c583b301ca12e42f38a5f0422152c3ed87430e82147c16c82ed01be28143a28c2b0e6e14c4296832f1a8231f45e480d30632145c34e90350f991f6e2f3878d0e861d043a381411852029c3a282eb05c215d42b7800d002214dc01d80650b56056c0e9879f0f5f162c55f45e78f1a1d0c3a0814113161d1c61480a70e8a14c428f82eb05ce0b64094800b002615b42f3888b0a7e009c0ba83a518be2c842dd8bf68f1b07740328185801e04120a0c14100ce01ac0ee81d3014e0bac1708009007606143cf815b0f11050605381410f5e0194007800900761e323c4c7470e821e223c6c7470e8a1d0c3a082eb05c2191c08286150f19050620481dd03a601840b080a70e8e1d143a1874105d60b9c170886b028204a42f387db0ad9050617382d903f603543a287410a5a147c218868114720bb406f80a70e8e1d0c39b85310a4e0bac170801b00b6007401f813502821e7c2d5908b0af215ec0ba83a504aa127c04e89db07662a1c32a8bc711da2624610844901ce09c483f4a878e822c3c5f58c0b0b763dca51ccd371f56346a4edc7470e8a1d0439b8c27182228044c38bc5183a10f40718271076241fa0a0c7470e8a15d43a08587028230445008a5b178a01d42a78c7c90d7029c3a387450e861d04298852d05d60b84009800d065e15bc01d87db8a6e16ac3c6c79f02b61e262c3858d1571179e005803b00261d1c3a28743216615b4031878c82c3105418340a78e821d0c5f280a70f121d1c5ef85e70b12058454e45e78f12))) (q (q (ReplayFast.packedGroup 6 0x1c4c8224f918a6e1d1c3a18f912096363a7c8cc6b1b2e1d143a085310a5a147c17582d9073e42342df85ed1b0615040b78d9f15f62bfc328843515e93256120813298d73e442a1813304823254666811103e231aa825d0030b593e460998d1f05c20b6412c85391f222cd2652c353194941163a08575162a1ad45714a6794ce16dc5325043951240a6492802710ad2a4e3a08aa30a620cc429383850e8e2a4c54f8a650b7240a2819c34d066940b656d86b115c140a662f83571b09407e54586b31561404e2de85bb01a13fb666282411b2d3eae017882e9f43011402389a693c31d1c3a089e513c216e44d14bd997b22f5c2c48a949f2b14c428f83a11a813df65728bb10b722eaa7b9c0c5009d35063a3874105d60b640b685e480ff0394107807e8c7318e429e4d078e7e06242a685fe99d7065c02d4cc989d61cd2568cad11f2a2c2a64ec1eb02213226142870c99030ef48254c77878a12fc29a45fd8e7e17f262ec17f0bf530ee32184c70e1530d63a1821f0c7e1aa2614c19702ad309e30d83e8983b09c43794c1589f20ac439a87331823185c2a090089817113c27783bf0a692fce2bb85e886c30bcc1d88360910f0394132808b015d1f1e29485190546037a3bfc0d708fe1f1c3bf407b887e01c403d486197e621840bf888697e7062c0be8b1a816703a401384b901652f7e072826d004a02ca5e8c61308120f9a5e4c2130896050628b814100f523be30b86d28423084408e488986da00ea3eec4b50fe915d63a187410e8a30ac068873705da14c4296851f05b22f7c5e483b70a92111c06f8a050aea31f444488ef0012003c4458a5f031601141088bf7074a16d42fe87dd0fbe1fb45e8869a9113038c3a187410e8a30ac22380d10a921cdc296851f042601c460b84350c9e222434d45758e861d0428f82d905da037c50280e301a21d146158bdf179215241db87470e6e14c41758be30aea222c007818b11de2fcc2fe85b5074a05d46054bf38e861d043a28c2b0426111c06885490e6e14b428f87dd0fbe1fb43b2869b00fa2f46327842717a12f7e5f98be50b6a03443a08743001a222c1dd818b01d21d14615873705da14b428f82d90026004406f8a5f11de28142a58211089617f43ee87df0fda1d9434d807d0c9e2f7a605c7430e822fdc0238b2097e71d0c3a08bf70e821d0c006888b05da147c16c80df008a28123aec7d30eb92f96298851f07492f8e3a38745001a002c2ba4bdf80e22f4621a8c16979b183c33e4bc5882a0c125d4c60f1707150429e4b71827633aa5b3c4bb0f162d7437a4b65897609c437a80af16bb1ff43b9c7d30ee52d36307853c925b24b44c2895f011a243a496c92d13a202245ce4b4b998a17b465c4b4185fa0e1a59acb35048208ec69c47558eaa1dfa59accd1047a3272599c54b04222c8e7f685fe945b03443a28741174e152c516492d8116021c4fe485b848204c2419c92d106600bc42d492d804e00a44964af39a2235fc0f58d2e8e9b07740a840d181a20bb43a087470a62147c17582d900b6037c4438a0100861d3255fc44301ca084c84d4ab985ce0b640fd4a8781ca426a513c0610035280e13888ed897623ae07280b28f071f7c3c147f581ce289a3ddc7450e8241123d0c7450e8610143c4c6130c891db6167807d0f421d8e3f587628e9f1e84167474d82da2c6a3a4c7470e8214c482185e481a70bac16c816c81a31d043a28747184e03444758213089600743a18c2905c2034c15f827104de261c55c80b5205e00c40538887076a036a069c7410e8a1d1c61380d111d6084c225801d0e8630a40698507097612dc4c380a7006e00cc55c88870306036e0738b6681a71d043a28747184e0344475844b01ce007439b85310a5a149c28f82ed05b2037c5008a8701a61d240388c11074210c421a8bf30c32193c7d080db0e9a0f742038c1d0702029c199874f1abe41e43c48045130e00c4443474d81a21d0c3a0874718521d146138c0500ce189c05a80c51991036e3a087450e8e309c06888eb0426112c073801d0e8630a439b858501b623b460247498e821d143a38c2701a223ac109844b01ce00743a18c290e6e149c28f8c7700f62c8c3b086250e921db43fa878b0de2261c35780b5094a31ac23d8c1c81a71d043a3851f05b20bb406f8a010e8a309c06888eb0426112c073874318521cdc069836d0f763044038807b16461d843b186250e921d3450187a1130e02d401b803318d62ae444380cb03060b3a3ddc7410e8e147c3a28c2701a223ac109844b0e6e14b4218843507a2193c55f862508121a648148c048ea71d4c3dd4abf8a3e14b43a0874701a223ac21a864f086218643a28c270426112c073801d0e8630a439b8abf07ce23b603f88ed0ec218a457940d38e821d1c28f82d905da037c50080d111d6034c591807118222ccc55f8344966714c428f8abf074a15fc1a44b238e821d143a38c2701a223ac109844b01ce00743a18c29191201ec31386290ec23014579cb330e92018c3b6878b130d2afe3a087470a3e0b6417680df14021d0c6148745184e14b421883dd093230143138cc9018a3222543c7410e8e147c16c82ed01be28043a18c290e8a309c298852d09b2138c26f8c1d17e6304421883a107ba126419d8c0501a6189c0668cc88f271d543c9478f82d2345a23ec8030f1d) (ReplayFast.packedGroup 6 0x2d424d4c9a91a212d466b290a71b3d2c3e28f8531074a0b9c16c864f04022baa563ca1f0f1e147c29883a505d60b640b6853905c22b1c5208259037607845878b4b8f1e04445094b0f8e861d0457f8afd15b21acc0888d1e958f287c0f185390a6e1d0c3a08a5d158e1b448438afb88c20ce46854ac7943e1e3c5a54a1f83c60bb417582d902da1d1c3a0853f0bca3e54860838914822d847e690ac9347078411381ba85db0bac16c816d143e0bb4527878f0836151c0f185370a62147c1d28a0d14ba290457a89a2949f0bac16c816d0e8e1d042a185e51f2a346c69b8b0f1482058c6cf823d158d0bb60f182eb05b205b429b85310a3e0bb452783a50f1e2bec5064a4f83c614b428f854316a23e52176c54705d60b640b685310a3e293c1d2878f05da28345208a5c949f150c7ca8a41149d287e3278bab0a8e078c296851f0a8a3e545208a1f16a22cd250fc5470c9e15147ca8bab161e28b432782d905ce07f43a2852d0a3e28e421a8b3d0ca2287a5d5c64f0a8e2eac6a0854497573f5452081e30c9e14b428f8a4f16a310d48564a4f85b214e417382e104b208040dd4a158d1619720f3c74703ce28542a7854b175528563a3874517de15345d649e1942a293a4d4ca5d03c614dc8438d83213a356a176c51f0a620e9417690751346106c6bd885f19722d444f049a38a3e14c41d282ed20ea14b419789a9141a268c65c8b51818a31f24d4c1e30f4214dc52e8fbd07320bb483a87431b2e33146428d911b0a031436f89a8961314fc7cd4afb94ba2bd624c834a95d72b243a2874115fe194c57d4a4183c614e429b8a218e861d0424b86d0942b195c5104a0d8e8e1d145068afb0a962be2505c49d1ed9217e1cc8d7a8fd32d445f5441f976e364a0f1c85f17d2078a20dc7451415079e3a387451481078e42f87450e821cdc298852d0a3e0bac17382d9085e07f45758545074a05d42a3878f159a346c69b8d731b260e6457a8ac915fe2bec20d841f03c6079c50a869b0d5e1fa438f87eb100d2bae42f82d905ce07f4296851f085e14e429b87430e820bac0b68f951a822c3c3698aeb16162c240b18acd158e08f469b4aeb85d60b640b68aea943f1d1c3a28a1e961f14e429b87430e820b8416c825504a612743684b0b9ef6367a584d0bb1a352bae3a387410bca2b9e1c4831290bf14b428f843110bd284e1cc8d1690bf284c2a1878f05b20bac0ba851f0a620e942a087450e820bb434081e101be42e442f49a585c20b647b6825890bf1d1c3a2874115ea2c245878b0b134a16dc0228d7b10be31cc2a4801715cd29761cc90bc942714e429b87430e8214c428f82eb05b242fc68d816d14260e946c98399142a1b4c1288f6c942b1d0c0b18afd0e822bfc6cf86b31fa1284e6a0838914ba0c4a505ca1315d628542a48a0aa17f14b428f842f05d60b640b690bf0f1e2b340f090c3176e3ee485d50c58e8e1d0c57c858915f9430e56681e10a3e14c41d287470e822bd45848b0f0b6e044468b478f82c61e3a85dc4211a1d293e3a28a4f217543060b18d10a17f14b428f842f05ce0b641008539037614e411381b7039e0bac16c816d159a14dc7ca87470e862ee42d6816319ae34545dec13b02612ee629b87470e860bac170815302a20dcc2d54b438e8a1d045a18bb917793dee2108d76976f10846b74a4f8e8a2edc7bd8a4ea17b0e4c6b04bb98ca6195c5dc50bb976e2ee42a58a3094af1d143a080d11842152c52b50b588f22e727bec7470e86034460d86b3172d33fe23083da991f1b7c35e4c8b8e8e1d047be4c7988c21afa5f4c7450e8214b428f8be894271d1c3a28a1298df34e40f48c8e94bb31bc52e4c0d97ea2bec2dc8bee97d32ae485a4b5196a2194c5f44b5f8e8e1d14606865316bd31be210842718f12ede3a38bb6978f0e24579c15d0bc928e65798c6f147207b467f4bc38e8e1d143a18bc2976f29347bd8bb694bb35cc2118c8a871f1d143a080d1071e29742a68bc6a173044463784231a1d31ce3a3874518e542de211831295d7152c2a68aea94272c5c509854f15d142d62188680a16710bc2108b0ea15b14e424c83e8a157109c189502d95ba16dc1d28ad898e72c2c508854b16112e1e80987470e822e1c2dc8b8896d311e41ed4b4783c206a256bc53903752b1e16c82e703fa14dc3a387430e822b8c5708add158e1ac456d833b0b562b5c2c3902c968b108c1ed4a218e8e1d145108b69168a152c5a34b619b06325465c4af3947207ac0f88c7294472bcc0884a218e8e1d145108a230a92286a50fcb5f143e152c5b050a995ba1acc58c50a78e861d0457f8afd213b1ac419c4a41947e29042a48a2e94bb1d143a0838f14b9426e1848a34a13307a40d4509382ca347a572c7130b812b363a2874115992b463a3874515f62be42a48ae4959b2b4484986530ca22b32849c7410e8a2b4406a8655161d42366c9908b82ca346a83fc6530221293e2a48a4ea0d7343c0f58d2a9a9b36646b987a11a9941561138132a08b195c35f4bc3984a29642a78bc2a05b34546c581eb1a613e4635b86b50ae931ae23083389697149c28f84a505c20b6412c874318d62d2c6b38cab048225a48169044969714dc3a3874320963e4463585270a3e12945a58132999b0e446c24b4b85c20b6412c82eb1fda090465e83910b7e2d2c2a0816f199a)) (q (ReplayFast.packedGroup 6 0xc1a87bc34d0bf13ece0f88fb2a1eb18741f450f3837a0692878c25116710bfe18a82fea1df06f432650eb822643aa876c57d20c143ae2f68554a1d3089c59c40bb813e03b405d8534a1cf11dc19c50e5869a1084871d0af07ad43861f583d8a1bf07c403b50dd862a0bea86dc39106691b5e10987a68dab1b5c29d86d4a1b310847b550d782d204ba86ac16321a707c408850d1a06a201a867c34d210143361eb82f70621432e1a98334a193114435450c7862a43161f58304a18719742a7810ea183118419b50bf837a041a85ec31b062142ee32e86590e720a5c85ccfc10e4142be1f58306a15b1e94851cff1110d421e08981028c671a2c3195081860641e618a8310a0eb0fac1eb5073848e06e282fc24920bd41960ae812ea0bf093c17750458d8214f281cc2a901bd40c61c990aaa05f10846625023837a069a80ec17f0e9d403611d8fbe9ffb0e4c19a4ff984ea055a7f9c3f107ad3f7e23b823b0672024e049804902653f562fa81370b253f063e8880a9f7f069c09881bd1f7b04d40834f9ba156385a7cac31506093e3e05a803e9f1704fc1ab85949ef71a2c31785870aa13dc61c483349edb187c12881b89afb0cd418a834d0605350631681a69a231c4432c4d0783a606e2675c5e908c23efa664c61f037133161c98312997302d40354c898bf632163ab87ca8eff038c3bf4b3383122cca640c0e520f131ce072903098df0a448394bc981ce2f225b3c0e516cd317639d90a2946f12bc51b4c1d842e419260ac0e51fe52d962da8a5c8fbb11143ee4abf896a2afa5afc7411829200e0728b648fef03947fe47eb83c63f0203fc44500fd1f7e39f8c5c89632d7c068407b81ce01ea1b0c4b106c11f6e39d8c1c8bcf1cf42f347d58e7e1f6a3c5c0e50f151f4e3a290808f9f065482f47cd842e07ea3d4c74520391a7639e869c8d371cf434d46978e7a1a5a058c0e5016102be07280ae8157039405540ad81ca02b238fc7390e3d1c8639c87208e3b1ce438e46998e7a1a62377c73b0ddd014e07480528bef1cfc2fb45ff8e7e17fa03cc0e700f101f6073807c8de31cec37846f58e761bd2376c73b0dd91bce39d86f28bf71cfc2fd479b8f521e6a3bac7a90ee91d463e987508f8b1f4c3e247ad8fa61eb23bec7d30ef91ece3ef87b2800f1fac00347bd8fd61ef23dcc7eb0f711e463f587908f871fdc3e147b18fee1ec23cbc7f70f2d1f0640187c08a2f1f5428b47cb8f9e145a3e4c7cd0a2d1e963e585168e971f2428b42cf8f4a0b3a003c74b000d1d463a8800698771d1c0f187410bbd035e07180d693c316044f04bf5876e341a5f5c4e919012fa63a08cc897731d0c61d4bb18e8a408a5d6c74319112eae0788cea910f12bc4434b618e7e42ba3a4c1e30e912d4e10e900c96a3404c7ef405b81e2016a060c0ed0181037e07580de8c171d1c30546098e8e18225a5c57b1f791c3e3a1870e8d5b1d1435647358e821cd2355c7450d551aa63a286a88d4f1d1435340dd81d60372399c7410e651cc63a087308e1b1d0c386470b8e861c2a384c7430e111c1e3a187068f77078c3dd4b3d850240ba3c0c7eb0f011e9e167851720721e9a59cc0b501452c3e08a8fe0961304ec5634afb827604ba3cec79d059d03e60f580f895af0b3c3d487a6959307ac7d48ac702560442563c163025d2b0606180a481f3043c07c81a482ef06a482283da82e305c416a81768fd31fa48098acc94cb184c29e4a1f943e345a42fcd65084235521c7c1e30e8a1d04296851f071d1fa642f87450e821fa2527c7450e8203445fa8549176128e651c831294831c4c35f4a39a0260442477c7430e8223ba511c6df1af9287e69981eb1b25284e38980d093c31d0c3a0849d0c2e1b424d4c1c301f926960f187450e823e3c33f438f8c363dc2176c9e1071d078e4d282ed022614c428f82eb05c20b640b689a904aa078c55c83a50f1e287c0868a12943f1d0c3a08ad915fe2bf456486b318de347a0f1c9a513520b8416c825503c614b428f8543149e3e5421a8a1f215a2cd250fc2d905ce07f43a2852d0a3e28e421a80d51672194459e49a5943e078c29b85310a3e0e945118a5d14262bd44d28ad703c22d2a511ca1f0f1e147c29883a505b20bac0ba81e305da14dc5208af514ca288c5874a658a7214dc3a1874104a21b4a520ca1f0f1e147c29883a50e860b64175817515fa1d0457f85370e8e0b84520825915b22b0435985ad14ca43146c74ac18a720b8416c8a1f0f1e290412c81b90a3e14c41d282ed1582151c58780ff177129060f185390a6e1d0c3a086d1210e290457d4ac1943e0b64175817505da0b9c0948f8701fe2b046be8a2380262b4250fc2ed0a720bac17382d90a7e150c09482011ff1217e3a2874110be3e2c06a485f8ca2195c5a942ed85da287c42f89a983c614e429b87430e820b8416c86d30da2126c129485f94461e3c28f8531074a0bac16c816d03c614dc3a1874105ce0b8412a885f15ea297457f8afd15b226a435985411b3e07f4575485f85c20b6412a8a230f1e147c29883a505d605b43a387450e822cd456c8add15be2b8c42f8b4b0b6e194c5844a238a7e150c68890c11445287e17681e30a7214dc3a187410a62147c50f83a5158e2bd4587849b0da12c3e28f8531074a1d0417582d902da1e3c52e8aff0e862bf44d48541161e) (q (ReplayFast.packedGroup 6 0x14c429381e70e861d145f083810f4218bc6c8916b8e8e1d0419a833707123e447ec85e4a2d326248b3c31503ce0c6c6a291658606458e1a68ffc9a4f0c0c6a24c2b8e8a1d0c3a08c2b03ce349c8b191651b161c4c5748d84a2cb1abc0f381e30c3214f45748582a2c71abc0f387450e86149c28f8d6d093e11d460f4d278bda16541a683530606351c574cae9178f1d1c3a0812f178e0ce2645c0ff02a526262a38b7703ce357c6198549076e1abc18a87450e821cdc29885270a3e349c2c486e30dca1b7c2c38c8b1ac62af405387a1060a0e146aa849f07d6007401b8c21131211e423780b107ae3fc421d87a49a4f079c6af85490d5e0c543a287430a4e147c18283eb0c5e358c3d0849f183e3e44181834d0b2a04d48b181071f0e06f40d38d26a2c7079c6af813b19c9322e0f38d5f0d621b7c6b187a11aaa43841824a55822a04320f3c1e70a62147c64583a114a9295e293851f07ba127a52ac1e30e8e1d048ae463387d618ca516c5770a7928ae5158a2d1f22295a515c7470e8a1d0c52a8f910d622e845d2854b145529563a18f7d22c2152c52a86b3145145863a2874322bf307c3598b9897831d143a08c211f222e9a5dfc7430e822dd45e086b3177d42a65bc85faa14f0c6c6bd49e1826a04b2477c2e105b223bc4f08252a09704e409741e78af6079c0ae87470e86412a849c68b0cb1288630e8a2099eb0c6c1874c8b92d2079a62fc1e30a7929ae3a2874314d531561f883d4981b04cc809833897df1d1c3a190a895a31d0c7be85b915a22b6a5f3ccf70f492b462dc8ad093b719141f589da95472a8c3a387450e82303258cc47507b52c0e2db8b1895d33e440984ad18d662c4a561cd1f1b3e07ac69c4a0d95b21d1c3a08a0d15c529ae5818b050c522b0a533cd730e2635da506c5b715b91f7e6c187131afd1b9e11e81a8883705fc3ef87d70fc21f8c4008ad70fa21b9c39041e7a2be106c50681e6949f08f40984a0d94ba1faa3dbc7470e8229aa0f3c41b22be1d1c3a181e71ac21edc50685ac8f6f079c20d915f1ac205a420d81e70af2359c8af8d611ab614c428f839f0e8e1d0c3db8ae915a22a8c2a480d118be2c623dbc41b0a62457c28f839f03ce35843db8c55149e168400987470e82040c6858ce502ca04e45334a4f8836079c8af8d610e8e1d0c2d98a0d826a3f2468547b7a2be106c3db81e71ac2356c298851f073e0df41818b6502d228320f3c1e7149d2de63ab8808949f457c6bd85310a3e106c1cf8a5d0f1e283456841e7872205a4298915f0a3e106c1cf81e715d2293c506c01314190e2e1c582ce949f14c48af851f08360e7c52741e7883614c48af851f073e0c541c881e715a2293e8538b791b05079e8af81670a62457c28f841b073e2d441c883150f6e079c52785b917ce42748494be78e8a1d1c5f781e30e8614b428f85790b5616b4830853d06fa187430b9019085e2cb45f386290ca2366262fc6b302652de63a387430af2412a551d0130e8e1d143a08b170b6e2c7a3dbc53122be147c20d839f0a5a0cbc5518ae90f6e2dde6ad831b1a791ede2968531065e457c28f841b073e2a8c57487470e861edc5a58579209605a45514b4b9aa60c6c6c147b78a5a14c4197915f0a3e106c1cf8aa315d20e443db90a6954714b4298832f0836457c3a387450e860b8416c8d471ac235ec18d8aa319ea2d2c17d800318be05347f185ad020e36442bc81cf1b2e34cc12a823d16f2189c5bb4b4b8e8e1d0c1a683550b66053462f4aa3a2be00146a34a6b9546299e5338a6a9547404c3a38741153e16e45514aef8af60dcc1a3441ba2ca4584296853116960cbc2bd915f0e8e1d0c2d685ab026a0dcc577916315d1079e20d901303cd2bbe6a3800318bd2ba63a387411916404c57485b715dd45962bd81e30e8e1d143a182eb05c216b42d5856f06e6049c0a851638f6e04ba8b0c5310a3e0e948afc1e30e8e1d042bb85e0a2bb15dc2ef515b8af60d1a8acc5dd0e69455e10d86aaa2ab030413e80688993132413b80c0a2a712f425251518c3e40028a7c28102ad45362f68592a2970e540b4911ca293187424d83e6a28f0c542b851459f4a040a63ecc7d18f60bba8a1c16502194506378913f99ee414288ed11d025d400e0b19002a27b18747f4513b83e2043a3e2c3eb07c91e66121847f0f8a1e6289cc135020e06f41a6858d226f0c1c1f58634a26b126c87a5087826a421a899c19502ad444613d818d05dd316636d86d30982444262bcc5918ae0bba657ccb3195e0bba898c68b0aad44be0f581a4a25b1a2c3185003a216400a895c3c70c19400e8018102a0e70d5c1a98dc88397187c0e59072a25306643045127821e044c8798104a24b1bac25687a6a1bf109486f512388420c42890d0270e41447e364864aa23b0cd42c585bea23704ec86b511987220ce423090f508323daa88bc32b0609445636c86d305562fa2889c6db0da209e4387511184fe1c3a887c21b0d51441e883803aa21b0e4c6becd7d061d442e089810ca063440c81851078502054a818d10b206240bc883510ba06240bc8818eaea21310641885107a1aa381a882c61d07cd1dfe26c877ea06340c4881c3931f3e0c4c230841921e944062038304a06304ec817812f02c640c470d50ff8c3a43f62be90fb8a7e14f287cc61d080e0f9c2308337069a) (ReplayFast.packedGroup 6 0x162e0ae8d6511d2079c6af87450e8614c42938311026604bc42f86b30b161e841c08be094af079c6af83e10bda2626068855111d31944188479f83ce357c0f187470e8214ec2ef8d610bda1544068868b0e26358c3088d668f13153c1c481e71abe0f840f187470e82149c28f82e105b21e2429d86170c3618642ef8d6704aa127c6b090eb14551e260f187450e821b96884867c8a9f0f84187430b8ca20c2a1f0c1e30e8e1d04298851f07c2153c2be83a10bbd153e17582d90a9e14c428f839f0dca05bc55146e5862a151c8538d611a8e0c0c1a68a5d06691b8e0f6865c8d27079c17582e705c20b646c7813b2029153e0f187450e8214b428f869307c2185c33e854f212a10c22a7c79f0a9e0f843a087430dca118434986170da215f40f187450cfa10646b18f6b1b21153e298851f07c21d043a186e508c21a4c30b86d10afa0e7c2a78549062a1d1c17582d906361b8c6b0817316ca05a457c46e383ce1d1c3a182eb05c2458c371833317e228fc314858d165a322c54f46e38e8e2f2c181878887c3151c1f083151ace45945a546938a9203441f083150a8e1a4c5a58d9f060a1a2c32883eb1b361e841eb8d768d271b94230854901a2078c3a387430e821b5411386930a76184430f86e31aca23a47e285df0e370d347b846e38d16194c0d48d348d271d0c37284610e821b442be88e9063a152406886510d261b9422385470e36331418a86e28e37034426b81e70e6e0d346628d5f186635842c78fd50b261c6c256826f0f4d23a6298851f073e152406886e509ae111c1f087470e861cdc61f8d651b263ec418e8bf1095a16fc3e8829b10161c7a3e7c7e510021c7a3cfc1e722ce357a372c1e70dca357c7ce8ae88dcb1524372858f1f3e151c18a834d0dc51b9618a85470dca0d342c6830316ee0d4c19c8bc70f130e446a346e5866e0f846b3831503ce14c429386e507020c141f587891ac61e841ec8d548f130fac0f187450e821a2c6b286170cfa106420383d51aa91b9618a85470dc70c0c5bb43e1862a079c3a387450e8614c4293851f0d5e26240688aaf0f9e1ac436f83e10dc61b941c08bd7093e1e7c19b87891ac51e7e3a385310a4e079c1c0851f17ae127c06881e30e8a1d041ef8a570cfa2f4c32883371ac91b96182879f0dca0fac17887a111d210641ea83371aa923a606881e30e8e1d143a08c090ca22f341ec8d4c8f3f1abc293851f093e1e84372c3371ac51b8e0f387470e8a14c4293851f18322f7424f910107010f8655787cf0dbe262406886b30d5e0c543a38745069a16341f08b9f156a0c0c0f382eb05c20b6412a81531f0e2daa1f0c7cf1312034435886af0a4e147c17082d907c2021425282591ef91a163898d9087c30c544c4834d0f9e0c0c06883e109c21a14068909d1a791a165578547062a0d3418188e887c32abc18a834d0f9e0c0c372879f088e0ec437187370f4a0f847f886848f3f30c41a98c328dcb329465546858d5e0c544c48aaf01a21f3c35886e30dca1a1436f85470f3e23a61a98b768f3f149c28f849f01a2078c3a387450e861d0469e8d4b06ae184c32280b114ae19f44bc86510f3d1a161a6874712fe0c0c058835906ae34f21f0caaf0f9e1b8c223873707621f441a686df1312034435886af062a1d1c29685270a3e1a141f0849f06061e7c328843318110f863e78aaf069a262406886b1062a1d1c296851f07c20264181879f0ca210d460443e1869a2abc3e786df1312034435886b30d5e0c543a387450e863df4181879f0ca22e541f08a570c8a2e3c1798d4a8d0b1fbc40580d10d5e079c0f185270a3e193c34c82b5042608347fa85b511d2127c30c868491d31d1c474805d165d1f3e55789890d5e0c540f187470e8a1d0c3a085270a3e0b8416c87cf093e306c7c88ba10b1e0d341818af316fe19f430d825496ff14b428f843095e71d1c3a1851f01a21d14612852d0f3e19442198c0e8f9f1d0c3a287471312309418a8bc3155e151c0f187cf15e614f4309858f069a0c0c3cf868b16d7358c1a98d4a95e714ec0f381e30a7a1abc2c18abd81a61d223e7c7430e8e1abc18a81e703c61d143a086190cfa14f42c187cf17423e4460d8a57060a3e7c5bb47cf8e8a078c3a086190cfe0bac17382e105b209540d58129020e1f3c3a44aaf93121abc0f381e30e8e1d0c6af8aaf157a306c23a8f911ada2e845798d8b0c3214f45748583069a45aa579c7430e8a1d1c61280d10d5e079c17082d90d16194c6c38b6b0c26411c3234abd8e861d143a38989155e309406886af03ce149c28f849f157a362c34586511b0e303c3098a570c892af6293851f093e0c540f381e30e8a1d0430c867d0636295c1828d44955f079c6af898901a21ac435981e70e8e1d0484e8389181a04cc5798d849313262460f8aaf157a0d34574c31503ce0c6c6934abd83ce0cd48b58ccc955f15242f685890dbe161c55e86b30d622ba435781e70e8a14c4293851f05d60b8416c8b7f04aa3e1c0a98aaf17822a625bfc6af03ce1d1429885270a3e2dfc8b08bc187021e8424f4abd8d5e079c3a287410a62149c28f82eb05c20b6455e80a702a60e045748f870f42095424f8bc095d32ba46c84c1f93121524357831503ce1d143a185310a4e147c61591690bda162c5f08381060a45b424f8c1f08ea45ac6b7516d87d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c5d0857507c215fc61c81e30e8a35ec2b780ff1fba345c3238b2715c2057c6c881bf03820a6c7f74531869a165219ec3e118be15fc699823d067a1d0c1f0857f1fba1e3c570433d87c21d1c2c4858d01a22df4358833f1ef90c360f1853d071e0c347c885310dbe1ac4068858907c2029c19e85b5071e079c0f187470e8a0bac17082d902de1edc506815304aa3e1c5118d190ade05948854531871e0c347c885b507c20bac16c853102de1fa419e89e115e114c61c785750e26059480981e30e8a1d0455a8d1a861b16d41f081e30e8e1d143a1874105d60b64186853d0dca1d2433e867f083207840b785311f0e1e843f48341162616e460d47e996a22c0a3d0c38f0dbe28e468c45318b6a0bac16c874902de1d140f187410cfe078429e81e705c2054c29887b702763ee466b4749871e0c340f1853d0dca1c4c0f382eb05c21d240a98a5d0a621e8436f87ab1b311e863a18b7115411d261c786e50e2616d41f087470e860bac16c8f871b321b7c3a48c1b06822d440b78b028e9316d41f0874305d60b642dc85b702de2bf41a08b128dcb16d41f0874105d60b64053833d067e2fb4809816f16290f560a985890f410c361c786e50dbe15d438982e105b209540f187450e82323c11e8b351a6e19f420c83d50bda16dc697874703c61d142b6831508320c321eac38f07c2078c7be84990a7a34ac19f8c5507aa42bc69246e5871e078c3a287430e821b9433e87490c8e06f43f4898b1a6d1fa60f187410e8a19f42da83e105d60b9c16c8713014e07f40b787e90f770cf429e47a1867e2aca372c7450e861b943a486450c8e0fac0de838f13b61e8411e87ba8f4314b428f8d250f4210ba4edc38f03c61d1c3a287bb047a34dc50987131a5e2be486e856c8f770e3c52081a71a6d1d261c78d99212e2902372c74503c63eba349cbef01a119361f0857f1ef114c61f0833d06822a521c7c1e30e8e1d14298838f1b060cac2b6438f8a62079c6c783e105d60b9c17082d90d260c0c18a838f202a193437285ed1b2e15fc2a78c3a8dcb155484385928c9b0bac17382e105b20e3c80a81e71b1e19346cd8531227204bc0ae81690e92365a1c7c6930a62079c6c7864d1b360c0c18383eb062a1d1c3a182eb05ce0b84079813b02a6101c3728f7b1b3e0e3c69c81df15011b963a3874315322a5c54d854b0c5203f2349c53103ce363c1f081e30e8e1d041a6836d18ce04fc097914d02ba41046cb453183ce363c3268d9b0e8e1d0c298852d0a4e354c3728d83065e2d2c3498d77082e0fc417d8bb50b0e2eca372cd5303c61d1c3a2856f024e001467e46939aa619346cd83e105d60b9c17082d90d2634e412a8003000a319c80a900d19a2126459c46938636079c6c783e103c61d143a086210a7a15fc6cb85ed0aa21a2c3728d9e8c9b425417082eb03ce1eec0a986930c9a1eac69c464d9aee1d143a0852d0a3e2c2c4ed864d085e367c553865315551eee3dd8f871a722d0c3d08d771616276c561864c968714c4296851f065e2d2c84a8d771616276c326842f1b3e07845a14b0b9aee276c58547bb87c21eec67e8001000a319c6a98bd386da17e23ddc7450e8e078c2b781131f0e347c08781e10f762b0a326c7450e860f5c32681a4979b18841f44a998e8e1d1454c4bcb827e04ba5e3c4e5053a41b25e1c29d0e412f06482806f112d223e47c8071111d2e3e4b389d9010e2dea5c3c49b013d249e5448927010e26724cfc8f3133e022c4cd4ab18eb61dc2556c5ed1add029e57c80a6952b1d1c3a18b87152a2ac42c38aac970f04d43a387431ede2e3a5b2c21308961a6c2fe87570fd9284e2f68a1293b7078c3a287430c1e276a597c1310b1a1af254ec1e903490f861f0813505d60b640b687490f1e04ba52ec1e7165d0f865c38a5d03c61d1c3a283e1153a2d925c3c10305d60b640b68bc103ce0f843a481271af2059c7c18ffc9527079c6c5813f18c9297652e90650e912976298851f07420f845e081e705d60b645c381731af629745f18a93206600f25e0cbc302ba2f025e1cd0b03c61d1c3a2874117820f846ad81650ada358418a854f0bc92f0668581e30e8e1d141f08d5b177f442c2b74aeb847a3f42567c6150a7903563a381eb15d603542db8ace972b2e6c043898295332a645ee4b8f8e8e1d0c5ec4b878a62147c17582d9074605cc3db4a998e8a1d0c5f0858915312dfe1aa833496ef40d43e44b718e8e1d0c2ba85b7156d2dae0f3908e96cb079c5b88d78965f362c09d8cf8960715d43a3874316062bf2596cd7f0bda164257cc0d10b0e15d2326c1bd07d61932511c0d10aea17b45114af383ce1d143a187130aea19641ed83d70c4e3e441f58d8721de069a574c42507b52aee2dc8132956b3f3433e4aaf938e26bc03988a2953f1ac44e84a5782de28365c38a0c93130db41a348e988120f922a7c389061d0f862a783e110bf0e4c187479f82d2413a3c4c42107ad107e6b7841f07ad162e1a982fa8a9f0f840f38d5f0a9e0e243c48d650e8a1d0c17582e114ae358461d857d1ace162c6b186df0d1618c42ab81bd022604140a98ce502762aea2c5c3e10f1235940f38d5f0a9e0e243cf8a571ac21d1c3a085e5131230ec2be8d6702ba1d143a185270a3e19141f5858b0aea161c2c482fb014e04b469e82fd044e3e443d0849f177d) (ReplayFast.packedGroup 6 0x2c7c313868b15ca2c1c6bc8389082e15b417e83468b1b042c2ba838f0dbe2daa0dfc1e70c9a36120bbc10b0e820bac16c817702de34640d8c16515c505de3a2874102162e9c2ba853107a20e3c36f86270c5206fc5c88b2900c631e4051410b8a620e3c0f380a70e8a1d0c17082d90216183c30d82550b1a34c46c3823d02ee079c2c6838f014e042c30d8d31047a183c6c381b105c20b6412a87470e8a0bac7da8b9f0b7205bc56f458d8a62029c085861b0c1e0e3c2c686df1a6a1ac435987450e820f6c20c8b470d0117be1a68389068d16362f784190b1a0e3c7c883db0a6117be08587410e8a1a04053861b157116360d882e105b2029c085861b04aa1d1c3a182eb0d2906c617082d9014e042c30d82550c1e14c41c781e70e8a1d0c6c28d911a661b7c11e8177974a1d143a081a903c21a040d384190c560f5a085c531071e029c29d83e103c61d1c3a2810b1b2605dc0d886150d0a3f0c34584611af615b418a834b07120c2a0d8c10b1b2605dc32985ef071e06a42c641778bde042c05387450e860b8416c81b11b22185412a8177174906c62f7810b1b26079c6c2853107a20e3c05387450e8614b428f86250dbe188c5d281b116de195c2178c128bdf0e3c0858d930a623e443598fc31b2614c41e887450e8617bc5db8c128bdf14b428f843282ef079c0858d850a62029c1c786b10dbe05dc30a8d9082170e3c389908b071e1c4c0858d990bde04d47f18a5c8bdf0e3c38980a70216366430a858d047a04b2085c1e7071e1c4c6c587470e860bac16c86df0bea089c08585ef0be22adc095816f0d2517c60f38d8b03c61d1c3a282eb05c204d40a9909f165917be053853107a218941f081e71b160e3c36f853b0a5a149c17582e10e92105c2f7815717ca26222f7c7470e862adc0838a5c82170e3c2fa822f044e029c29883d10c4a188c38981e71b161c5c38a81e30e8e1d142dc85ef0be21b942b781130e6e06cc0f0810b1a351cde05383d10c4a188c0f38d8b071e1b7c1f08c3f0e861cdc17582e1037a06b431a863107d6110c7db83ef0f4e3e64104815715262a122fac0a70a620f44312862303ce0e3c3898d8b0dbe1d1c3a182eb05b217d40d78695974216e40b78ae08beb14c41c7871307a2029c0f38d8b0dbe189431185f50d2a1d143a182eb05b21d242dc816f158a29ac3158b1c8e931d1c3a28743184a2cc43158c028d2b1d1c0f187450ada18940f38d8b07a2029c29d838f07c214b4293841705fa0d242308c8e8beb079c1c787131b16029c3a387430dca2cb45d0813514ba06bc0834531814e0e3c0f385f50a62184c30c86850d2a36143898d8a8d0b1a146cc46958bea029c2988619071e18842c6823d0dbe1a52372c5ed0fbd16362c68d328d2b0b8416c80a70a62188412a86190bea1d1c3a182eb05ce2e840b781fd15c22cfc2dc8a1e8a6317d41c781e7014e1d1c3a182e105b235b46b785310c1e186c6b882551a561b7c11e8ba10b6e191c3f58d6a8beb029c1c781e70aea17d430786191ae21b7c6b645f58aea03441c781e7014e17d434a8d6d0b121b7c6b886151a5608f47b3812c8d2b029c0f3862110d60b8416c80a70c420954309874703c61d142b7857501a20e3c0f3874105d6162436f90971522049c0a945f5814e0e3c0f385f50d2a35e46bd8d6b0c26288a34ac2e105b2095406880a7071e079c3a287410c8e184c34a8d311b0e362c11e868b174d1a562ba80d10bda193636f8d908c8f079c5568d6c8beb029c1c781e70c4218546b68a231add16363898d368a63299c6b743d5972a27ea0bbcd9302ee34ca19fc08912b9029e1f081e3014e07062bf853c837f079c65e838f0e82149c28f8d6d094642d2053c0a716d607040df81e7014e36141c78c370e821cdc17582d90266089c11b822f037607840b78d1515461a4c3f486b315fe0eb4599810a838306fc0f380a71b0a0e3c17582e105b234c412a823d14ad06fe0f380a7071e0b8416c81bf1a62095411e81c0861b0c34570433d847a04ca186cae30d622b6a0e0c1e71b0a0f840f187430e820bac16c816f211e2b8c57086b10a7a0d0456841bf83ce029c0df908f025d06fe7c083e103c614f40f380a70e860bac1708153037e3f7484781c114d106fe05383e103c614f40f382e105d6054c1a081bf0383029c1c481e71b0a0e3c68a908f15ca269452e41bf871e06fc3a08f910d662aca0dfcb6b0259029e1c783e103c60c340df853d0afe029c36f87ab1b21029e053830d03c614f419e864d0a620f841c7833f03820d1219fc3e10afe2f9219ec0a7037e3e947bf41c188c21af2053c30d03c606fc29e838f03ce0bac17082270372029c0e081cf02a5070611383e103c614f42bf8fed071e3e443a181c102563f74589833f15e107062ba81b907c2078c29e857f071e1d0c80f833f093235bc0de83e103c614f42bf87ab1b2218d41f583f1060e351a053cf9107c215fc0f3874105d60b8436f86b31b2203440538f8707a906fe0f1853d061a0f842bf838f037e1b7c6c88d330e8a1d0c32381bd13160e3a0dfc30d07c215fc1c78d33047a0b8416c8255067a079c3a182eb151e054c35e8743071e08f45478745174a1d1c5d0857507c215fc61c873708c2135c2988b8109560ecc2c68a2b0bea03fc3238b27025a36440df81c105361a543d3458d8e86)) (q (ReplayFast.packedGroup 6 0x2d460708ad70fc603bc46c80f110e614bc17283bb14ae1e9c2a3844b0d562e625a5c0eb1392139414e80ef11b203c443987390a5e0b94070820f040e084c1058a2916762e645928b47172e0eec5a586ab1606193c3378b8d1fea2e4c21c8fc09697151c2b585fd16ea1f8422487d0968f14cc17485670c192d0e29482df0d5e1c3407580ed125a2ccc598853305d216d43048b970b720c3459ac2e905ae05ba599c0eb01da1adc35983d4966303ac07686b1067f0cfc4e74b2d855e176c0ba4b29848a06e2593c4430c4e1a6204bc0970987130c0604b1d8e6214c439a4b1789e60372585c43b09b6145a581c21f0c821ab2208c459082d102e205841102152be61b5834895e7185c578c5790db52b461a483bd06952b362bc86110dee1b62562c5cb15870f043054693829a29ac1be85af0d2616c255ec4f90e612ae657a8499156f14ec1f44ab5837208540dd434586da0d12559c58122251d1614f81070e8a04122fac3bd0c3a0b6430e90f50bea0f9a556c57f06952aae2658706954f3eec1814aa385be0ba40a98a98954303b407582df05ae1c5a54dc315022615ca1f0c3e100352a6607880ed00712a5e07880ed00752a562a186190a792a4e36f8594952302bc06b87770ed50f8617282e902510ace15982b507c223aa547c2710de12a1630a81b695030fac0364a6b829a041a0acc84500de20720aac15505ba0562533c215020929761cc8cf494af062c1dd85fc9483084c34c4a3989f2037a515c36d060505160a5814501a9288e0a1814901a9288613f8bb8943f1bdc3694a1383ba0412506c42307ad282e1f5806693c313a41d249db816a02724d4c373029a00f24d2c4eb0d9a1cc24b4c6d50db6184438742ab89ea0aac39845e98bbe17a40c9860c91df0c1c1a4830308aa13a425e83bf02151d26273874890d72f9c37847eb88ea0f623f4c107043a040a091c1d5024604123efc3cb0c151ede262810a8f5719fc34384510d591ea627a91588f4711d419c47a1885a0fa23c7c49721e91d2622781e68e8f455c331853c8e8b085c3a04743855213cc06f4741832a09d406a473781da03bc7ff471784aa027238ac0ed01de019a372c1ab01391a5631083e48d2709fc2d18bb9060d1a162d685af04fe132c385464d8782174c0c9860a8aab0c6c2aa46478a6e16c42d68629878e182a2fac44d0be713bc08545f18a861c9433e45c7854613b404d80dc8b1b07a40874575a21e198c33690088ab719bc887454f88a21aaa29ac44d07ba10ca298c57d0a7e4182296c5050a1e144435982912281149e11187a884070a2c1019050841b083431486988a3f13c415586790e6112c61b5915a883f166c2e3860887df1834304870d0ab615f41f6d0610e1d0f863d1807c871f117c35642ef8c7609fc29e857d0e190bb624b834885d7185c7fd42e786fa0c0a170c53f0c02178a16cc4bf098a0f9a12ec6010b5d029e05391108177029c05d425b814e417a0f3c0a718ed078e0538c0a837f029c8264167814e4172096c0a720d1042e053853481ab029c17740d384b60b4412e40d182ca3272053c2e701a2029c0858611025a0f842c088ef1b3234d455e8d9105b2034c68c81fd02ca2f9406a412d85ce03441f080a70b0223bc16c81fd025a2af43a3874502ce078c0f3868b037e17b44b48b16837f078c09681e70d1606fc06883e1014e160451088ef157a1abc296851f187210bc20f8bb707da0fbc258909307b617cc26b90ba83cf034409683e1014e16044778abd1b26413c1c48d1b14160d2a0f1cabd07c2029c2c080d111de42340df80d1025a0f840538581144223bc55e852d0a3e10bc21084b1142a17b450f4167957a078c3a3874503ce059c2b6831505c2448c0df42e1957a0f84053858101a223bc84641e787c2029c2c080d111de078c3a3874503ce346c5df8d7e83cf0f84053858114420344477852d0a3e034c2178acc825b079c1758cf105c203446988abd034e2dac0de8fbd02590bae17080d103ce34c4053810b0c223e9c6c342e181a2079c69880a707c21d0c3a0822704761b5424e8cbc837f029c1f08581144203440f187470e861d0469581bf0bc20574099822704761b5424e8cb2837f0f8405385811442147c29680d111de10bc08586111ae235cc0df8d6b0d160b9c16c86470aa61544089831503fa0bb20dfc7450e8e078c2b7811307c2029c2c08a2101a223bc6b98d0f20d6043a0bbc13b1351042e06883e1014e16043a1874105c20b6436886d3093a094a068c3e1014e16040f18f76814f029c29d87470e82078c06880d30bc10346053838f02ee183c30a80d11b2634cc11e8fa91a2d03460b480a702ee183c0f380d1037e362a068c10b0aea03442c4812e837f0b8416c80a702ee185412a810b0a620e3c0f387450e8234c411e8af3035219545d34177821615d41c781e7014e14ec1f082e105b206fc0bb822704aa186c17586df1b162dac5208ae508c20e241a542eb87c20b641708177014e095430d8227071e042c2ba81bf03ce14ec0f187470e8a361c6cc8a230ada290418a84610a9e0d2a0bbc38f021615d40df80d103ce05dc6c38589025e059468c4177871e042c2ba81bf02ee079c05382eb05b21b7c11e8d310c36362c2c6816f071e042c2ba81bf03ce1b7c29883d1014e14ec1f081e30e8e1d143a0852d0a4e) (ReplayFast.packedGroup 6 0x27544ef892d12d20ee4270870d0e422dac7e049818de227ea4b9c0e10456021c3d482650e9e1d8c85888ac8f7f14cc17485690c191ea6075873f0e7a27dc5a389f8885303b40778a80845703b416f852901de10a44c1870f04561ba631f863d00d919e60c3838a845714a416f80ed0852260c387862501d6241c14780f1105e22b429982e91302084c22586790c1a25fc0c583bb0f7e1ba41318261045624a449e87a9123a152c34e8d2d0fda07443ad815b12c7007402947a985be0ba464546e981da03c4417818b0896084c39e862501c22b5c3f88a4105ae193c07680f1105e03ac4838043126e1ea437447bf81da03c441782e90a6610a44c188ad1302084c22586790c1a25fc0c5873d0a520b7c386870f0c2218940758907051e08c407086db125a1604272822d15ae20343f887210d3a17b42db83391ab919e607689810e7a14a416f870d0e1e184431280eb120e0a3c078882f01c214cc17485470a621a7430487f112fe062c56b826304c224a449e86270db614dc645856e8c4f148416b86c317522c72214c0eb01da241c14780f1105e22b429986dd04ce10a44c08213089619e436a86270a8e1efc0c1817d031624a449b897f0ba244a23dfc6dd0daa112c109873b01da03c441780eb120e148407082d715ae1fc43f1869b0c9e1cd42da8b6f1fde25fc2e786e9808a25b2313c6dd0426112c33c86d50e7603b4078882f0a42038429982e905ae18344bf818b07762b5c16787f10ece189c34d8fef0c9e16d439a46278ffe03b417485330c1a25fc36e823101d614a42a489630dd21bbc379868b0c4e12dc6c48973171e185c17e90170db11ba607682e90a6618344bf854912c603c441783bb0896084c39d80eb120e03842c38b8f0dd2145c3dec0c900f91ba629780ed0a6612cc85089728cf31cec07680f1105e03ac48382310a42038429982e905ae363433c8731125a139437485470c1a25fc0c585ed22411ba607580ed120e139439d80f1105e03843de897f03160eec56b87a70fe21ba434e47bd81d603b448384e50e7603c441780e10a660ba430485b50e42201c405880d206a2b5c34e817d0dd224dc3e885d3075e25b233cc73b01da03c4417823101d60384299864f0cf2151c34d87e50fe2200456b818302fa062c494893712fe44a42e885b50e3a24b233cc64f0462363439d80ed01e220bc29780eb01c214cc29482e90c1a36044bf85ed031615242a585870b122b5c4b1891d171e24a440687f10e3a1a64593820d125a18944b9893d16a60bf420b861b037619e461344298dba10a436a823101da03ac483879d818a3232214c6dd0a5e148417282d708521cd439886a90afa184436c442984ce1cec07580ed120e0a3c078882f115a08c4070853305d2193c334894700de081c64687250c1225fc0c5823b03e71e7423e81f28463148416b86af16861cc411886690cce10a412080eb01de14a416f86af0e1a03c407080ed0a660ba44e488731736255c46c8b9316761cec25d827100ea10fc26f8207052a31fc36f8c870d3e18345cb818b07761e9a214c6af0a420b5c398864f0e6614a416f870d01d60384077846b08f211cc11c82bb067e1cec3df808911222abc4e3843f0f921ef421447bf81d603b447d893f12aa01bc103843f08521efc3b4807c847303ac0768b8084632d0c29482df0d5e1c3407580ed046208e45c0c08d01161ad448642398d5e148416b87310c9e1ccc07880ed16fa08e45c088910112209c1dd83af12b2173c4a84b818576112c109852905be1abc386833f0e7611cc23580f101c203b429982e916a21f442a387ef0c1a1a6437087a716960224413818b12b12d2e07880eb107a062c4e542398a520b7c357870d067e0aec29082d70e6616d4398864f169608e25bec0eb01da2734044895a867f03ac076833e969703c4076889101120a64413892f077617444ac489181e203ac41e83bb075e272c2e789c2857703ac07680ef112202244514239856e0ad415d847308d603ac07080ed0a660ba42258b510fa2151c3f787e10c1a1a6436f85fb139602244ac42318d5e148416b8b430e6616d4398864f0a520b7c38680f101d6038429982e901de2d2c3068b91046227244398b9b11b22e645cb873b04e2084c225818b07762df43b48ad7018e01f2118c0f101d603841188239115a021c4fc89fb108e2e044fb4b9181e2038407680ef12ae260c4c0882f113225fc118823917031cec109844b03160eec56b8b7d8fe21f8c34c86df0bf52d2e357852105ae2d0c398864f0e6614a416f870d0a8e09045a54b719302021c4fc4b6f8b6a03c4076882f14ae0ebc4bf85cf12d92dae04384bb13f522b607580ed01de22b4043889896a31cf4109844b16ee1a6a5a5c5b501e203ac07080ed01de27244398b9b12ae23645cc873b0976084c225869b0fda1fbc3ab8a57172e173c5c284e3075e1f425a1c52905be1abc38680f101d603b4299892d16662cc44e4887316862d2c0c1818b02fa407c5cb830d2252174c0228b84969703b44ab852905be1abc3868b9b097609c407589c909ca0a7407788d901e221cc39c80e10a660ba45a582cf15ae20347fa864f16a22e5c3068b6b173215945ba83b908921e9a5b5c0ed12ae14a416f86af0e1a2e6c25d80eb1392139407788d901e221cc39c80e108961f441dc83af0615))) (q (q (ReplayFast.packedGroup 6 0x18f44d589af067e09ac105829718291e7634c8b4b01d6272c3c280f1107a0ba416b854700a61d743f085fd0b6a16e40b789a08f1703ac078883d01da23ec2998529003a009c5a089c08d3314cc17486988f0b03ac078883d0a660ba41dd83b9139626fc34cc5650c19047610880eb01da0fb447d84af057603843e887a50a2e1ff43c28ff10ed204744e58b47131a056e10790b0823b084407580ed07da23ec25780f1107a0aec118852f05ca0b7c29485eb03161e74312870f0d5a1aa419f85470a821f6c2c385891382267c08e89c50d3203ac07688fb04e2056c00e88ec82b70b7c299852905d2056c1c380ff05fa15c208ec0eb01da23ec16f82e90c5a1e2c4d5801d02b603cc07f898d041e04723cec0eb01da23ec16f8529151e273c387863f0d3326ac10590b087db084407682df0a5203bc3ce870f07da1ba45be43ed8a520b7c3ce870d07da25a42c085370e1e189407880ed04220224413869912b20eec075892d0e72136415d85330426112c435893b0a9225343de80ed0422022434c895909b203ac1f6892d0e7203c441383bb0576112c11880e10fa2202c55d8780927703846ac869d08d22dda435c68901e203b441389590776038429985290a8e15b434e87ef0fa21ef625584a9129e3e244a9479d87da08c436a879c8e9f0b7c294857d12d11a6607580ed07da24b439c80cb01e2084404484d9057608c429982e901de182430685b50a8e1db4390833f0daa201c405880d095a363481a869916fa2d1c375c56500351a6607880ed104e0384109844b0d3a1f4437583af15ae25440be85d3125d0fb607880ed0422022441383ed12b225cc021892e87db084404480ed07da24bc0788043104d0fb606582110112148407682e905ae1d3c39a87330c9e1ef45be8699095a25743618b2d07d91a6610882bb0896084c07880ed0112209c1dd818b0e7e032c26c80e105be14a41748b510f4e1f442a587ef12261a64312870f067e24ac1358c8b12751ef629082d70e6a03c40768089104e0eec0c5873f09b20aec17280e105be14a417486690f5224fc4aa806f040e31fc21f8c830bda31f434f870f190e449419f474f81e203b404488270bba01144a843ed81da0b7c29484ad095225744a9822b8c721c3a108c0eb01da08444e4874f172e08ac14e8299125a25cc56d422b81da08444ab80eb139214cc174874f172e1824306876d172a09c425d85b501de23641158b990896084c1f680f110e608c407087bd125a1394390880b101a1f4456b83af02fa2e142e98ada8f7b14cc174860901e221cc07589c901c225cc2e78adb170a05f427183af0f4d1e062728bc28edb0b7c294870d0a621c3a3a7c0ef042223641158b990896084c1f680ed12ae03c443980eb139203840c583bb0e9e19e405480da8e9f03ac06589c88cf3062c1678767018a01f2067c18b0896084c1388679019e03243b6467984e212ec1dd818b0896084c3d380c7179108ae1f6821101de2364076895701e221cc07589c9046214bc17280e105be14a44c1822b041e081c1058a2916762c945a38669172e24b41dd84e50cf21c3c3548527172a193c5ba84bb08922f1a33cc0ef11b203b44ab80eb1392038431286410c7e2e345ca84b5088a21aa1f6c21101d6272411880ed05be14cc29482e90e7e1ce439d8c41172e24b45ca86c30c1217241f6422b842227e44c1822b01de2364076895701e221cc07589c9046214bc17280e105be14a417482cf20a21d3c3ae8767132a33dc3c08b750f7a28a403f8b8d0cf21c3c3568b950a8e159425d87db023a2e5c07983bb0b12014c545801d02b51ef610889f9130608ac078887304622d1c3de83bb172d27e607589c901da0a7414a892d0cd22cea4c1c0ed0422255c07589c905be14a41348271164a260c5ca47bd81de2364076895701d6272429780e1059e41443b38cf7132a2dd42938679171a12d422287bd0f4d26563b387bf889242c233cc6250c7a2e5425d86f0845703c44398187031628a45a38b96842308c407880eb01c203b4456822b010e0994423821109fa143c2828445087e112422589e913de27544fc86790f5224b44c089df15ae061c0c589950f7e27da4efc52f01d6083c1058995135a190429349818a5e0b94075880d0ffe1c7c32786a90c4a18f44c047a98a5e148417282d70cce1aac3c1cb1d0d5119e607580ed05160a444dc841f8cd224b2108c0eb0456021c078884704ca22b407080ed083e26540c3820f0f5224b44ef89f70e7e0eec33c828b137219a44fc854b01b6083c0c380eb01da0b7c174801d004a267c858815b0eca03cc3c182108cf3083c33c49df81e203ac423853305d218242e789731f42277a3d4c8ad041e03c40758087108e09940708739052219e220fc0eb0456021c0788847115a08c407080ed05be14a43d4841f056a081c109820b137227e44d68b4713ee0eec334892d0e32193c33789ef09ba1c7c40587d116d6260e31f870e8e3303ac07680870cd224b407888470776099429782e501c230d4355910f16d627ec36a85470c4a367437887fb0ffa1d5c3e8871914ad19a6297852105ca0b5c33486ab163a443a20fc235083d25ce29982e90ba2182220fc22b010e1ea407880eb108e08c407080ed05be14cc29482e912e6060c0be818b133e269c4fb841f0c121efc2da85d30ba2) (ReplayFast.packedGroup 6 0x74c385476d81d603b40508ccf01e20b7c2948873110a08f43598c9911061c2c3a7c6151a0d190e09a80eb01da0284667811d05ca03c416f852905d20b5c146870b0c86324409c8c4700821b561b98ca708ea2f44657469983722ee41f3464385be14a407580ed0142333c078828d0e1604d47f1462790da1adc43e45db81d603b405082e505be14cc29482e905ae0cc423a8383195e1626202861307cd0a3614686b50d6221e2146c8770d6e222a08ec0eb01da028408e8cbb01e20a3407580ed014204745638c928a5b2ac402943ef824e040a1f6c775015d0e1634f856c851b04d409f8039188d09ae109844b20f508c63f08773110d08b611686b50d6627f2116ca9f139108ae0208c4684231e94106cff1015d047629782e501e203ac07080ed05be14a4077823104220474046808b111a208c13589090e7e062c1dd828d045a16d4106892d0e9e0a443868721121a20144048801095a099c67b87570e961bc42fe844b0c4a151c356890a841b08b42da828d01da084408e808d01e203ac045882304d624241dd873f01c20b7c29482ef070a083452b87e10fa212b4254890d12061c3438786c30c710836108811d011a022c177822d051a03b407880eb104609ac48483bb0e7e08c429782e501c20b7c29482e90a8e08ac32787250e1a363448684ad04ce16243d287c9133e33dc81a86f10c4a1ab4485854b041a23c41cfcc6311ed08ae2a3838501da03ac077888d0a5e148417282df0a520b5c39886ab0afa242c109839f095a12a4486822b12050e7e17780ed01e203ac41183bb0e7e03bc44680e10f390e1607680f101d6208c2ed85d911ea011c480422d81d603b4108811d011a022c135890901de223429082d7045a14dc1c2839f0e6a19d45d48677120a23e40398c8318fe17b463d439f870a1894116853701da084408e808d01e203ac045882304d624240c5873f01de223411880e105be14a4496896905221c3448684ad04ce1bc43ff8ad71a3a083c103810e870b08b429c8537051a03b4108811d011a03c4075808b104609ac48483bb03161cfc077888d046214bc17282df0a521c3c1c2890d0db224b425682671b1a365414885ed073e360422585410d52242a116c28d01da084408e808d01e203ac045882304d624241dd818b0e7e03bc44682310a5e0b9416f85330a5208b4387890d095a099c1c2892d0daa0a446c68d950b0e16dc47f8901073e111421f84490896240c48288fd12160bf435486610f760e021cfc0eb01de03b4446852f01c21d2c3d38801040e084c38f88f91216193c887438581da084408e808d01d6022c29482df0e1e243413384ad051a03c4411826b12120eec0c5873f04621484070853305ae1cd439982ef0c2e1b643d287cb0b0233dc3ad86f30b0e23fc4b1838485df03b407580ef111a10fc22589050f52242a116c28d01da084408e808d01e203ac045882304d624241dd818b0e7e03bc446823101c21894116890d095a099c37887fd0fa2111421f844b1206241448586410f5223dc496820b0a5908b614680ed0422047404680f101d6022c411826b12120eec0c5873f01de223407082df0a521c3430882ef0c7e190c48589030a7a084c22584a90d861f444968291045a0b3a177c28d01da084408e808d01e203ac045882304d624240c5873f01de223411880e105d20b5c47b826104160bbc496829115ae203439085b902e623d2177c0ed0a520b7c38680ef0d8618e4036428d8422047404680ed01d6022c29082d709a6135c26a8905125a24041cf80ed04220474045808d01d6135448084d7125a0b7c29485d9051a099c130890d11ee0bbc387428d823a0844046808b01d603b426b892d09aa24042ee88f5051a03bc44684d3120a1ea4485821309fa03c4411826b1212062c39f838b81c20e2a135c211023a022c04680eb01da14cc174860904d6135c26a892d0b9e2402135c211023a023404583ed04d603ac076853305d21824306876d121a12b439d80f101de038428b87690c4e0fbc4858b4700350fbe07580ef01da0fbc446462787da03ac07680ef111a1a6448583ef842642c21f6c0eb01de03b44468449089623f434c890a84d704740758211011a022c076853305d21824306876d121a099c39d85b501e2208c077888d0462038427f83af0772240447e826b0ba61a6449688f512160a440be821322410476108823101e203ac07080ed05be14cc29482e905760fb447d883d0c4e04745be82130f0a13fc1dd83af0772272c4e189bf0c1209ac2e983ef0b6a24b44d0833f053605f413891208f0b03ac1f68211057603b447d811d16fa084c2258627095e03843c2892d09ae1e763c585168f0b03ac1f6862704220aec08e8b7d089603b447d84af01c21e1428b82130f171da48584785842203ac1f6852105ae134c26a89c713861e142ea85d90f161cc4338853c8f171c94297852105be14a4217861d0db208ac1f347858a420b5c1cfc7350e6619d4338839f0b0214f21cfc5210a660e7a135c53305d2173c304411d8c4e03ac1f6821101da1e14135811d09a6135c4e387a91259189e07583ed046203b416f85330a520ba439f87390e7631044e5892d139e1834313870e84d703ac1f680ed11f6084415d852f05ca111421f8449138a271c4df87a9125a1a645a5878b0f3a1aac3568b030cde)) (q (ReplayFast.packedGroup 6 0x44b2232c3890af20ba416b846502de180429f85df208a16b2232c38905c206d61ca8cc0836303ac07680a1194e324c0d88135158d06c607580ed01420d5465080f103620ccc0da80291f5506d607880ed10b2009c49441b1869a2a9a056c11d0a420b5c2ed8577015a1b540da40ad81d603b405084650362176c667811d0a5e148417282df0a520b5c3858cc7015a332c39886a9061a32dc345915f18410c362bb86010a7e1782056c5db0a86193c07580ed0142331c16f85290e1606c46678465023a15dc2da8c2f0a5e0b9436b863b015a17840be86010d5a0c3407580e101de272446c8b9b173a2e6414e84e50dc23fd410990268c7703ac07680a10e2218ec64c823d0d7d1b5e2a180eb01da028408e857715b60c3611e8fe5193106c616f852903621c2c18641b1823a176c2bb852105ae06c436ac7310d23150c5a6430d81d603b40508ccf023a176c2bb852101e20b5c18680ad0e62150c31d8c99047a20f429e86710ce621c4432807518d118ee30d8690861b176c23280eb01da0284667811d0a420b5c18687310c7630bc2c283b30c36197c64c823d0b6a03ac07080ed01de2684460892f09b201142578ad90b9e1b5a31dc0eb01da028431d86918766047231dc0eb01de186c3388673193208f46348043155d0c36186869101d618ec35a8043140918ee075804313a10c3607587110d6e1ac41868043139d176e23280eb01da0284667852105be14a416b8733036a1c2c2ed863b061a1adc348c30d0d6a2c8231dc1691981176e07580ed014233042ed81691629176e07580ed014233042ed81690619176e07580ed0142330435981691625172e1d9816e8b3f15dc87d43b38aee3fea115d0371fe906d605680eb01da0284667811d0b0a03bc31281b1036a18543078c99199608f44e488d9173a08ac14e84e50e262e5c1dd828d0fae1ddc1d980d6836b06c405681b508ca03ac07680a10a4214cc7d0859f198205a41d28af68b3f14bc17285430a7e324c66586ab02c62c5483f8b1088cb0ba416b816c851b062c2fd422b81da255c08e8585051a2a2c2d285a717362dec25d8271004e08aa146c0ed12ae04742c280eb014218ec13680250b462e6c25d822b8dea2d7405841b58362047405680eb01da028411581b50a7a16642cd863b151508ae0d8811d015a03ac07680a1199e28b407580ed01420a34359811d05d20b5c660822b192605bc0b28b130b2e14f2146c11d0c4a03ac07680a1185e16144c2853d051a200c611428d823a03ac07680a101e216742cf8bdb008220cc623422b836a1acc29e80eb01da028466080eb01da028408e857b194e03c419b8339069a16dc60d897f0b3e009c11541b5823a03ac07680a1173a2e5c29e8577157633020d8c11d015a03ac07680a1199e0b9416f82e905ae0a342ed8c99192606d40d884d70d6211942e586910a7a15ec2bb8ca7198205bc23a81650eda2b822e5cc9305d20b5c36a8cc102de05942e5469181d603b40508c930a4214cc17482d70d2233040b7816520591a4629b80eb01da028429782e521f6150c65b86ab0d21119607580ed0142333c17282df05d20b5c257846512ba1db634c8cae8d2303ac07680a10a86332c2da80ad185e04742c280e101de1db446e88db0d2211ba3b6c0ad0eda16d407580ed014230bc08e85850a5e0b9407082e905ae150c29f86ab02da1b5e56e86d715bd1db608e85770b6a02b407580ed014230bc2c2852f05ca038416f82e905ae057402385e10a8614fc66586ab1f2e32bc34c8ba517421b5e225846e8dab15dc64986d502c6172a36ac5cd0a79172e57085a50b4618ec53141b1985e161429782e501d6038407680ef13a2257c46f84d9095e06c42da857721f614f42a186ab174e112c2378ba30b9617345c4804715c511be0c583bb191106c664982e905ae33040b781b0836b03ac07680a11926176c64c8ccf015a0a3408e8c2f0a5e148417282df05d20b5c11b822f0d6e1ad43b68caf08ca11d42378ca70af614f43c28cc102de1b5c0b281b5175242cc66541b581de232429782e501e2038429982e90c162c6c43083bb0daa2c7c31f86ab0cda06d23c2c57b05ae0b7c17282e9195e14bc29080f101da43ec2a18cb7085e332c21090bd12fa3284444836b188e009c5ea476d81d603b40508ccf0d6a1adc64985db19320a3408e82e505be0ba40dc869903a2324436b857721f632dc094811514bd1b5e64982e905ae33040b7816516411b5622586d68bb703ac07680a1199e176c52746438af6189e1b983488bb703ac07680a1199e08f4056811d05ca0b7c17482d70c76176c36a8c468bb703ac07680a10c76047400e85db0c4e329a31dc13501e203b40208c47005200944a7428d81d603b405086150c1e0a3464c4627826a0dcc62381391fc63242146c0eb01da028466586e703da31a2056c0eb01da028466780f105be14a43b6828d0e1602b431d86150c4e3262056c0eb01da0284667876d015a189c0dc8c988c4f03c407580ed01de08f441e8819104e21e443184d9095e0a741348a91076701bc0d440ad85be14a407580ed0142333c078876d051a1c2c3218c2f023a038417480ef17721e1464c823d107a215c40c882710de13642d485a5095e11143138875076607743d281511fe20074056478585be14a407580ed0142333c078876d051a) (q (ReplayFast.packedGroup 6 0x21c456811d0b0a03b406582070426082c4dc81b5135a19a449680cf07aa2dac59987db0ffa1fcc40080db09ba27bc33785db0e321a3206dc0f101d602b40548087108e03843e883bb0e3e1a3432785da819f047429782df0a5230d431f8af30e15032e05680a904ca0e2c45640a9815a047407880eb01c203b407789c911b221cc05480db019e0acc0da873d0896032c56686ef125a0a7433c8b970746151c1348b850c9a010c56d426981d62724078804510e5032e07788d9056606d4225873d019e02a4078887301d6272405680e104d22e5c065867884d303ac4e480ad023a1484076853305d20b5c134829d053224b456d85d10c161ccc6088734857b185c804426981de236415981b508961cf406780db015203c4439811d0b0a0384076853305d20e8c2a3860b04d22b5c15e87ff1516009463080410b460f542bac4bb0de909a607788d9056606d4225873d01b602a4078887301d62724056811d0b0a0384076818302fa2a2c56d82690b4e17441ea8b7b125a12ec37a83b509ca2f9a1d1c73d0b0a317434e8b9b0fe2169456b818315150ace06780db015203c443980ef015a04742c2852f05ca03844fc82b3187a1ab42a38785172e1f4c37542b3815a27e406780db015203c443980ef11b203ac4e4811d0b0a03840768acd0dde24b439c82b3172e062c33c8ad70a0a11143ff8b8d0dea18f45cd42b38c760472067c0db015203c443980ef11b203ac4e480ad023a161407080ed0592081c109820b036206d45928669125a1394067863f0c820f545c684bb088a1bd45b387fd004a009c3e88a8b171e0eec2d38b96819f03bc46c8213036a081c0d8820f14520b1408e852f05ca0b7c29487d30aea2e5c38580cf07a9036e07788d9023a14bc16f85290c4a0acc5cd870b01b6081c10981b10aea06d206dc0f110e60e8c5458183015203bc46c80ad01c2036c287850508962f7c0da877313f20b3a06dc0f110e60e8c5458025030603bc46c85fb0a0e036a2fdc0f110e603bc46c83a31516009405487f4856703c443983a3151600940c180ef11b203ac4e480ad097617ec0da844b04261fdc06382b28bf71894078887307462a2c0c180cf172e1cec05480ef11b202b429782e501c21ab44fc87d30aca28a45ba820f132a0b3a1d1c625015203c443980ef11b203ac4e480ad023a14bc172826907aa1cec25d82bd058a061c0c58a29172e1f4c2d381b516f6112c1da802711d632043b780c906bf1d8c03e42bd84d20f5425d80f110e603ac4e4811d0b0a148429980cf172e169c5bd83b5004e0af43d9835f008601141988adb170a174c1d142bd81e221cc08e826907aa033c5cb85a716f602a43b880b2819f12ec39d80a901e221cc07788d901d62724056811d0b0a14bc17280e101da033c1dd81b50d5a27e42a38b610fc21f8c3ab875d15ae189c1038a290362149c3348b75125a112427287ca84d302a40788873023a16942d48b9716f6009c25c82690ee223aa134c0f110e60eec0c5811d0b0a148429987b30eae0d7c2fd8395066216d41d18b84815302b408e82bd057e09b4054826904e22a2c5928b9b0b4a2e5c0788873077603bc46c811d0b0a14bc02980db0eba111422587e1171a06d42ff854716051ec637a83b517cd1e160c583bb16451db607680f1105e255c056811d0306062c49485a50d191bbe29082d70e661cc4374c60f07651b862d18b308daf0eec6428b608aa70ed401387a50f620d7a214c0ad0daa047456686250b0a03ac07680ef085224b437480eb01da23ec14e84d901e2209c29782e501de0cfc59884ad0dda1fcc3fd88010eae1c7c32786ab0a8e2d842a989588dab04745668625015a161429782e501e203ac07680ef011602344118429125a1adc26b82910d1e243413386ef0fe61fec40087570e3e193c355854716c2154c484468f81de03b4374468d81d603b44bf808713ed18ee23185da8c4f083c02980a915ad176e29782e50d5603c407785538ace1baa231c53305d2183c34f83b30c1510a629082d70e661cc43328577169906d605681b517310f5605680eb01da0f521a7c2910e3d06d607580ed16e106c605680eb01da2cec4d78089127d02b608e80eb01da02840d88c47015a15e40da86170db21b745798acd05be0b94663846319220d3c64c81df038610a431a446381e203b40a68038869f185c2bc81bb0cee14f20dac1b5015a187408e80eb01da02842bc86d907ce0fac36e8acd198e03bc03281bd0c6906d6172852f023a02b456686a901d603b40508ccb05be0ba416b8caf0aa231a42128463036a438c65041b581d603b4050811d015a15e40d88c470c4e329c5668cc7185e14bc29480ef05e206d420b8bcf11ca2ff44f38b8b17f225c41a7844b04ca28da231c2d705be03ac07680a105ca0ba4657855118d2332c212852f023a02b456686a90af206c46238627194e331c29480ef06fa0f6c650841708c606d45fe8b8b12e22394347868d04ca2a1a2a8c52f0a4210ba232c579208906c60d880eb01da028408e80ad0af2000c57c8ca0836b0b9416f82e905ae0fac1f89105195d06c607580ed0142329c0d8833501d603b40508ca7192604740568acd198e15e45638135027232442328cb70aa2332c57987250369154607880ef0d16176c2f585510aa60c542f0c1130035176e2d686dd217e) (ReplayFast.packedGroup 6 0x3b447d84af01e220f403c80ad0576084c225873d023a1614070807f125a135c0ad89bf036206d411683b507760ebc4e089cb1386169c2d1864d133e0cfc4d0826d0de60a6c89f422d815a02a407580ed125a06d426b88fb095e01e415d844b0e7a04742c2852f0a420b9407082df0a520b5c07787d10ffa1f6c19f870b0af22bcc36d861f0c3a2f240ff8433155d06d616f85290d5e1c2c59841b181d603c441e80e10a8e15a40d8415b87721e7203fc0a901d603b447d84af01e220f403c80ad0576084c225873d023a1614070807f02b6151c0b981b18dae272a0b9c52105ae18042ae8735057a1cca0adc0eb01e220f4070853305d2056c4e5860b11221e720adc0e1019f0eec3ce407f81d602b405482bb00f204742c2852105ae13fc26a84d31386271c03f80c91396033c39a87330ce219d480440cf81d603c441e8213089616d4146878b0fc5032629982e90b9e182a03fc0eb09a6271c27f85850a420b5c2a3807f0bfe272c300855d0e6a1ccc338900880ff03ac23980ed11f612bc15d82130b0a0b7c29487e10fb2265467b89bf0fb6158c19f84650e1501e605480ad023a161429782e501e203ac07080ed01de01e404484af011620f445189cd00fe033c29386ad0fa626fc2a380c91396112439f8b610fc226543e8820709ae107c0d840cf80fe02a40568079011203ac04589cd095e04742c280ed0a660ba43128acd0dde1a3c496833f09ae2cc413886f50fe6200406782b716961c842b385b50c15033e3128079015a02a4045808901d62734347833f04e212bc08e85850dea1fec3ab87f3100203b456686ef125a2cc426b807f01e220f429782e5019e0ad438f864f0d56151c2b380c90bfe272a067c62500f202b4054808b011203ac4e6868f067e09c4257811d0b0a1bd43ff87fd01da2b34377892d00fe1ce407580ef114614bc17280e105d20b5c4ca8ad7137e0a6c2b589a10d56183c2e5407f815202b403c808901d6022c4e680ef114603c441e84af023a161417280e101da0b5c4c6820f030e033c3128acd0dde1a3c496833f0e7209c437a87f90ffe1d8c8088ad700fe0a5c4e281b10c8226ac0e281a103f5033e05680a900f2022c07780eb011203c441e8187139a04742c2852f05ca03b435486ad0a8203240678053004a009c4cf89c10b52168429e833f0cbe198c3308617045a2abc64640cf81d603c441e82e50a5e1ab4064854701de228c0c3820f0eb21d743b187e10bfe272c2b287bf137d03261dd83b9139615944df4079815202b408e81730852032406782bb01e203b44138913041e03ac47d82e50a5e1ab42a38585018a01144a8815b12b22d843f0876700f1056e29085330c020e92067c2e50a5e02a421486ad0a8e033c32780ad01e203ac07680ef011a06d4478815b0dd624220adc0eb01de03b405680a9011a22340788823023a16145b087d70fc220040ad82ef125a09a635b834e82b71d9c0ad40c9815a02a40b982e50a5e10a43568547023a16140648527053203c407682bb104e2564134894c85330b9429780a908521ab42a380ad023a161407880eb01da03bc0468823111a242447e826983160eec5b084490fc21d743d6805300060c820dac0a9015a03ac07684d709a624b43d4890482e703ac0768b7d011a242a067c0a90a5e0b9421486a8819302a429782e501da03244ad84290fa5032605480ad0a5e0b9407580ed011a242c36a87d2815302b408e852f05ca03c407680a912ae20bc0b981870316247434680c9036a1f4c2b384630d55032608e80a902e602b4076895701e220bc0c5868d0eda0f540c189290b4e259c25b83b50b36061c48e82c5059a03ac48380ef1132161417280e105ae112c067807d00de01c4064894712ee1f443e687fd0402179c49e81ad0cf614f2067c0a902e61db41ea80ed01e220bc0c18929023a02b44ab818b0d1a169c4b384b7076a0afc16680eb120e161407087610ec633dc3e486f309c6033c4b640cd818a03340a042658cca14f20b9c0eb01da02a448380f1105e0ba416b8043126e05cc05480ed01d6241c078882f008a25b40218937015a0a64496826904ca255c08e85850b6a174c3c090a90d190a6607680eb0152241c078882f053225b402189370bba2cd214cc0ed015203ac48380f1008a20ba134c0ed0152255c12080ac819f1abc29082d701d603b405683d50152255c359892d0e62193c39985430b6a14bc17280cf0baa2d345c886ad0cbe43ea132c0ed0152255c0758907051e03bc44c80f1105e02b408e85850a5e038417485130a0e0ed41dd83af171e1a344b685a70b32168c1ea892b019e1bcc3ff8ad7041e081c109891d128e06d42b38ac50e8d033e056852101d603b416b86af0d66032e49685cf0e6502a605680a9019e099411a80ca84cb03c407580ad0152021c423811d01da1cfc39d868d13f6168c2d289d90082009c61640cf81e203ac05680a9010e211c08e852101da0b5c0c1817d0316267c4d3868d0b36169406785d10e661cd406dc6170db1033e07880eb015a02a4043884703161a3408e80ed0306267c2d389d90b4a2dac1ea82650b0a08b43ed87fd0ee602ca065c0eb015a02a40438265115a038407682df0a52032c27e8505087e1114225844913de27a40da89d50f52277c4968ad713021abc599863d0e15032e07580ad0152)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3522a8c7110d75152e0b290d28a6b2b9c577452782ca2952289c2411ed113fe0f48fb889b312f42628348896f070c89744ad892e0f9a254c39b06ce0d1a239c31308df0e2467f834a88cf0c6c8984465a2121f12231c31b22450af624b82bd0bea0d2a224c3f10f1110fe0e18a9c88670f94214c4192179107e21190bc87ab08f47d343bb8e221ae21b8c37102150ed62518078875f108c7f943a38e7e1b5a1cfc0e908dd09ae073826a871f038c5e3438b89ae31ba1c2c0e716a10d7e1d58b0a84070984101434f91de0d1a19fc27116cd056e29f815a8617085c53342eb8afa0baa111c73b1005031e11180c680ff112c03f428d87760a32177c54107090bb62bd8af885c315dc17042bf89ce14d215ec58105d90aee30b85f0856f188480042b589761f6a044c2a501110ace1548b168537115c581429985622af2133c2b1147108e6112838e846b11442ad422d854a26920dac621037506c631081b882e7133c5d6415b8c0215ba08ec2d505c607ea06dc4270621033e30a8648819b111c2a4869a8197130438540c9831a05b2063c4570fa502b60a68102815305fc2fe40898d9a13ac399407f84261a6a03cc52101d603b416b811d0b0a02b4054807f01160234044892d019201e427d84ff09aa2404063890d04ce1bcc3fd875701961ccc39a857901b5032e07680f101d6208c2da85cf051a2422063c0eb01da02b4044892d015201fc046808b023a032403c84d51202134c48280cb08ca031a065c52105ae176433a8734818f0b7c29480c681930b7c29486af0472031e377870a80f302b403f823501d603b40568079015201fc04580ef011a2234109844b01e2208c39e811d0b0a14bc0708533019603344cf8263018e12b425584a9121a23fc48185a301922422063c7ff0b0a03ac07080ed0a2e1bcc063890c819b03b407880eb104603840668517076a0eec47f85a71211033607580ed019d032e03c80ad015201fc04580eb01de03b4046888d042603c4411873d023a0384066899f0196033e25684ab121a16a447f40cb815a03b407580a900fe023407080790e7a022c078882301de223410980cd133e112c08e858505ca0ba4065890d018e1f2c3ab85a51212062c36b81730f4e151c4788261073d0336131818315ad032e03c80ad015201fc04580eb01de03b4046888d0426112c07888230e7a04742c280e104ce1bcc56b87fd0316060c3e88909133e0ed42d388fe811301e405680a900fe022c07580ef01da02344468213089603c4411873d023a161407086b709ae0a44044890d095a099c37987fd0ffe1f4456b83b50776060c47f89090b4e267a044c07f052202a403c80ad011603ac07780ed011a223410980f110461cf408e85850a5e03842998089095612a447f89030b4616a4484899f04c603263c285470a92428447e4089823a02b4054807f01160234063829109ae1adc388807901d603bc076888d08961cf417280e105be0b5c3a588010e3e193c329865111f224140448550818f03b407880eb10460ed41dd88ff0b462422044c1ff0c422bc434c407f80f21cf405480ad023a03c407580e101da0aec225821300fe2b340638089095e20f4377892d09ae056c05480eb01da02b408e807f159a031c04486ef125a135c078883d095e189403c82bb08961cf42c280e101920ed42a987d106661fbc1858a40819302a405680c7011203ac076811d00fe2b34377892d09ae03c441e84af00f20aec109844b0e7a27040d880eb01e220f407080cf1395031e07580ed015a047403f8acd0dde24b405488fb09b203c4413862500f20aec109844b0e7a161407080c70192256406582bf030624942d385a5129e1ec419f40cb81da038415d80f1104e03ac47d80c912b20a7406683b5045a1b844a740c987760332063c0ad023a01fc56680a908d6119c5e88d7480ff01e405680a90576084c225873d023a03c407080ed00fe022441380c712b20eec0648925019a12b4255833f0b52253a064c0ad015201fc04480ed01e2209c06389590776062c03c82bb0426112c062807d0eca1d6c0108052818f02a4056807f0112136403c82bb08961cf408e80e10532031c28b87690576084c22590b0818f02a4056807f011203b4063891301e2209c03c82bb04261cf408e80eb076a0ebc1dc894f12a225342d38569124a03240c1892d053a06d411640c7823a02b40548089053203c4076882700f20aec109844b0e7a148407580e105ae03341da83af129e25442d1833f018e1abc35880ca818f022407680f1104e038415d8299019a0ed44a785a3067e169c49581870b0a08b437980c706be1fe214cc0ed095a12ac19f85a3129d08b607880ed104e16140708507076a253c2d385a312560cfc56b87ff0de501fe03c80ad01520aec109844b023a03c407580ed107a23ec257807f045a0ed41dd89c1139606c62d3899f04da00943fa407f81d601fc4c680f1107a01e405480ad023a148416b81b1076a0eec44889c113961cd439985990b46036a0d8c2bb01d603c441e80ed11f612bc109844b0e7a161429080e105be14a416b878b0ffe1f8c28b847309aa1f6c4e1833f0e161b040b989cb0192173c80485410e6905ce2a58b6080ff03ac078883d015a0474076853305d201fc5a5818302fa267c4d085a713820ed411681730ba2182a03fc0a901d6) (ReplayFast.packedGroup 6 0x47207ac031016e02e407180e702e6061444e81c701d22044070819b025a166c07a419b8172038c0738173030a22740e380e910220384451812b113e0a9c10a80f5842e228444d80f50323064400688a48323038c073889b01d2204426488ed115d0616140815082e703a407180e70172204416a82e3032e06440cd819f113a227c44d88af038e04ac45180e901c6039c05c8811001a07ec45281ab099203d445040b9801201740c2805d01c603a441d80b91096017c421862d006202dc05a800f0a160b1c16080e901c620d40b98837038e03d40e286f482e7038c07488350a160b040a881550332161442486f50ff61d5c5fa84cc8173004407480e3001202e441b805f1086017401880b7016a1454288883f030a05440aa8199032a16142d48849106a2fd4420854d0fc20bcc3d68320817303a402f80e30012210c02e883b006202dc05c8219026a133c14f8099108e003c0fd8201106a04047b6856b01ea05cc3858ce70dd20f4c3348cf2899f04d407480e300ba20ec01880b7016a0864070883d025620e40c98c1d109220d408080f5038e1324266c011107d132616582c70a9a42945fa42a7854e17ca23bc3d308fd071e09d813f189107163fc9011038d00c6264800901d2038c01888370992078402e883b001e20d408080f51f1a334a018c4c9167a00c40e280e901c620f4420805d00be210c008883f06020bcc64f823b048234846648d4e838b1324140803101d2038c59e8841038a0864070829f04b204b43a08553031a066441a8011040220e4424883f0a9a13342c3884b099e1c3c36586c917a22ea442383491ad2355c23b8cb4899b058c68941c58a160b1c16080e901c6130c060805d00be211c267883b1086212c31681c5107a0a7c12c82530d5e06843d786f0838b18b4288850b058e0b0435a86f10ff240443dc81c507f208ec0018c448993039c07480e310221324018c2810062133429280c0899303a407180e71022227426488a30256227c153819102d9132607180e7113a03a4408829f04ee094c0d588a109920154005816d1136040444f80f502c6334a266c031175513262648068806700cc266479b8f362032476c3cf11d924ae08f8102925306548a74925812a09dc802491d835615ac03180a2817f2a640858371017d166e10a859a92271bdc2bc8acd0da613ac25e84a0921710840f590c3224507de0fb81c9036d242630a81b8920f12f4275810a91fb23f47238e3b08ea38e247ed02508f611e476c456b8c420f9a26cc4d90ad523ee71f86df1c8523de04e82a9037523d679386df1e3d23c631081b691df133c06047938f262032266c4cd018123b60cf805a83a318540e881b70e8a06e20c9c2a70326035246fc6110c96191422d821f0d55237630088db8b5e16ac14184c70e1515ae226856a8ac715f42b148d9897a1134273810a9117222c18248c98812127a460c3cb0b5522b6151825491330954151809e91231d241b481e30695222e183874907cd1ede1828303089a1eda442c16302d23cea441c1271fb521f656884cd070d0e8e07483a2873f1cfc1cf438f8e720e3a15ec58105790cfe39d833e895315fc254441b8e76106a43cc227158121de23080a490eb02d40324873893a2ce2438c393216d21be879810690db09d412946d18dee1b42435c23b034d21962c0906090c7049c082486188c22ab242cc391061d1ec63d887bc90af0e4486548338dee4082417c6010ad91ef618787bd0219209e16a82528dc71604371466f8b0219ba401c165021a15342df47ff8a82403a3fac6890ae51fc621090cc85ef108c17b83d68fc715fc34847db8c1e1a7c3224719834e1c6435e47d98af615fc30442f785ee179a3ebc12701591f4e2bb85b08f9b108c7b547c588ee0f6417c83368c8f14e437b8acd0da6191c3dfc2d517d115c630085708f7b044c8a347bb85621cd23d8c5eb0b7d1ea630890088ebb1bdc3ae8acc8f3f1bdc325478b86aa37421dac6dd0b61095e16b852905be095c1da47878d0a041a3c2c2411fa11db627887328e8f07b43a347679e6215fc7a946498c1e1a7c32447658d3e19f23b0c61f1fed1d7e2c08f768ebb1b4415287348eb307a48934751843e153a3a3cdfb03d2396238cc6dd037a192a38ac0031b791bce11d867486ff14741c0437986f20dfa377c49d0c851bae16a81528dc712741a446e185061b4a238c16b209d11a6153816c883b401c059435184361ab20becf9f066a11a42388351198a012c027841d02fa014c3af85168daf106466246d58726439a35cd03500fd19e606286788d671c9436d411b82361e1c3f146b1884e07b403b469d82c6421234cc49d0db11a3e09d8f388d1b0e640b58f728cf3109c03b467582d204ca337c49d069519a61cc83128c9b04ec2d046419cf208ec7af463f87321e7a313c3eb0c4d0b3e3a882ce8b1b04542c6446f88de42da31dc399216d189e7dd83008bf710342fac329060117c61a685f08be7064406a45f1826a014401e45e788460c422edc0d520ae14bc218437f86fe042a2e9c0b500cd174620b87148b9709ec0a945a78dbe090435e45a58dbe18d205fc0bf007d168611d81308b370a7c06a437186ce0dc22ccc68b0dc515be36582790e1515ae1a58ad10be5158e39286d0855b0ab406f455d81de03b4032455b89821c1a2a9c14f028e)) (q (ReplayFast.packedGroup 6 0x741c183870af6125c3c7841915ce0d2a048c5290a6600a400e83830de234fc26781570f5d01be310840903a6192a017c1e910dd00a6160881500de00bc371802905be0ba416b801d0122118403c82c702a1024616080911a460b04037802f0dc6328411d87ae81230b041854029858201bc01786e31942140c0628028805f00bc16080f101da0324020830b18a100a616080f101da01040148c50805f0324160846918a2348c69d80f101d603b416f82d7005e02446508253047640a44934091858234ec2348c51005e02441908d48812301bc31285110936238403c402f858201bc09f8d43106600bc2428510805f348c16f82d71942094c11d807908c20cdc01780908583000c16084691032313c2818c4d03d217ca234c0f101da1742160c00301e203b4234806f0d96000c0028a970582312a014c80f01e203ac076802911fe0094420402981e203ac076802f0052208a40cc00507691c2e23a833680df1c2c0378815952e3142037c70b061601ba409c47515d1203e07880eb01da26744798027106d0c2e000830a8e17000c03780f101da11a6002803b076b1cdc625430b8e6e33720abcca104823542037c2df05ae095407580ed013a055c16f82d704aa0c2c23481570a520b7c037870b05ae095403c8461000635246508d51101e323c6a1857b0b6204d42d041579a46000c0ab406f85be0b5c12a80eb01da02740374321800600047f18cdc80df0b7c16b825500de055c185c80f0616311c15c8ca0861701e42308fad0a05055e69182b9189d01be16f82d704aa01bc0018d2280df11a403c8461101e01bc6508ccf02ae1b7435e41579f4a204c65d857b0b6101be407846900f211840ab8d51061601bc35e857b07690c2e00e832082af11a4407801d05be0ba40ab857b0616203c03c846101e203b42d886dd0d7a205409c9042902b3f8c67d4157803a0b7c17481571026168409c8fe319dd204e1ac813f151101be28180eb01de350c09f81a9133601bc45b480f847608f466746278c4e0f62281c503188603c407682b91532203c63a4503902a140c634855d037a1cdc4358c708a07157428182271026408c63848138e6e204c636425781d603b412b809e902b0004636481381d603b404e82270f5920461c48af4899f1264267480f911203223d7cca11f5a31d207ec11501f91eb609c81308f3714fc3b04799942e290c02489968e2f15fc2a18fe48deb03b407782fd00cd095e24c849d04ad1bc607680ef21c2019a15cca9905722a5a374c8890d9f032454c46cb85be0b5c24b8079090a094a364c5c30e6517ce879855c8ba30324020458781da03bc20380668ac70dac18145158d9e4182288c52f0a52174212bcaa10a42095a285c357066d13360b48ae48743089c7d240c9826a03245638d0881930b5c06485210a660e84266450381d603b404e44cf81d603b404f44cd8726133419a84cf026a0d3454b8027158e3132267c0eb01da24c40218900899b03c442e8163066a0d3454b8c4d06aa2a9c68144698a420b7c29482d708d113260f686e6890b03ac07682df05ae2e1c38b446984b2129403c440d8c2e158a190c2e905be0c2e0a88a1301fe1572165c2b9069a0ba416f8151059603b43c642cb85d20b7c0a8873701e203b4077855d0596019a15cc34d01e203b407782b90e6e1574033878d05972d4c1f590dd00350b1e39b8252858314bc076852901de157403381dd082d0ae616082df05d2054c1b982b8858304d41a68131044e430403c42b9800a3382153c40d0826042a140c61b036d09f622b8068819f105406741c783c207160e788f0833711845e8419388b6443a0c8c7090e1e1214263856a82e709e412c412d860e0cba095c3bf03c6414c197411d8c161ba430640f5848208f471a40e1889a131c08540d984fe1c2a060c2471991025e28a82cb0572140c04ac5b70bfa2de43904031812e00c415484f701bd00c6072803101c6025407480091045025e04a803101ca03a407180970012208c3a1882c812f025401880e501d200440048829061220aa04ac0e700620394071888d05521d0c44b80df09ee225407380e501d2203c0068309112500c609680f500620aa407380e1012a085413e80d5012e05cc06c8197054e1d0c0608085023a068400680df04ce13dc0318191032604ac46988d50612235a0c9c0e71186231418488c68323142c16082b90a06039c45e88b7117622e445f83d30d6e1e6208ec0310552025410a81fa8183037428c80c081b300c4154821503f604b401880f504fa025c07380e9103e05cc15480e1042a0b0415c8503034203640538193102605c406f8267040213dc8448577039e047206cc819102a037c13380d909ee2084042881b0d6e16f4390879b048505ce0d58924812b05cc09680f500620aa407380e901be036428e8095207a0b8c234805b102a204c095881882e703d401882a9050205cc81e809501b1061629b85aa82e70b8c1858150825b00c41548219025a025402e903c825b00c415480d8823b071c676813918b503d601882a9016a036205cc333090100c605c80b5006102e607480e301ce02e440880f501e6047444e8281185216140c880e701c602e4074800b1021047607480e301ce02e4408800b026a03d418580e901c6039c05c881101c2040413e82a7113e04ac451812d0356) (ReplayFast.packedGroup 6 0x97c05583a910aa01ec0488481015e29bc4918091090213443b588010eee1f041ca8999051e011406b8a7501d602fc2748a79150629ec35b871f084a11fa1cac4d109da13e427b8a7b150629d4148839480f709fc1418285124609e4537825f05a2146c22d844f08ba29fc53c88b504261b3c057876f0ec601ec374c0df13311b3e04286ce8903021c045899909da29ea1d4c01504fe0a1403240ab850a09fc263806a80fb0a0c13f83a9015629d413c8a6f051e0a144918087094e141425a84af14ee29ec27482cb012229e422c88b500e2084c06b877b0ec601f21d4c28304fe0a1449183a9097229cc1e483bd09010ea6141827904fe0a1449183a70a4a1cf407283a91fe21e94223843d14e229e407583cd090329d4022885487530ea4537438794de021c39e80e504be29dc221821081570a0c13c827f14de0a1449180870e7a039412f838714f202ac374876b1fe220043e0804510aa120453b8443157e1e9445a83ab002a29c2240c28304f209fc537828f050a248c04382cb01c229ec2788a83072b1adc3908395090102ae13f8283070e29e41428923096a02ac2268a768dd309fc141827914de0a1449183a9810e097c0574387850609e413f8a6f051e0a1449180870e7a039412f82dd087a1bc43bc87770eaa3fc437480b106be1d2c00e8a71075a0ea453e8a73070e168c2658b408dd309fc1418285124612d453b80ab08aa1ba2055c28304fe0a1449184af14f6129c05580908de3035c022807110aa22d400a86e9861229c2055c28304f209fc537828f050a248c043825f05ba139c2758a79150610f432886e90e4620147f8804510aa016c00e80aa8dd30a0c13c827f14de0a1449180870e7a039412f82dd0b6a16dc53e86090b4629cc25c83a904211b9631e86a88d9f021c045899914f613b406e46cb850609fc16e83a707620edc5398a7d070f132c2d1912b222e0e1a35ac3b10f4a3fc4058801d004e1ace02d885485930b246d3813f1c7d199e0dc81fc8c5b0a8c06f45f3898a0f1404845db88be089435445d18cae1c7a2d4c2cb097a0f741e38347093d166e39f901c8b0f137c03a8a908a9f199c22884f10a9d15c61de904880fb01c403e454f8f06153a2aec6190f41154e13982a100f114ce0d383d90c5a1af2258c60122b9035625882ed01aa158a297c13f1f1614a635a81308a4315fc288c36d01e1140e1fd845d0609136629f8570899f38942108e1a890f0a9c1824485890e0d22234c1391ba1102e2da8720880b04ec74d42c9827204ec6d7420b886e039c20284d30416145c39f82c9151a022c543420b8eea1da444390b1041629ba202c4370a362a2c53d820b150e021404380dd133d0ba620382e887c313b42798bcc876b185c2be86b286f30c8c18143718c261014174434f8c3a4022190c31b05f50c2e1c987a285d30ba41f242ff8952121c04841d184e601e2003c00703a10ba6003888a85cb001c3db42a7800e0a9a070c00701c10b7e00384d88257001c09542d7800e241a165c00711b10b1e003859a8583001c44842bd800e0de215cc0070579096e003837084af001c2a941e7800e102a0f1c007144505160038144837f001c3a44159800e1d12085c0070e8103c6003834e814f001c05340ef800e096a076c00703cd03ae00381e281ab001c0df40bf800e420a048c007021501e600380d4805f316481f402ba18a0f5a014c2ff0621008e7ca8310803f0dac2bd85aa800f00a407680f10dd2001c01485030a5e148417280eb01da0b7c00f80230002161c88b8ce90862105404884230aba00ac06281df005e1b9464840238052140c17282df05d20b5c2c39117017e315a00fc02901e203bc19581270035001e03c8023000e1cdc01485870a0614bc29082e501e203ac07682d701de07ec218802b005e01c4447801f102d00be07880ed128a007c433402b8a0603c407580ed01de01d45e0801f02b1001e014807901e60bc4281852f0a420b9407682df0a520ba416b83b50b0e313c62b8431084642040038c4d03f61dbc0f48945140621bc5b1878d0b521c3a011c079004600ac01740918a0614bc290842308620242015c0290b0e14bc2908431012203bc078801b0e6e00ac2ae402f8052161c16b82e505be0ba462b85030a5e1484218842304ad008e014850305ca0b7c17482d70572008c2c3842318ad008e01486f5004500ae07f8503084634340178d28804703c407580ed0056208c01188fe805703c4075802b003e210215cc2c105720242160c07904ae0ae601482e505be0ba416b85870bb5095e079850305ca03ac16b83b5189e07ec62681e9136d01e6014850305ca0b7c17482d704ae00042c3807902ae315a12bc0290a06161c674807902af0c542f340bf87d62832048c0f101d603b4422801f120901e607880ef07c100a6048802900f20b2c29785210a6614a40ab80bf070d055e281809100520dcc03c82cb000a000c62583b5189e00bc6264091805201e4294853305720e0a03cc0290a6614a40ab809108c201e416f82d7058231441858256858300a41b98aa305821cdc69142c18122118403c82df05ae068412bc25704a5055e367838281930d2c7e78bcc812300a40488c51153203241b98d43026a1bc469f834d01da03bc03384091a922a4c6a886cb0e6e2a8a048c0910de234fc29485330052))) (q (q (ReplayFast.packedGroup 6 0x5042608091086e16d45388a7d076e0a1449180e504f229bc16880eb15060a447e386a508a21c1c53c86af09ba42e20a0c1410a8e0a0c13f8a7b06b602a62da828304fe01ec53880ab14fa0edc0508395050a248c13c8a6f04be0b7404884cb098e29cc53b8441051e2a0c2ee8a61046202a21adc28304f209fc142853f00f602ac12f82d105de0d6c22f856c86b729dc537892314f6022c5388a7d076e22d41058a7908a22afc53f42ef850609fc03d8a71015629f41db80a1050a248c13c825f05a203841ad4141850609fc03d8a71015629f41db80a1072a0a14491827914de097c1688a7505de050453d80b9098e0384048835b94f2116410588b4828313040a0809085df14fc16886fd0962167c417865f0e610506260853f01d6177c2be856d0d4a1c1a075c4c10d8a1cc41778706817329dc22083b701ca0d6a055c0a1072a0a0c13f807b14e20a1449180e504f229bc16e82d1015629fc22380b9150603ac2e185c90b9e29d41d581410c1a08e453d835b89aa42b2159c775110d08e626086c50e622ea43834141850609fc53a8a7105a21bf4398853d0ce20fb2075c2dd05a21ccc37e860881730a0c13f80ab14fe028413c8a6f05ba0a440758091028229cc2d1860d0c12151c2da80b901c2116453c88b509ba19447fa90d100fd02e616e828304fe050453985a30c1216d43068547014203ac04880b904f229bc148807b14e202ac53f844705b60b4411c8a7909ba19447fa8807206a1a6c34b82090c4a29b4383879b03fd08e6141827f14ee168c13c8a6f050a248c12f8453116a08e43298a6d0e8626640438abe84730a4403f87e50fce20047f88723110e23ac53a8a7b003a15c20a0c0a101d60244141827f050a08e40a042078566021455f4141850609fc03d8a710762028413c8a6f052202ac53f8447072a0a1449180e504be145c3a58775100205042da8ff50ca2194c53c8a6d01c20e1c4cc80af010a0aca0a0c38b050a0a0c13f892301ca02841ca807b14e202ac53f844707621d2c40080eb012209e4537829105ba182430585850a8e05041038ff482830a0c13c827f14de0a1449180e501420e5403d8a71088e0ec43e587b305ba097c1478713070a050445a8a7908b229dc179835b06120ce21c5c285050609fc49180e501420e5403d8a71015629fc22383b10e962004075809104f229bc148871f040f1944103428f81ca022c26b86b481d70a0c13c827f14de0a4403d8a71015629fc22380a1072a0a1449180e505ba132c38284c114e6182453d83b10b6a1adc26b90b881730a0c13f807b14e202ac53f844701420a1449180e504f229bc32780b90122132c26384c1071502e638880ab014201ec13f80b90a820a3c07586490c1e038433e428f817215042a385230c9e0a0c13c827f14de0a4403d8a71015629fc22380a1072a0a1449180e505ba18242c286fd0b46165c539853d076218640a08a7909ba1d2c3e5838510021ecc45a871f08b21adc53b8a7b05e6127c198835a828309fc0508285028108e626e820794f20506070806d88a601b2075c5410a8e148c327828304f209fc53782910e2229fc2da882f0e0e1abc81d871d08a6201c35c88b48173193c141827904fe29bc148807b14e202ac53f844701420e54142892301ca0b74168860b0c1a16d42d18a73076241bc27286e8815702841ca828304fe01ec53882851246039416d82dd0156182c30680eb0e02168c54186ad04721a9c539843708a222d41d98663076229e453684dd040e01cc0a040ab85ba02841ca828304fe01ec53885590ace281c0558a83075214f42cb86090b6a17142be8a7501720a3c381840b8d4a024205cc4e1050609e413f8a6f0522028414289230c9e1a8c34f87230122156c40284cb14f61f0c539808b0d6e02e21d4c28304fe02840558a830ace281c1ca807b14e20a1449180e504f229bc31b828f0c9e1a8c330809114f2132c26384c108760e2e5398a7714f60ec41c5428f850609fc142892301ca0b6c12f90c90d52176c53c843708ae22d426e8a77041e1f74858801d0ec61b2c3e440ab8ab20b4414780aa872b09fc14182d10e7e1ce439e8a7d150629fc05580eb0ab20a3e35187310d821b0c29e40eb85ba0b6c305860d0aee1724380853d0cbe1a9a055c2db05a2024437f87030e661cc4356853f0b86197c29e40a1850609fc03d8a71050a248c13c8a6f04be0b7428c851b090202ac539828f01d61cfc39c8a7d150613e405f84eb14ea29ec050833319521f641a1428f8a361464141827f05b61104223843b14ee29fc53c863d0dca1ab421685f9082d03ae24084d101ca1ad2055c27f050609e453782851246120428d84d10a3201ec53880e504be0b74055885501d626641478395101a0ea4227851707560edc53a8a7d017e13a42d18a8314f6182435b840a889f09fc141851b0a3229c439c8a83017e13c453a83ed861229e21d4c51b09a20a0c13c827f14de0b6c2208447087629dc53f8a790dca139c278864f14f62a0c35b871e872b097c16e87750162007402d40eb8902039427c84f709e62a0c53a8a790e720fb41af40ab84fe0a0c13c8a6f050a248c240807b14e2097c05783b914de248c240851b09a21464072876b0eea20043e083951332011453a80bf09de2a0c53c87390876145a03dc285050609fc491827914de) (ReplayFast.packedGroup 6 0x20144058ff10fa202cc2238855079a29c204ac3a707920f141de885514e229d40c5854909c2025203ec28304fe01b428e852500fa0f141de8a7114ea02843838365093e0f741f640a180da147429288c9050609fc03d8a7f00da01f41e28a710a920f2442a818b077a29d428e83a7050a248c072827914de0b6c12f82d101522a0c14885b71fde082481e8a6c80fb0a0c13f807b14fe01b428e8525050a248c1688a73097201f405083dd093e02a454180ab0173111c2258a71002222d2055c3dd00da14ac28e842f050609e413f8a6f05220a144918a7309721cfc03683a701ca193c055834114ea138483840ab850609fc3f1827914de0a4403d8a7f00da14ac1d382851246039412f82dd05a218e45d483470cf604ac0b78a6d14e2298410485490b7205fc7f740a98e661f8c39840a18e020a0c13f8a7f0e7e01b428e83a70a4a0a1449180e504be0b4453c843d00fe2a0c39987310d2215fc2ea84a514ea021426d821080ff10f439f806d074e1494142828304fe248c072827914de0a4432884dd046241bc2a485b714e20efc53a407d850a0a0c13f892314e612e403d8a7f0e7e17ac036851d074e1494072827914de0b74168870700fa1cc454182910b5e15dc2bd849f07ba29e421e865109ba0284837407d8bd6236c28e85250a6e14ec2bb857b0e66127c1ee867c80f717ac036852b0a3a149413f8283050a248c13c8a6f05b6097c16e82d10c7a1b94356864f0a8201ec383807d0b5e15dc2bd8733093e129454183dd010a0a4453c84dd00fe3fd4050c5b902e901fe53984b9041a201203ec51d0a4a0d942ce849f07be14f203dc2db00da14ac372863d01421ab2036c27f05060a14491827914de0b6c16e806d094e13ec28384b5097212bc53b8a7314f601ec541829100fa29fc22b863d01221b9435684e90c9e151c53a807f14fa16dc7fa88090eae17dc2c2855b01431b1c3ff407f8b461824175855a80fb0a0c13c827f14de01ec5418291050a248c03684af14f612d453b82cb14f212e4539850909f6129c12f82dd05a201f4328899909da024422a8459116a02a453e85a3225602842a386af0f9e01fa054c21314e229e43288a6f05221524066826b0fca05fc400822b14c102862d1912b0c12156c29f863903ce1f641c0407b850609fc142892300da12bc53d84b914e612d453b82dd05a213ac16b86c508aa115c22c873314e229fc45a807b14fa168c89585c3047101ee10982d1050609fc1428923095e29ec27586c50e661cc42a1864f0b6a12d453b85070a9203345b287ed02fe1d5c53085f70bae161431c855a80db0a14141827f124609e453782db05a201ec53880a1072a02ac53e80eb01ba2a0c03680910dfe131c38184c10e661ab453d8a7f0a9202a405c8a7480db0a0c13f80dd150601ec53880ab14fa0edc0508285124609e412f82d10a4601b4228845f14f222d410586c50e661cc4332865f0d4228b4383406d850609fc0708a77086e0374541807b14e202ac53e83b701420e54142892301ca0b4453f854902821f443a587ef0fc21f040368a79040e1ccc39885b50c9e17f4162869a840f0a14141827f124609e453786af0d8a29ec045847680db0a1413f806c82830a0c13f807b015629f407080dd150602841428387050609fc5388a7f0a920a1449180e504be0b4426984db09be29ec53a89990d8a0a6439985430baa1774530817f20fa29b4339853c81c30a0c13f80dd150601ec53880ab14fa0edc05082d101c2115c177845914f229fc36288b50a921ccc39885b50c9e2d941c2817f09b629842ee8a7481bb0a0c13f80ab14fa028403d8a71051e024406e845714fe15240a040dd81420a3c0488437050609fc03d8a71015629f41db8395050a248c13c8a6f04be0b4406e8a7f0a92081c1ad84dd070f01b453c435b8b0a039416e82d10fa21f842fb87d50b6a05d206ec43701ca114453c84dd010f145c3ba80af010a021c06e899881d70a0c13f807b14e202ac53e83b701420e54142892301ca09e416d825f05ba0b442a380eb06b6161437e87050e6602445418437070e29bc148854714fa29fc2b685390a82199c536865304121a6c81a859b02eb05d45304387886e114453c84dd19020e8c00e86b286b703ac141827f00f629c40558a7d076e02841ca82851246039413c8a6f04be0b441ad8a7f07522a0c1478091086e114453c84dd0a2e1dd41c3428f81420e54141827f00f629c4142892304f229bc12f82dd0996131c2608a7314ee29ec220828e87530b4439987350dfe1a8c048435b81d6151c141827f01420b441038a830e661cd436086c31705081e141827f00f629c422380a1072a0a14491827914de097c16e82070122132c2608a73051e29ea103c28304fe050453b827914de0a4403d8a71088e02ac53e83b701420e54142892301ca097c1688523046229e422988b506b613944cc820714da194c03f838b8fce3fc41c3c6cf015d0d6e10980e50f3908c626e86510fa2202c3f7871f0d2e1abc312870682830a0c13f807b14e202ac53e83b70142131c070809114f2116426e8651070a22d2075c28304fe01ec0558a7d01420e540a084c1012203ac21b853f0b6a151c141827f14e20edc142892301ca0b442c286fd105e17dc35184510fc21cc453c87d109ba2a0a075c27f050601ec05083950156)) (q (ReplayFast.packedGroup 6 0x2c4d443238006368c0028dff0646387c0a680ad064e29ac0e7900d1c290c9e6f7800b05dd0c8e0028dff0006368c19381030646073c70a800b05de40346f74327800a37fc19181cf1c2a07540018da3026a050c52785a11c4e37bc0778b3910e611847c28e18864700146ff88631c3a00146ff80031b46041c08281350646386c19380b91c310c9e15c8e27001e21d442d8dee8647000c6d180051bfe041c09a810507a202e470c800f10ea42f46f790d7099e403471087171c290bbe05a803885cb14c446f42e38dee16b216ec6b70b810b5e30c83b2859b234403a88b2858f0ee43d242c5928625c432b897481cf038c07388a885830924369419d8e4e1cac35582e30c1504a60ce8128857f1ce489042b389b61374522422588be0894355429394120a5c1498a1885533aac18d8eb0853b132c2ce870c85230a7438f428f879e067c306853f0c1106fe0df84e706ee0b92142c51d0a5610c213cc363012109de308879e84db45440e7815920c509ae0da86830d02150c04442698c2215e436842618a7e12c212fc6830cfe0a943b641b787fe02420c1c1cf02b206da012c1830049090e16982db0392095211cc6dd0afa185c392840d0da611841138d4107b108c631082e884571874174421b89e618b2109c1d3150908460e7903e841b074c7e9890884170e4c67a4209847a323a103c29f05520272090c1210205080e8198306834709840d182030f2e090a0ffc277013223ba0fac26d1901079e13982c6835b13a41de8090830f15043b2417f86fa17e20bac359027e16520b7c1350fd1050630c83e707ca120c21580908217101c7f4853b0692042c182412b88462da208dc4f309ee2ae2085c2fd07ce0f8c29d82c081c3086c33680e081d72f14008806881c3157c5d840dd835606b488a40cd813e18b405140c785ba0b8c0ef40b986a63ff2059d15500cd02c62298066815f0d141b68389154d02ae26e85d0804b2f7c012852c8153160424240a1840a04240fa409597ea153408d408b87fe0c1a043c29f021501fe30988e880fb09c42ba407b81ca12ec5f382b480db06742b487de80a70c9c1824027850609fc036802710aa0f34538805314ee0f2453982f3079e29f439f83c305a2097c16d827914de0a14491807b096a14741d3852501ca01f428b87c90eea1ee4057888707e6021453d83d10942128c363834680fb0a0c13f806d004e21541e18a75079a29c41e78a7d050a248c0298a77096a147413c8a6f05b6097c16884e109b613545418a7914f61b142a7851f0e6229fc536864f04120e2c066402780a601b413f8283050a248c13c8a6f05b6097c168807d0a0201fc53883c5077e0f2c5398a7514fa009c27084db09aa062c5418a7914f61b142a7851f14fe29b410486cf051631ca03fc2d104be0b6c142827f050609e4537806d00a601f4491807b14ee12d41d386cf015e1dbc3b890350f721ecc03f8a7d010e29d41de8a73004e0bcc1f9835d08da0ce2043c06d0a3a09fc14182db05a2138426d84d509c62a0c53c8a7b13321b142a787430e6229fc536864f0412033203fc25f050a0a0c13f892300a629dc25a827900da0b4453786cf015e1dc43d9876f0f720b6c03e807b07820f1c53a8a7309c2135401382f3150629ec1b083f90d8a1614312855a80fb248c03d8a77096a14741d380e500fa29f439f808680fb01444918a77096a0e9c1e583c714e229cc02082f3004e32041808c5280f729dc29584fd0882110c21c8a7114fe29e41e283bf079a0f2c2a78a7314ea215453e8a83052216dc059876b0ee220043ab8ff514ae193c2a386aa80a701b4142828304fe248c072827914de097c03d8a7d07960f3c1e38a7110aa29cc029850f088e10ec53f8a790c7a08d40638a6d140e0a2c0c382050839014e142828304fe248c036807b14fa0f1c53984b9078229d41e78855079629c428e83a701ca097c16880b30ee21dd43ad80530a2e0d7c27084d514f22a0c53d86c50d9216a2029c285050609fc491806d00f629f41e38a73079e215401383a7059a014a03dc06d050a0a0c13f892301ca09e4537873f00f629ec257807d078a0ef45388a7500fe29e4159835e80ff0a0c13f807b14f609e453782851246221c141827f00f629ec036807d077a29d426a83c514e20a1449184af0e7e14ac1d380e504f229bc16d82d10ed63fc440087a5088e29fc372854f0c9e09a4541407d850609e413f8a6f050a248c03d8a7b011612bc03683a704be29cc03e84d514ea0f0c42a8027031614b4058407d850609fc13c8a6f050a248c03d8a7b0e7e01b41d3807d14fe12bc07288871fe202e43d2407d850609fc539807d150609e45378285124601ec53d84af0e7e01b429583a70a4a039416d82d10c7a1b942a786ad0cbe29e44438ff10f4a10ec538832307d2105a03ec28304f209fc5378285124601ec53d806d0a560b6c14886b709ae01f453f86e50c9e1c7c851880480fb0a0c13c827f14de0a14491873f00da0b6c12f82d109ae1adc148808b110e02843b5871f0f2a193c329824314da06840ff407b8e7e01b42958525050a0a0c13f892304f229bc03d8a7f00fa1abc37e86f90d8a2a0c148809514e612e403f8a7907ba105c05484e114ea0efc18140a9850609e413f8a6f052201b4142892304be028438f864f057d028625c83a701ca) (q (ReplayFast.packedGroup 6 0x1cec03e8189040a09c489f4297852e081415a871f12ea2c1c6038c0504e202843c880e50b350ad6402880719ee1e440508933056a2c1214bc9b5159601245a7429584f6087c03c82890c4a07740a8801d006a0a544a1833f16b50a5603a82051086240c4f689eb03161fda148c1d104ca1c7c4028cf705861e62132ca5314be291452d892108721cec107c3ad00f507464c88a0f009228ea0c6c2770c221bdc322801504f6087c2bc85ab0d4203b402280790e5209dc30886f70c8a087c2bc86d3002a09ec03c824f167a019a076c36506de0244248872704d1011600a82d50c221bdc32286a10af216ac13b804506f60dd404887270da609a424a81da81af240441580431261011630886f70c8a15e402282650da501c621c819c808b18442bc853d01ae011400a8195031a051c30886f70c8a1a8432785790b56161431286af0cca19b4335826900e207442458099035a02141c183a701da2ffc5dd8c17041e11041c740ed81c6088c48d896112d625144b88979126a25f4102844109c60a542dd841a81af011400a81470c221bdc32286a10af216ac2c286af0f521994335826900e20744245809b013206b41c189f113ba24144fa89d313e6279c1d3873f09c202ae220807a808b184437b86450af216ac20c81d104ca005430886f70c8a45240428195031a1a842bc864f0b56161431286af04d201cc2458495013202440d680ed074e0114336853c808b0a4421c80d7052e0afc0558044852f10e407184df00ea06745a4830916a9035e21c80d7008a038c26f819d16aa01245694045808a23e206bc0d7057e02ae14b80ab100a33dc16189d70612278a161c4b30dd90afe5028223121d035e21c80e309be0a540ce80d700ba1ddc25a858705861d2a148c29109be0afc03a829501ae1dec3be8791101602ac52580a1160d0afe4a1822316b50a46481822313d9067639d84b30339074600a814705aa184437b86450af221b434a8fe503a21994134426f85aa076a116c5230a560e0a038c071078a23020edc1d310d9074625f84a10a3a0e0a0cec7a519ee1bb20bdc0e908760b1a094c519097e1d7208ec2af014d025610281090129039e2bc86f70c22066407780790db21b4c396872f0e52122c073852b0c0a1aaa073c40b0c1501ce2bc86f70c221b4c13484bf09da026c250407188b60cba012c269159a1cbc0e840158af21bdc2d686110c8a00542ac9008802b09dc0e98833004a09a425f80150af21bdc2d683c7012218443228277043e1aac24a82eb0da609cc1c3405d92de24340248938802b184437b86451066009413485790da600541e885790b5a0f1c22f851b097e017425083730165009641985790dee16b41e386110c8a09dc10f8071097e0092038c8330af21bdc2d683c7043e18445668273054a01e4303860300e209943ae40158af2184400a853c80e3146c0ce405d892a0264048845f00cd009627580910d4a1a84012872d0c06076c03c40258f7e182a00ac5790dee16b430886450ab2005436c86d30cca08b200ac6110dee19142bc85ad0ab220cc1e3827704e6074c00a845f044a199408e826905aa12fc048849504a5005600a84190c220f9413b81dd04e61bdc32285790b5a156441983c7043e1614357802505aa0a9412782a30c160474562826905ca1aac25f8bc50a3612841b984c3053e017470380051c55009613b81d304e6184437b86450af216b42ac821f00f2180c038802504d101c61c2825280bb10dc22d805d00ea01cc45388a5111a00cc458405d911e011426f8071059a232c46688cf0e720eac03d4045936626c44dd803389b60eac39d807a804b1994355851b0eb900562bc86f70b5a18443228277043e076c0738437002a09a456682a500f2181c13286aa802b039c28284fd086e09dc0ed88330af21bdc2d683c70c22191410f85850c4a1abc25f809109d613b4273801517fe279c60086ed0a7a1fcc2ac88010d56193c1484015878e10dc25f80910922139c2768495035a143428286250d5e110422280150dda1fe43fe87b90ee60fdc1788383003a280c012805d006622ac4718045103900964b08565065d00565dd8aa911ce017400a897b004a2202073c27703a6076c1af827703ba074c0ed88330af21bdc2d683c70c22191410f85850c4a1abc1b084bf01221a9422f84510d420f9429e822d0da60e14250838706e616d430185cd098604a403c82890546039c0bd820f896a12cc4bd417b87160fd2073cb0101ce2ffc4f38c01148e2394552817b04de139410782be87171ed43a988010ffa1bb44f98781182d0e1e413860a870b0264033422d8af21bdc2d6822d0b92191a1b0c27703b615e437b85ad0c22191410f8269159a0a9403c860304ca1cd21afc8330af21bdc2d683c70c22191413b821f0a360d7c134872f033a181c03c435f8a3620cc2bc86f70b5a0f1c308864504ee087c24a84eb0da614f42ac86ab104e04721aec39909990a6e195911710c6049c513426b91e218845e6869504d61a1c2a0829a86b702dc122809c825b0dac82d856280c705a419e4041860e0c0c1df82a6802f0b9c1be8a6b029a02b41928329025a005c031804086b30d6470c91630646385c1ac8e1907262a9a1acc3231c2e03541b685211c3e17e4710863f1c390d1609a83ee864f0c9c056411f80f2078c08f8100864f) (ReplayFast.packedGroup 6 0x1ce27c87ba80e318443ae406d8d3e183c322827f0c910176173837d029a02b4535806d20360172033c155032a441a02ec103060e0c0c51085b30b6215dc036405b850a0b2a023ce6303d23942022c44d016100de09d8dbc80670a2c0d14025899e109c2118f3e802b184437b85790c8a00540128199006614f42ac8ac480670054012827704f6184437b8645043e066403c8047054a09a42bc804501ce016c019803680b709dc00a827b0c221bdc322821f004a066403c8047054a09a42ac8514808f15e437b86110da61ca439680470ab214f2023c60b0a561aaa022c2af05421b4a019cbf30a861aac3a885230a3600ca01bc015004a09dc13d86110dee191410f819900f2039c2bc853d0ab2182c292851d0a561aac394866b04d200ce13d81dd07ca054457784a0804b184437b82770af2191401987db0b3e16ac3528025012e1b643698be905aa005413d805c804b1844019859f0dee1f6c2bc8025006e09a4278875c806f009430886f70c8a00cc35287db00f5009630886f70c8a09dc10f80150af216ac01987db00ce00dc01a859f0086151c2c286250d5e011c01283a70a3a0d943ae86cd0132011402d82c505861fec3ab80a101de05e42ff89871292195c4bc405b8dee15e42d5861100661f6c0338015006a167c01283650a3a1d7402385850c4a01f2022c6f70af216ac308864500661a943ed806700e6005401a859f008a1d741a685850c4a01c402d807d8446021405040719eaa436c799405b80b63d941c980d680b705ac1cc8930804b184437b864504ee087c00a85790b5600cc35287db00ce01cc01b8035008e14f42cf80430abe01f403885850c4a1abc04884d100b6009427584910132445c1c1801d04ae051c14480950312083c1384095867e1cec16282c3096609c43fd8cf701da1d5c5fa817b1061009637b85790b56184432280330d4a1f6c0338277043e0054048853d0abe09a4012872f028e039437b85790b56184432280330d4a1f6c033807304ee005413d866f03a6094a02dc6110b3e2d7c2768268806b0f240cb803500b5011e2c286f70af216ac308864500661a943ed806700e609dc00a807d00e214f42af821f0b3e010c01b8047175e2d5457e887f012a2fc2023c04710f60c244404047808e2c341848aec812f1b6427586d280fb15e430885610a79019e308859f00cd01ce1de81ad017e09a2038c6110dee191401986a50fb601c4039826900f7139c21a407389e210d2038c0330c221bdc322857900e2157c29e40718c221bdc32280330d4a1f6c2bc85ab002a09dc10f84d900ce01c41b2866f01221244012826f159901c630886f704ee15e4322821f006613642d580150b0a1894357804500fa0e9c1e48073023a01ec0388a3d132628c45238a5109c6029a038c07109b6137c4c7407183a201c484d8a4280f7038c074883480e701f41d380730066136402286110dee09dc2bc8645043e1f6c02185470b5600542c286250d5e1b4c01b80990526025c159829100f61cec06e86571222286c0558a1c81bb09945254097947a294c5188a4714a2293404b84e1014f11040ce407d806613640228bc500e61bdc2bc85ab0fb6019c30882770c8a087c02186a5002a161431286af0122134427584950da62cf401b829305220e0c00e807d147a264c0248a1080fb01ec19f89210cae244203dca5f0cae2892039c03309b21bdc2bc85ab0fb6019c30882770c8a087c00a8269159a1d74152851d04ae0392033c5790c2204a2022c0330dee15e42d5861116be0f94039404381ba445414f81fc806f0a8405340338dee15e42d58277002a09ec3088645043e161431286af00861aac112875111be14ac28d8437008a019c01b83730cde2cf45d585e1203200cc2da873505aa1d32019c1db0066213451a8a31146628bc25d818a806700cc0c683b90e7601f403d87fb0eae0a3452684db147d00ce428884f0066214a0edc917122a209448c891b123e136c1d580e9033906365248a511486296425a818b89b60e7a033c6f70086237c13b86110c8a089410f86ab0af216ac0c586d9067600de00a8bc5045a00dc033418b808a184437b864504ee087c02186ab0a360a9439a85d9145903b64a0865712c9026604c8b3c808b1bdc2bc86110da609a43228277043e010c355852b0a46237c3a885ab002a011416a814703b61274072cbc50705011637b85790c221b4c134851b0a4609dc322821f01de01141b980a187ca1282022c277002a09ec3a640438dee15e42d58277002a09ec30886450d4203b4022804300bb0af43a6404384ee184437b8645043e00542bc85ab0d4203b40228c6304f601e439486d3049e2cf413484bf035a0a8c2a981e70512193c2c286250d5e1344273818d052206240c5820f00ba07740a880350022028438f88090eae010c4eb8bf513fd010e03a8ad3008621a2050cb7300ea281202ec43900ba039425a80a1052a28140248b20852b1ce438f880b071a1f42050cb5517ee2bf438f87930141083e21c82c30fe6200423e871f052a083c0718075033a02841c68afe841f1cec4878a01041e279214ac73b16ae252c1078b6c831709ec31281dd02a2007401a801104e222045868bbb181e2d8c04ac18b012909c619f896b126a0124482418984f6087c03c82890c4a0a5c14a89e717fe2fec5ac897101c6))))) (q (q (q (ReplayFast.packedGroup 6 0xb62019c015004e001401940999d1a066c744403381a238ec19d80d10c32391c2cf819b1c81009e00a834302ee39c41978c9f19461abc0138e6f005f045409d810d021e057c07e80330261009e0bb8e71065e04ec30b802f1cba0b342be8725013239d40e18fa7044e0ed436984c1004d026634f80990cfe10640f082c6805f05dc738832f0276185c10682cd0afa1c940988227005d05de19782c501a205dc10b8e7286870054002832e867f10147e48e9e865f38dc068832f0677082c71e432f81a20cbc199c0b91c7d0cbe0bb832d842e3902192c6890c5d0c865848e7085ff31ac5e642d9837a40fa130c3910f6105de392860104c20c341c4815d0f7904260e181a502ee042457d42cd858639ca10bc39103d705943d841b59d2e3ecc6fe415b842e445a07cc2ff066d00a625282d90051034e23a90e5066d005600a910d01a10056068801501a639dc73c81b501a6392c00a80d11c6e0b147258e6d1cee39e471b82cd1cba03e473881a3177903e60f5815b01f10b3673b8e790c420b347388f9f08c22f3420c831306660bfe09d85290b290b362cf80f985da39ca069c0d301f10aae17082ab0619034e00280d2852f059419e40d3802a034c0688e47036b108458c40d381a603e20cdc39102ca04cc16e833881a7034c0028e3d06360a5a069c015059a034c0028e32828f08f419e813102ba04d40a340d381a2066c0da80d306120bfa069c0d3000a391c71f8e3511f603d41a981eb167e2aac59b43098c4206220dac1b505ff001471d41b5800a06d20adc111021e0574089830d02b61c44344865a836b391c0da86211c6a03d40f5833d02623ee40ae82fe836b167c0da42ff826a051c72042ed82ca0e44572419b81a2001471d8613036a167c71f819b1f0906d67208165022205940f58e3520aa06d2166c00503c23e347194015802a39dc07cc0051c89005606880f91c960bb472782cd084200542248e56802b41d400a42ed869e0b32172d0311d1d0b165878e6e856b38dc2318e3c81f30ad413582cb000a03e472e426b81a238dc13582c4819f0f4430880cf044e3ea2135c42104d63fcc721426b84d6005215ac0d105ca39b41a782b485cb03440028e3b069e0b1216fce63096e3a4a166d0311ca50b2e30f8188858b40c471f42c382763f2215ad0311ce10ace02e85770d250abe36e86ba832713640c9815a803307745e2801920cd071654986df069a44da068cdf301a207141578df3141a0342157c3eb1f2a179a135c3eb0f1108461088788846b0c5489141c59c9a08d40688e6b04d6220c4318e5f037a07140d2426b9cfa107c6f9406983ba284c0078068846b38e40028e6a81a339346f980d10eb239ec72f815901a102265e68695036a09ac27580890e4a454a068ce391c9a08d40688e81087e37ca11ace391cf6397c31082c481a339ec03f84191cf6034473e8235055e39ac1598e81142a0ad2159c2af1cd60dc473d42af81a210a473e4235883239340688e7d1cf6071472f90bd046239aa068c0d11cd6106473d81c786220c5488040d19c9a0b0c06882b31cbd07160f48df281a3071c068853f055d03460e380d10832071411a82c786222a6c08741c7838e39ea0e2c1c51cf50b0e0028e3881a339ec30982c3058e1504741853f1cfe0b2c0688e5e859700140038e38858f0b1c71c8e7b059a3a0c34f842d0856049c16f857308020b2a16fc2cd1d060b1c71c81dd0c910b361638e39000e397c0f590f310c50b2e1968090858f39ec30982c5800a0b0e1748e6a857f044c3fa865c856b07f474142b38eb237ca0acc1cf02b10abe7dc8e7e82b323c40ac81b0812b025413086891a210a4e1988293084637b2151c42114290a5e06d8dec845b0ca4116429582c62f2a149ccc51c71008e71b841900450a461a690da8503150c39282bb08ae09fa13ec2d305220a7c1408a8504f90a46169903f0e9e09f62ed827d0d510a3611e8f5685130e445bf419183223c6209cc13b02723782134c61907ce0b7c7f3407184d213d4038428582722b1a141c14d025109fe33e83510d0d050630c8141091a0f9a074c57f06860e6c074427788c21c6200fc57b003e0bb413b85ae84f316bc2d582778506032a138c0dd069109be13783fb0be909be2bf834706920e6c06e42658a7214ec2f1425d880e0f8a0dbc44d036d094e29c82e8806f04fc01b4247832a3fe2116c3250121009e013870e844b0da413c422386ea0c94181421787d61faa108d0c72245083e1cc830e83fb186417441e78a7206220edc0050e29074609f85a081bb123406e41ad8c82068e120823d1cb90486090807881cf14ac28e80e6833b179c8638a0c81f703ec0d34199826a216a0c8cf2708ea3c6a0c6c41900fd03060c8827f0181062e1da840d048e0642058c1d3016106267e889a31f19061e2108b6882f707345944179836a24740d8416b884601da0a8c49d0149051e170871b025315dc12e411d87122182076cfa5007103ae120867481d30e7404840e7857a16ca072c16302d23c8206ec483012102160e782111fb60a04042810681af0c6c2328320819f244c00a401782fe005a05fc57711b901c62bc80708163105407540ab89220bfa053c24b11ed028624c810a8133183c0c340978c3a12b204ac53f105d021e0e980ce810b085c043407d88aa17ca03dc4c10add) (ReplayFast.packedGroup 6 0xc6d340d38002034c371823504a60dac09c826b02b62c246f482eb022a16348a18e3084d716043ff815a827304e4563425381a608d40008253000a41dc8428da484a700146ed40d38002080c0698dab04a616043ff8ac91b61094e5878dac846b127433785810c3e094411a84f50db508d684882512072029210bc163009d080e1e8802104763f420fbced50006370a0dac42308dd017e21084728043017c010802b0b020b2c76081b50a223af20dac02b1d86062e20f8e0080bf160401085110056017c1658ebc80bf00ac1658ec10056160470080c521be3b2c5d483af1d910086015818b036a36f40108eeb052a3b44774836b025a088c02f41b5831600ac1658db71d7a06d4765802105d63b1a0dbc2951d8906d621082951d8a41e42b140218732058c02680211f91062e0ed818b0056000c6df8a5d1b82118c1758dc2831700ac2c080d30ffe055e76590d51c01017e0ab8306808316041b6898901aa0d2405485fb092208b404883c300bd00ae017818b00560db42c0898906921244020418b8056062c0da800502c63dcc52a8afb07122bbc7b041b5831600145878e2c831700ac0c590d5000a16043ff80c502c6013c57d838915de3d8a0c5c005059638a20bbc4610712189a0b9c497227900ae069802b02c60a1452a8ddf005f08ec017415788260a9c24880e8821f0e64238402b81a6055c01582850b021ffc0b9861d0bf2043c88b41739bce2b246ee402b8b02055c3ff80d3050a17e4195836b0056056e5648b091bd500ae6f184210055055e06980050b020a146ed8ac90ffe3792087c363098a0dac24b85890f1e06dc07bc4f11565034e2c081e71eed019e07b8ac680bf0db41808889007a017c033801a819f034400a802702ae057c71d810f019e056c06982b482b73a8c2a18e47036a3a9a0abce410a863912067c15f002a0344013818b02be00540ab8027019e2c3c71d8e351c82150c722890b1c65033e08780151d2239442a18e95021e055c731815f1d0a38f406882df019e0b92013c0d1004e05cc013815f1c9d009e0ad852702b6034408783910b6a009c0b28005209639bc6d68fbb05cd055e068801502be055c0bb818b8316150c72a418b9cb240bc727417781a2057c0ab8e4f02e71f346f7415f821e00540ad800502be094c5878e4a82bf14e41748e6e82b7043c00a80d11c7a056c0af8e450a8638cc7208391100621620afce35159238ca0adce3302af079c00a410f82b6034400a853f0a82043c72c8e5521b2393a087c0d1002a150429f810f02ae3a841c890f70669055e00a853f02b6043c0ab82111d11055e0ab80d082b70054129810e82af05941c88fb90b82195c7b5410f81a2005408785410a7e055c0028e4b1cee39cc1768e7882af38cc7228e411f7207c46f6410f81a2005429f8541021e055c0028e771ce643647364157821e00542a08e4504d638ea087c0d1002a14fc2a0810f223239547508ac91ccd043e00a810f03ce392a087c00503ce38ca07dc3911ed6106417f4095872610541014047846a2f12019c4751f2500be07d813080470e2418a8094802b034401180331cb60c2c0178023002a07f4727403381a2008c01988711bdd00ce011802f01a243e4727402f804638cc0028e4a8047008c01980d1058a00bc1498b0f1c7a3a4c73181c3034a011c6fb402f80460b1406880150066183c017810f161e0f440688e351c8e23f419b823d1ed239045168b2f1c7d00be357900921da009c163802f0b1a149c6fc402f9936325c0178e64821f0c2c74b4099882a021c0e9874f04fa05cc325408986fa0c1a014c41503a6447c3a740279c7a3a3c1618e90804700cc01180271c763a147308115021e07a46fa4027802a07f401340238066009c00a80d10c36008c05880291d0a3a2c08a80891d1a02640878e8703c21b7c0fb81bb0f56089c2a84089996232b430d86af201200bc7434029802a186c0138089080e3fa41f28419085a00a2044c0150c3600cc06890090112056c0ab80c10c3604ec0af857d0e4a26f20afc6af197e330c017415782ae3a420adce9902af062c084c4611f3d022630d90090586149c74740238c3638ec178840700460f92019c15f00660b140688015004e055c0bb808902b63a7473481091d490226068829d042e08f47d380890f460e247ec82e0842f0a7410b8e670e160d3405f8306853b00040bf8db282ef055c036cba902c21054036829d0fb5057e01982c501a20054013815707a223f471a81571c8e03d40af85331c85057e19b834d02c1055e30b82eb20120b1c0ab833f042e057a0abc2eb178a055c0bb42c79c8238fc0b2839122390b1600a82978c360622044cf691d3d00ce013801501a200cc04482c703fa3a34730829707aa3a2a14bc60f058a28b414b8e88858f005401380890066034430d81fd1d1a0b1404cca2d0131097e30d825f03750b1674390f701f102260fe8e3a8067034430b82eb201200cc0fe808882ef085c6fc40899d120b0c743403385d60cb2013c02700660344044830b1cf1057e733843f1bf102260198027000a0344723870b05f21faa019c015006638dc0af8e6f022a022472e810f03d237c2044c033002a38dc0af8e6f022a39b4068810f03c21b5c044415f9cda057c1908e3682bf18642cf8e73042e0342019c033000a0ccc06840fd844e)) (q (ReplayFast.packedGroup 6 0x436470842c585220bdc7028dff0042384c0b28399041a383c09982dd1f950a4631d8e0283d300a416282fb03d21f34148832302ca32741308e1085f70b1417d863b1c010bee17b8e0506460594010833d1c250b1670182a39d7a13fc755429187221f3467a8e0883e315042bd8fe481fb089c3a74029805203f409cc1390c42062475a402981fa00a476f81f11dd60a4436a8e4085230e4c3d18f03212207847c68eb483e303f409ccec71c1a1a7475a40fd81fa079c09c418b8c320ce456a831281fb04e407e802904623afa09cc139031507a63e68e00831700a40c58ed883cf101c148830682e32bac77240fd827200a407e8eac82730e446be40fd89fe3812031c13f149d00ae36f8590805300a40158eb501fa3b1a015c02b005204e475480631d7616040b987ff05f63aba09cc0d5005200ac0b884ff17a604e46d041719d8a05945e58db714560c54107402b8662043c0158eb501fb0084781823d21323832015c02b01fa035475940fd8c7e3ac2015c0210662043c0158fb903d2384a015c33100c6043a014c1e70c3603f401481a10662043c2a08b8305d21d7c2bd802b1c823bac77f8f031df2055623c85a68057079c19881a1021e186c5c1857b05460cc40d0810f0a822f4c0b4802b179636d207ec23501aa079c30d817b03420cc40878bd300da1c240aa8eff1e063be46e0813f026203f40e2415582e205542a082a303e200ac75d42a38a8200ac75941f182d207c436f802b14d204fc6da41f180563ada0f3c1e717a6035411881f10546084478042a384220a8a09ccdff0272382a151ceb91df604e46e141f19dd63abc777854b1c0d079e0d08331021f043c0f38ebf1db6088c76c81f11d9e107c70241f19db23ab475f81f1052e3b8a0f8cead1db6448c18a8bc51dc238140f882a284470c2475641e78446079c08e8e0083cf079c162822285f7084475c42c5823a37fa0f3c22303ce0a5c16282fb023a382217dc463023a380a162ced51dea107c70841e783ce062430d82111de9079e0c481e71fc23e3430d857f01aa0474708842122463e5c7eb831507121964181871106c617a208ec423216e04741ed422384463aa476082c51d7a3b0c01090bd083233d41c48ab91c6a1e1476642c580423b342bf82c50f0a38d2162c49915ea0e2420382c50625088e1118ee706123ac2111c57f04463abc17d82a91d561884190830e867f0374199c3fd02810bee2bf8173059238cc75d824106e20b2406480d508c20bea190c5ef01ad088e11183091c7600843c28ef085f70bec7d68e0b191e384a17dce431f5a383a111c57f0592088c768831b19ea0e24556834703b6124c1a6825b05f602d40418a0a844715fc16480d51dd20a542888dbc821f088c0878edf03170e6485b8e04821f0c8411183331d863b1c087818b1d79043e06a810f1d890cce1998ef300423bdc1cc816515ca062430d8ef486670ccc19f8ed3083e383219fc0d51c1a3be4211829507ae37041f58f9886670ccc01081890c360e6467a8ed706ba3b52199c0d50732043c85b8e0a84470c841998223065f0c2475f4223865e0c84199833f1d8e3b0c111839919ea3af219fc499179a106419f83430cd23bca1a1c669217a3b4a19fc499080e15aa199c3331db10cbe190832f1dbe03443468e048677101c7cc432f86420cbc199cee71dd60ccc52e8ed086673bac77380d5021e3ba2197c32106120cba111cec3021e3b1404cc57b06d6088c04c8306865f38d40108ecd0a263b1a196c22d06010cae2a2853c864b38dc3468e0286433ab475a83991d620c9406a8320864b0e647588cf51d550c860b4904f1d650a4e1bb82a683bb077414942ff804e3a22105c20b00ce3b9a17cc005000636d2176d0730f150afe18a82be85cb09047ba42e3a1963aca170c13b10b50afe0f882bf22750b7e55b834a85b30dc479842cd9dae000c6e242c989320322163c1891d590b1620c83e2858713fc75642bb9dc62b2475642b59d5600046e4429d8646385a149c06b020a24a4083428583aa041213ec61904fa0f92140c113226109c632a863081330fec13840298052026213ec6170501007e1b5801e84d70d8c18340198032284a045c369011508fe2bc82e280b70f7402d4043842a010a0f6c1ed047d082e033910d04163b42130c54104c1094e1c88f6b15aa0ce210dc421084638ba033c16300cd085e05a849b226a2e1c10d8b388407030c43b400d801a00ea0f5d0f113b6125481c41a98afa150c3928ceb0769064e2be86170e4a1b8408a418f8726180429f81630f7903860c78192810f3e7c23086d707d100a630f80870052084c5e280e120c1019e033810c822b1c9430b857d076a034e36984c10e1d010619282ba80570e640f540218572008401580411f1a07a47034021805601047608021046a38ea015c2b9008200ac08a80051cda03545848e868083034c020849d02c643a4099415b83d243a40d440418082034c101858102b626241c490b71bd9056e10180411c6e0bdc6f6404181a6010410180051be2056c73990d505d639da0adc54b1f7219d473b81e103d2089c30b81bb1cb904e609f8fc881a7034c08ac66f0712127409c40d38406034c06a82c9158d034e06981151b720bdc6d0411581a6045411a80031d7a058c8428e028273058c0998879042d045606982031c6e) (q (ReplayFast.packedGroup 6 0x74071802119be338c17880290afa185c87d8edb026604341148233022e0464167402d803e023c1c980cb00ea0e4c19a802d158d032e1758028811f008401482eb01c501d67cb8dc280473e5c708401f809e007c03a802301963aac0478eb6806f2bac01b82cc8197007c0118aeb1dae0bdc7094023803e013c01180759d5e01365758ef08047007c01181111d760c2c756403795d63b940b18ac707263ff42f8804c8047007c0118075006e36d203acebb047a00a407481788047008c01bc0290afe0db44c481770691008e00f802306d642042118aeb1c25008e5758dc5052a3bf200fc04f0046193c00f803700ea3aa475e8cdb19b23b247668163021a04cc563822f046e06041d78f8d040a07ca03ac61b00ea0624755808f875e37fa03ac1891d6d00de75782971d81007e01480230a8600dc00f80750afe14847f28db7036e3aa203ac0751d9a0c2c75f40758c360b1c1c987a303123aea00fc0290a8628b430d801e806f00a40118543009e3abc760861b145a00dc2908146803f01d4087801f1d7d01d61858ecc8047013c03a8023011e03840ab408f8662043c2a380290afe16d47578ce71dda3bc47778ee90dbe3e3456380cb03ca07bc09b813d07120e347f78347069a163a011c0750662043c014857f019e013c04781f70052008c0ed8ed082af00a42bf81b51c21038617d8028819742ac7034075819e013c0ba80750196066c0ab40cb81c200a47578ed11db20e4c0c78cf50195066e210902f1fe63b3a0abced11db202e477440e18052008c19f40cf8052013c0678ebb1d5e3adc75c902f02ae3ab4290801f1b6a3acc09f82f4819f00a402780cf066215fc0878511003e00dc1088efb052a370a029c2a700a6024201bcee9006e2b1a067c04f01c205d403a8147084240bc6718ee51d7e3b740b186df02663e348918ac7030e089c117823703c2079418a819b027e04dc06781b318e60c0c1828b39016a06fc510897a81c3013c07081759dde3b8c1858f0481c300a42bb804f028e055c87d80e10c02058c0978fd1026a089c34281b30c4501d603a8ee082af40bc0874147a21a3b62065d02f1dcd01d68178eec809f013c06581730052032c03a80f58afe2a5203ac0750196013c050808d1d723aec71981ed1bfd01d601480cb0afe0cc408790fb0a7e18643108ecb1d5201d4700401f8c02007a065c029009e032c0a382eb01e9051e15d90f901eb03d4088d10d02e103d68868eac8197013c065910d065d032e75683251d51023e30083730196190a03ac427057e036a027c029009e0bac02785430c3201d404780f502c6044419e81c11dc904460e08ebe81eb01d402785430c320704756408f809e18640c48075009e1c5c756407580ea0e4c047817502c603d419e8ed721963bf207ac39301e9023e1c981f500eb0b5c027c08f009e01d408880212206038c75f41119d723acc81882e280eb023c03a808d02ad03d675e90cb1d8901d60478ebb1d523ae411e90591bfd013e027861d0b3e01d40109103021e038e5648ee280eb3aac7588cf5217a0e4c20c878f1d59013e047804f00ea180429f857701c6058c0468fd10f7a3b3475f881101e9038e30085771d763aa411e833d0262057409a830d0b5a1c441574075809e043c03a808d82c62b2419e8f0480eb3aac1548ead061e0e2457782f8809f023c027818f1d76051c754404f87260f4466283350672134c255885f05520ec421d8163021a2b1c7e88111009e08140c082630516038c04680750f4e1dfc5758cda811f023c192862103120b8e15c8eac811f188404781891bfd07d6184817585c63aaa047c62103420d0c1a8834b066215fc087853f14ca062475d8eb719aa3aac75c8eb31c66036c12086df02ea42ac0628fad011e216c18c8317072e11ac0fa434b864a0d2a1a8c32506960d3e2bf82c8868718842cf834286973ab486a8ee286870684192810e867f40bc8918ecf06363b6a192c621010d032623080c88643015417742fb8afe017a17ac42105bb433c54942ab89da037a070c0e1055501de0f08076825b33d477a40e9825a03a2055c58101560d241a5839d04b503a61b5830707d603a2134c26713b5008e2108f970046448a0a7c5eb0aa904a619f826880ff1b5c03f40cb825216ac0a780ca858b14dc288411b893202d404f811b019903a61ec841308c203a2161c13521ad080e2bc8202858332e422c887485470dac37142918b021274371887d014503f607e8bbc84c31354815422382761652101c6fd058107a611e87ac80ef109403b820315d1066e6dd813f1db905e67ba8eb282cb1264134415b8a46146c24f413985ea217a014c02902720592014c16500524464014816501f600a40ad8169067a384c27f8eba82b73b340cd8ea8805305940148e050586088c75f402983d2059401482b902b605a40bc82610522325431081891c650a46723868d1d75098670980eb1bd9056e15c815b04c203d433a42619c8e1bcc766415b89320ae40b4826102b619d40018227047a028c05a8db682b70b34766815b1d750986709833d1c0107a60b280291d9e380c1518eab064a05e624c8675044e05e20b2c1651c1a3bac01482f71da505960b28e0703d23abc2a582971ddd07a67038ec109fe3aba0b2c02903d20a4416282dd0f9a37fc0b2839119ea098470442dd8f9a) (ReplayFast.packedGroup 6 0x3ca40028ead0126034402e8f2b063638640518f3101b6035c67a90bd1e660d340ed841904fa3e3c79a814d03ed028e0bc8f29000a3ab402e818d0145024e0bc8f2903c63cac0fa8f1919ea42f420c83e908c208ec04941e382f23ca402e8ead000a06661748f1882f306640f18f1880bb01740fc8dca80bb01740f98f1880bb386402e8f2d02f2067479441f383323ca41f781ff026a056478485a101a2085c0f941f9808e07e20ffcdcb03f208ac0ff81f31e1107fe1188dcb03f3000c78c41f782023cb20f9c1191e6906660cc8e1881ef07cc07b82311e5103de07b861b03eb0ba479481e3833a38620d2c0b5039e041443a81070442078c12582070365066650683f11e62108c0028ead1426049c051410182f23c640cc8101034907ce0028f1883df174c0f5c009007506660bc8f19033216940de8863034906660bc8f190dbe0fac0cc82f3152604d41f782231d5907960018dca833305e478c8199034b0014756419991063c24188841907c61184104410182f23c6436f8f2b0636000c6e581a507d604048968f330c3210ca080c3eb037a18ac65c855701a2044c0cc8100834b05e478c8f2b0dbe1894317868b217a33d479984190c320f941f481db07fa11842a183bb04fd05e6118817903fa3cca0bccf0902f20694756417984563cd478481791315069616c822b1e6a101c36f8305060e0c541a68a93026a041c0de831104e20692051cf2b217a006478c409d81460aac04e406583aa01920edc39907263cba0ecc1f904ad071e05a8cb910ea116420b8519091203320e2cfbd10b507060ac801e837f044408b41b787de04d4527414b80da1d8205bc6fd0296076405b8286833718842cf401582be01b400a41939bb206260018f2680db023403640f784223cca036c06d0a8603dc10880f1833a3892036c08d01ee01b475780011b9a0b140c4406d811a03dc29c806d1e16064c078818883273c2c0c7d00d1c9d06268868f2881e3023407b85390a6e148406a80f11b9a3ce41a6813f1eea1654113823d0dba1a647a040f7811a03da0bbc005003d03de0bb854303123c94210853f1e3a340468280f70c4a063c18f831d0f120f6c1308312831f05dc2a1818922463c920c4c1770fe2150c29f8f49083e389207bc08d01ee05de78d853f1e6e0c6c2a18f3f01b6386a07bc08d01ee150c792902f1e3214dc0da8e1681ef14fc07b8f470636150c8918f5881ef150c29f83f101ee1e247a440f78a860c6c2f384631c49025e24b861d07d2025c22684350a3203da0bac39902d216fc0ba85ed02ed050686b8f3a81bb0504199840301ba02420c1c34913c20d1a06ec0dd0ab906061448dc682f3070c16c41779c3a42dc79b41759c3e42dc79c41719b9e33d46e440bd9eb62ea47a5406b853e32e405e806a807b002c01e40bd817a09620b1c167016a058c7c7406f8e9e074c037840917a207fc035416782ce0724040887482df0db4137416782f602d4053807904ae0c820b1c03b032e054c2e58275037104862bf812082af15ec1644147849e03a2069c57d01a504f6899824705a20b6c09cd03d036504de829849e825b160c195412980f2078c4954125881201a2090c4a90251047e297850a823308f47df4117816a226459c411183b2052408340d38e5a034a087c16f023d04361c981390669038e18d80e3217903a60a2892b00f1038e2c583d31f09034e06986da819f1c9430b857d18b2064c083405d819e0172070cf75044e2f2c0ae857d027e0d5c19b83351f16164c23083890dba17ac13286d8819f0df414140cb828a048204ac0950832071a04ac40704d6440412e832901b9023e27485fb054e059c595830080eb15cc2ed801a80a701d4029408da006019c00f407586ea0de2036c1cf030606e2027c04f06060c1c209822c809f0da41b1822d090d01360828103037a04d40e240478bf20fbc01a829a80830bc4176403785f20ad2016c1250509008e1208fac801b0b9c1be80b50019008612881eb2121007e0278029003e008c757802d0c22008476c90fd041500b6757804d041a3b02011c023003e00dc01680290afa1a4403a4037804600b41858eba805b008c00f802d1d72011c75582f71bfd00b601487e31d59008e00f8023005a0e4c04a808f062610841c980291daa33d40c78ef4805b007c0118037005a00a201bc0370616083476640378662025401b4023803e008c01080cb0046008407180290046007c016c57d0d21008e00f8023011a043c0168ebf0c2a0b1a016c0290a7e0102011c023003e00a401687e3019500b601b87e30051008e00f8023005a043c03680cb841a3afa036c0290a7e007c020c57f159e017c765402d803e0234011c0290fc605c4036810e803f00a4027801f004600b47578ed100423b641c9820b2196063c774402d808200b203ad02f1d710106011801f0082032c04780750051023e1c9808f205e432c76a4075831e01d2047d02f1df501d61c9902f025a3b52020c01f004201041658ebe8083007c01080231dc23b3c1f880410f123b8a020c0211dc20fc401483d7047210640204023803e013c0118eaf0042051a011c023005b007c03a8eb9005a40bc756402d805215f402f4023803e0084011910d005901d6065801e805b00a4087879b1d7d008e0168393003e032c85b8022805b00b400f802102c6)))) (q (q (ReplayFast.packedGroup 6 0x13e177800b8016040a00bc0170222048c094824f1672122c24a822d060a0a4c18140178222003c08b80170926013a00bc00f0222045c00b803f016a03040ad813704aa147427384e909d60b4c16a82070542011c3c6860d0d5a179434086230259012e28c84bd0199006e01a801a807f046c02583fd0806003c05a8217010200fc01d800900ae21d4048827b091e045a01fc04b01020ff401f821700c2085c007809b04ea22b204dc0b51672027424782d105aa0af40a9406187fa003c05a89db013e123c15e80608103085c02583fd0806003c02f805110ea02442478075967209cc08b403fa006028c10b804b07fa100c00780b5037e123c048805700762fac1e3807513b60ab401f4075844e03b2030c2750dd60952028c2ef07923e3a025c5d300be45240078cb904f6045c24784610ba602d4004808300760d3415e801105aa054c8018337014500fe01d834d04ce179407690db051a3c42008c2550139003e00780590236003c02c803f0392004405a8aef06e60e2401d8f8f00a2095c12589db0186012a01fc011016a21d4030837303d5004601f801105a20b6c0e68245027100fe0078059011a02d401f89db06b6027c113824b092601d40e381c900f204c409a832080eb02d40e98cb900ea103c12d803a80fb32e42088874807f01f40e380b50e9e01d404d803f007101f611a81a5037a074c01980810ba60fac00f800511ea18d200dc07d003502060d281cd016a017c0a9803f05aa171c04e4075801221d2030c00f00b3023402e403f87422ce2008c00f034a02d4046805d06da00fa007c33100223db443a800f00b20304122824b010201e202cc00f002221d405a862111e205ec053821900f1003e0088875016a003c07b81b0801f0cc40088f6d00b232e406b80bb06ee0a9c1be82fd011a185443a861b0a7614e41a680b500c2118404f829909ee003c00480750bd203e2030cf9d01ad016600881b9044e21d405a80f48043179407c4011866202d40e481cd00b2008405380790022035a010c61f035e0302008c02100c20cc40718011016a027c59c80cd0f8e059c1bf401180220c1207cc1db0669038e1988059004202d407184ed13b603de11380f5801203b2071c4bf093e038c84840598042018405a86210ad6029c24780df00be01561d089da804307340e480b50ba6008431083fd014e01e406b8055057a0f84247809e80ab07340e480b500421884053807901ae174c201840706620e0402c83c501f100862e981cd03920cc40d280b501ee008406081af0496058c0b3807901ea015417e80f98072065400d40f7839a07240d280b50826131405d8f8f01ae029c12b815281eb074c0e681c9016a02ec20b80a70a5601e41c080d6807f00fc06b815281c706ac59c89db09da40e206bc0b50076065c7c740bb8c3e185406081af049632e443a8459082e146429284bd01be02ea060c0b51672276c276849f015b12f425f81ee80bf0024177403d816a081c0fd8219042a21d2019c03d1e7a030479180ad00663d3c0608f2300be3adc00187d71ba900ce01e8f3d01ae0304791805f1d6e00cc7a9858506a61c2c7ad80e3024e451411380cf01e9038e06b803d1e7a030479180e31e8d035e06b8f5b00663d4c01e8f3d01823c8c17580f481af00cc7a9876701823c8c01e8f3d00da035c7898fe501eb1fc47ac40d7847a00f479e80c11e46017c75b9145024e02b67a3841f1c4500f602f8eb700663d4c01e8e5702b23c4c056805d01ea0ae47ac8e2303da3d6a056c0c11e4600cc7a98393015a3d6c87f80f6815b0304791839300be3adc0ac8f13036e03da01ec03d1c4600cc7a9805d0ece2bd407a838921563d6201ec0c11e4602e402f8eb701823c8c7a78ffd069a0d546ea80ad029a00f2060c10101ae0226886805c80bf017c00280011e46375404484070201017e0198f5300be15fc00280011e463754254898906da023c1a4405f80be3d6402e8f4f027603cc0198f53177a089c097815d03523d6c120823d023e03e472b8f131baa0d3430d816280bf030479e805f205e017202fc0331ea615fc060805f1e7903067a7813b01823c4c2d08e570226017415c8f5b03d2046c6ea41139e9e03cc8188bbd047a3d6a060c0331ea618840608e57069e036e043805c818318847a7813b01e600cc7a9885b177a3d6c113857d2062030436c849700b900ce01981131e7900ce0198eb701b6001479140f799ea3d1a019c03301ee017408982b91e79044e31d8e2281ef03dc791803302e637547fe834d06a63d3c3eb80ad029a3d1c089814f203505ce07b82891e4503de07b81019e7a067471140f7845600ca06dc0d703ce0172019c1691eb600cc79e8133044e08f415b8f1280673d6c06d803300b9036e1e880db21ae04d41f7817481b716d4161857b07de24ac3c3862915860d1a06bc17301320cec0508f5b1e9e37541728e5681a3035479c4093827611a202ec1791e52024c30e86211e6a3c2402e8dcb014607a475640a3814601760bc8f290126186479986131e62187479a81011e5a0344756805d056602b47958f190226119a068c1791e52024c30c8f330c263cc430e8f3502023cb43108f09000a070c78c817f011218cc79540a382f207fc7944093814605e479480931e12056475640a3812603dc784409382f23ca40cc81e502f2) (ReplayFast.packedGroup 6 0xf540198bd1093216846d440b38122046404f4045808a3c7a053c0b301220ae40368073014e007c11e86750012403472a40b381220ae40368073014e007c00481210dce40343a340a7800a029a056c40904ee2f42053c00906760ae403681a1035a19d4790812109923c92048c0730d3a029c1e880890022024402a40a780ba0464881806c814b400c71040a380ba027e15c806c80e7027c8018323013e400c70b8119045601ca04fc177011a37fc70b8371045600cc1ea8e26813b0234783409ba01a3c1a048c02f003d022e062839302f901fe0048dd2804f00246d14015804e005472a40418726021c865807f0726187419a8f9f198a33d4036834d06aa118420c847b07c6020c05f8e5300120102041cdcf0012394201cc0391b9102061b2860504f22b4203ec1b51bdd01e6727807580123732036c07100da017471383932156062c7ae407380da0222038c0751e4e01c47a0406d80da3d0402f8dd90312022c0858407014212340598503044a3e8a036c07300da3c9a039c07300bf017c71340759e8201b60ce8e2680bf01b402f8f27033a05bc7a0405f80da15fc02f81211e82107c2118ff30179017e7ae90ab0712262402f8f2680db3d5c1cc8e27216e3d04036805f800a3aec038805e80e70bc40c9407185ee389a02fcf4105e2064c02f81591e2d01b619d8f2680bf403402f4065a0060d6202ac15f00a9018680180a280bf002472d405b801e392a02bc08d1c29015600a82fe80a701b42a2404b825606d42c08f26807f3aac02580371c2e108c01f85351e3d014601f8f1e809701744388e168087010c003804a8087010c025c04b006d010e2c280431c96073c082800b820e002c09e404380863c6c019826d02aa3c9a025ceab007e00e2022cf751b91010e0ac8eab006e0024725804305c23c9a021c6210572036a01fc03f006603f43268f06807f19347838bbd04823c9c30f8bbd04823c9c113864d1e0e189409d8585037206ec0e68215025e039408a80d3040100e60048e4a8043000c18d830f071200846eb8aef10be0172010c31b06220bc4213829c80370bc40078037000636a4136900d1b8d003e046803f0066006c01c866f071215e402187ff0dde003c01080451f2e3c92022c3f1141a000c6d1403f8af2010c046801b00721ffc337849d0095006e0468044801f00fc0468021001e006c005804f807a3c1a025c53100e1006e04680390af2010c3ff82b91e7e00fc016801b02a2030c3588e1a807f0234010803f00721bbc01b403f801e010c04680211e163c1c15c90ff00ba3c4401f818080870084007804b0572023401c8042809700840468045007219bc1c4804b1e3642dc70b404b811a011401c86ef004219bc1c4800302e10116007802100873c1c004803d8006371a01dc0091b8d00e6004803b007201741c9804318d6030c0108003024600f405b80e90562385c57986b11e49010e01c8043024600f405240438212017201ec249028d00ee02e803b1b9a1b5c89a403b807200846e4805d0fe2048c6eb803b1ba61f346d1403b8c2e00846e485790e4a080c074824f0da60ed437b84611f9600ca01cc021006d00d60ce8e148043023415180888037092412780ca801f003c046825122a200460048036801f08c430f90091eda424412885790296003c37d80110a8a014c24a86db00e60292008c08d04a2424430f90090cee2bcc230814b046a01740088f931e75004630f900904a2424433b8af308c2052c11a805d033a3e4c710400f808619dc369400d884e1662004c01b0072006c0048f8f0022014425f8091092611841a6833700b10026006801b1f1e00fc291851b058200440ad836d0012276c00785d3081e00ec06f400f8036017a004c00d00360b04177800b001e090c13981df081e00242e94011801a003c03a400d80363e3c1a6800d093a0234030400d816a027c01e8b39049e092400d808d006a0044005801b1f1e0db4006803d069a0144177800f054e105417e84f909ee031c0ef816d043a087c010912b051e15ca010c02100b900f600d803980be21d201ac01b00222ce41278249016a027c00d80511f1e0bbc005800f098a00d403c81df033e103c11f8091070213dc337403580363e3c262803f03ae105c28d80de8037003c01a82d100362ce412781168037006c2768054803702d40568039001600d416882d502a6006c127857913b60ac4006803b0c22287a01dc2d305a2002c01f800f03be01f201cc00b006a0b4416a815305a6003c05a864306e62bbc244849300760f0c00480910ba621d4207900a806b02d409a88e10139006e01f800f093e045a00bc06d0bc5002e01f800f016a005c022800b007200ec0a68149022e12fc01a838109261e3412d807d010603fc00d85d2806b12fc28e8367093d004602f85d28017004401a800a8023003c0228f8f0292045c09a8017200600fc05a878d00ae0024008803d0ba60fac025841708ae016c28d815b009e1a041528268809f1184311804f068e15fc86b83d91e75013e1a083a500da14f2022c0b5009e011401d404f816a013c28c84bf0199013e1a6804f028602d43c69003002e00fc03e81d501de2ce4439806188c20cdc02e4045809e050c007803d016a1e348018017007e00d400486e30ba6019402e804b082e115c077804513b6099c34080251989)) (q (ReplayFast.packedGroup 6 0x46113823d0476003c7934009804200748018f1b1c2e012c01c40058006007c8018f1f000a010c04e400580420cc4001801f20063c7c0028dc920e60cdc0c890db01c23c82002c02120063c6c0048fdf1c95000e00f8011021a008400d900300e2018400b8003002a160480183eb07e200cc806800503b9000e00b802100c2400c03885812006000c013826d1b8d009e0da806480370084801807100c20c9c00d40178042400c03880212006000c6e680171e16072c8a881cf044e09340878130802f0084801800300ea063a008c01f0022005a011c1c51c9d005e0109003002e000c03a40178042400c727885b026a40347bf8f0a8023004400f8015941a400c1914011803e400c1f583f100d200ca005c1cf0015000607980230002017400b8011007a0052008c0f30022005e0008088800b00740da802700f9000601180f30002001401b801701aa00ae0ce8e1e8047008402680210046017400b80d080470084002910d1e35005e07980170b0a00d4008803a802f0084017813b0046017457d8131044e01040198031002e06ec00081e11b9a368c0b58049216d005e0108afb02ba04ec29d861b0c3e00940368f6b0626047c0158dd3071217ac00b4031804204ec0208033004600bc018861b0c3e009416e806c806304ec02e8131044e3fac07981bb00120054010801d00620e4c04590e71c35008e09d8023033a00046d1802706da02bc6f7846110b60f6403683eb015212441964023804200fc010813b0b0a03cc1b680091c9e008c097806d0bf602ac4424041816200ba01dc0511c95003e0078e4a806b03cc0bb402f805e00ec01a8040805f00ec020805d009e00bc0008da91b46108c334811d00fd013e1b6816100660f54057806d08c216041ec898907d609ac0474041804201747858041003a013c06a8f390c9a01e2027c021009b03cc0bb8f1a807700ec0108f0b066203cc020804d005e0152026c021003a01d2020c021007f00046e6403b807600041c9833101e600bc00a90b7004d00ee01d86d51c9100ee000803a807b1f1401f400f801e0a4201bc0211e3600fc01c402985d601c2011c85b00421a3c7574021811a00f40148001006e008c0108f1f1ba205bc044403d80520004011809100da2ef4120803d221a0174050816f1b5100f601b802901e6004402181a2806f0014014c01f200600a401b809500b900de00f910d0053400c014803700ba00f400490731ff900f601e9003006e02ca01ed003006e017401e8041201a392a020d003004600dc020805c807b008c0208f06806f00dc8018125004205640398057012e013c7838f15084e01b400490bd007a04c41a28f0c807b08f41208e48805300dc801802300423c7c7a8804100ba01cc78781cf069e23c4729802903c219e40324037a006008401e8159006d00f60ac80732006008c0278f07024202e402e4029804237440018f1e804701cc046803d00423c3c7888023223600a201ec08d0462008c01e804d1e4100f6051802382b2008c093807300b20b0c0814023811a008c01e839902d200842df830f21ae0c5402f91011e3d017e8a5813f0bda017478e8a2b1b9d013601481690042435c57d80931e3e0cec044403d807a0dc404f8021007a017c033802920063d148018407045607f4182806d1eaa0c54140804c80cf008401e805f011a019c02c86210002374c19d80da80cf1934000807f1ca9017e0468f4c807b008c0468f208047019c011803d000602347a2805f10ae017202fc2b900be03ac04140678006008c0468dce8047008c01e80030c7e374c80180a280b3023478840238146000c01e9003063602e403082b900be083c67a90bd0712106403f82df014a39542308022807b00840519003007a29747a6403d8146400c0108f42806f01cc7874021804200f4035806e804300f4010808d014e017401b8643090601ec033862101360164577837303e20374090852b07821ab40c280e703b2097a01bc02105ae00dc0408001005100de010808d006e017416b80b51ba500de04c808d006e020601e80850041016616982db04b22ad2010c0590042023404c8081010e2bbc1c48f9b1e49021e04c808d1b9102060008086804302040468020810302b40408058816b03ec01e40b38c42036a040c03d0336020400180b28103019c01e857b03360dcc04081828167019c01e808d00da026c2bd8dd31bae36a4389824101921afa056c00300b202347a48dcf15de0e248558e1c80b30164053c3250079028e002802880d700f4033874f03a6084c204806a80f700f403380d900f606c204dc1570079021e0e0803d80e6028c04d808d1d523c1c043803d00b9021e043861300ce023403680a71e2a026c783835d07263e7c6628ffd1e2233d42308419069a3c3405f83e2810f028c0468ea9015a021c03040ad81460234754809b1e0e00f6193803c814f0234033806d05ae3c44056805d0af6059405340ad8c32094a051c08d0136028c0028f06814f03ac72440a380ce01b411e8fa70066184c056409f811a00ca04dc08d01320222033c22b00ce09b4033861d2006026c19380da8137019c801809b00e600f204dc0672006003c72581590135019e00f806701230ae4881805c80e701cc34e8091014e02cc04f8099006d027e198809f1b6a3acc03180a2813f027c049823d0f5a) (q (ReplayFast.packedGroup 4 0x35400240078042007c801800300ca28ac29083150026040c2f381350281001600380090042007c801800500163c2c79c813f1eea435c11e80291e75002e00f9003000600ac001813f033a015c0108003003e400c002819d0262089c11e90d700e2388400c80ce8013008400f8003200637340ce8da2800f007c04280058006007c0028211200603c4002c02120063cfc0028f0b000e011c029910d00c2219408c806c800f00848018033008e3cdc0068e1a800b0084801804700a6001488680610ebe01b40e7800700450016010900304da01b41858061000e00945b48004800f073c08280d50015001680182111cb1000e00f8003000a001c5358009039e0272004d003000e29ac0de800f034d001e0049003001e02741368f270042400c007809d000e017478d80851e4a204c70b400f847a08ec02d8f268013400c0048fbf1e0d00260109003000e01741368f270322008478d813102661c2c19c86bf0d7a04d41a685bd0dba1f4c7904007a006001c78380111f7d001e0109003000e07c47928f1b04da073c0168f27020e061c0a28e4b0496385c03b81b2800f00848018f1b000e00cc78e826d039e021479381071e4a086c70b813521262d1435b8130800b000c00f800500c2400c78f80431e0e00246e48063008a07447938227001d) (ReplayFast.packedGroup 0 0x8d0002000c00f8005221a0182002c003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35416 : (runProg 6 (evenMask 217) (s35416,get4 s35416 0) p35416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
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
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  intro h3 h4 h7 h9 h21 h35 h50 h51 h53 h57 h67 h68 h74 h85 h99 h114
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u5 := (R u21 (R u7 (R u1 Z206 1) 7) 21)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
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
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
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
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s35416 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3880,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R Z1411 u75 75) u83 83),Z5309,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2168,Z5842,Z2168,Z2168⟩,⟨Z2867,(R Z7309 u75 75),Z2867,Z2867⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z4892,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u96 Z1559 96),Z5441,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2319,(R Z6276 u75 75),Z2319,Z2319⟩,⟨Z3048,Z7465,Z3048,Z3048⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5065,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5566,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2459 48),(R Z6409 u83 83),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3202,Z7562,Z3202,Z3202⟩⟩,⟨⟨(R u32 Z1212 32),Z5184,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1971,Z5723,Z1971,Z1971⟩,⟨(R u113 Z2724 113),Z6670,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4750,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u96 Z1456 96),Z5359,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u35 Z2203 35),Z5867,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R u113 Z2939 113),(R (R Z7328 u75 75) u83 83),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z668 u69 69),Z4924,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1600 96),Z5486,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2343,Z6310,Z2343,Z2343⟩,⟨Z3081,Z7484,Z3081,Z3081⟩⟩,⟨⟨Z1028,Z5087,Z1028,Z1028⟩,⟨(R Z1844 u4 4),Z5586,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2476 112),Z6493,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3235,(R Z7593 u83 83),Z3235,Z3235⟩⟩,⟨⟨Z1254,Z5224,Z1254,Z1254⟩,⟨(R (R Z2025 u71 71) u99 99),Z5748,(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z2770,(R Z6918 u75 75),Z2770,Z2770⟩,Z3616⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4775,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u21 Z1486 21),Z5394,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2253 48),Z5951,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z2988,Z7407,Z2988,Z2988⟩⟩,⟨⟨Z721,Z4968,Z721,Z721⟩,⟨(R u32 Z1634 32),Z5513,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2377 112),Z6334,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3132,Z7515,Z3132,Z3132⟩⟩,⟨⟨Z1121,Z5128,Z1121,Z1121⟩,⟨Z1911,Z5662,Z1911,Z1911⟩,⟨(R u113 Z2603 113),Z6548,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7617 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1314,Z5259,Z1314,Z1314⟩,⟨(R u112 Z2064 112),Z5782,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z6955,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z3733⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4825,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1520 32),Z5418,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,Z6090,Z2295,Z2295⟩,⟨Z3028,Z7437,Z3028,Z3028⟩⟩,⟨⟨Z777,Z5028,Z777,Z777⟩,⟨(R u96 Z1651 96),Z5540,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),Z6370,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3165,Z7543,Z3165,Z3165⟩⟩,⟨⟨Z1155,Z5151,Z1155,Z1155⟩,⟨Z1950,Z5695,Z1950,Z1950⟩,⟨Z2663,Z6616,Z2663,Z2663⟩,⟨Z3433,Z7754,Z3433,Z3433⟩⟩,⟨⟨Z1360,Z5288,Z1360,Z1360⟩,⟨Z2121,Z5814,Z2121,Z2121⟩,⟨Z2835,Z6987,Z2835,Z2835⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z172 67) 68),Z3884,(R u68 (R u67 Z172 67) 68),(R u68 (R u67 Z172 67) 68)⟩,⟨(R u32 Z1420 32),Z5328,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2172 74),Z5853,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2890,(R Z7314 u75 75),Z2890,Z2890⟩⟩,⟨⟨Z622,Z4902,Z622,Z622⟩,⟨Z1572,Z5455,Z1572,Z1572⟩,⟨Z2330,(R Z6284 u75 75),Z2330,Z2330⟩,⟨Z3052,Z7470,Z3052,Z3052⟩⟩,⟨⟨Z941,Z5069,Z941,Z941⟩,⟨(R u35 Z1770 35),Z5573,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u48 Z2463 48),(R Z6418 u83 83),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3206,(R Z7580 u83 83),Z3206,Z3206⟩⟩,⟨⟨(R u32 Z1219 32),Z5191,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨Z2749,Z6682,Z2749,Z2749⟩,Z3531⟩⟩,⟨⟨⟨Z263,Z4758,Z263,Z263⟩,⟨(R u21 Z1471 21),Z5368,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2212,Z5871,Z2212,Z2212⟩,⟨Z2959,(R Z7343 u75 75),Z2959,Z2959⟩⟩,⟨⟨Z679,Z4930,Z679,Z679⟩,⟨(R u96 Z1604 96),Z5497,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),Z6319,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3101,(R Z7490 u83 83),Z3101,Z3101⟩⟩,⟨⟨(R Z1037 u83 83),Z5097,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u68 Z1859 68),Z5607,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2480 112),Z6506,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3250,(R Z7605 u83 83),Z3250,Z3250⟩⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5233,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2032 48),Z5760,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2780,(R Z6933 u83 83),Z2780,Z2780⟩,Z3620⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4780,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨Z1502,Z5401,Z1502,Z1502⟩,⟨(R u48 Z2260 48),Z6045,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z2996 u114 114),(R Z7412 u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z737,Z4978,Z737,Z737⟩,⟨(R u32 Z1638 32),Z5524,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2387 112),Z6340,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3140,Z7519,Z3140,Z3140⟩⟩,⟨⟨Z1138,Z5134,Z1138,Z1138⟩,⟨(R (R Z1922 u69 69) u97 97),Z5670,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2645,Z6558,Z2645,Z2645⟩,⟨Z3331,(R Z7621 u83 83),Z3331,Z3331⟩⟩,⟨⟨(R u74 Z1336 74),Z5263,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2071 112),Z5788,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2818,(R Z6961 u83 83),Z2818,Z2818⟩,Z3758⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4847,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1531 32),Z5429,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2304,(R Z6234 u75 75),Z2304,Z2304⟩,⟨Z3032,Z7443,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5047,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z5547,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z6374,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3175,Z7547,Z3175,Z3175⟩⟩,⟨⟨(R u21 (R u7 Z1164 7) 21),Z5164,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨Z1955,Z5702,Z1955,Z1955⟩,⟨Z2673,Z6629,Z2673,Z2673⟩,Z3439⟩,⟨⟨Z1374,Z5293,Z1374,Z1374⟩,⟨(R (R Z2135 u73 73) u97 97),Z5825,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2839,Z7022,Z2839,Z2839⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z176 67) 68),Z4734,(R u68 (R u67 Z176 67) 68),(R u68 (R u67 Z176 67) 68)⟩,⟨(R u32 Z1431 32),Z5334,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,Z5859,Z2179,Z2179⟩,⟨(R u113 Z2924 113),(R Z7318 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4910,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1576 32),Z5463,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2335,Z6294,Z2335,Z2335⟩,⟨Z3060,Z7475,Z3060,Z3060⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5076,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),Z5578,(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u48 Z2467 48),(R Z6428 u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3211,(R Z7584 u83 83),Z3211,Z3211⟩⟩,⟨⟨(R u96 Z1235 96),Z5201,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u35 Z1989 35),Z5737,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6692,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z3575⟩⟩,⟨⟨⟨Z287,Z4764,Z287,Z287⟩,⟨Z1476,Z5376,Z1476,Z1476⟩,⟨(R (R Z2237 u75 75) u99 99),Z5914,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7388 u75 75),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z695,Z4935,Z695,Z695⟩,⟨(R u96 Z1608 96),Z5501,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),Z6323,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3108,(R Z7495 u83 83),Z3108,Z3108⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5107,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1871,Z5648,Z1871,Z1871⟩,⟨(R u112 Z2484 112),Z6516,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3260,(R Z7609 u83 83),Z3260,Z3260⟩⟩,⟨⟨Z1293,Z5248,Z1293,Z1293⟩,⟨(R u48 Z2041 48),Z5767,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2785 u114 114),Z6944,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3672⟩⟩,⟨⟨⟨Z353,Z4793,Z353,Z353⟩,⟨Z1511,Z5406,Z1511,Z1511⟩,⟨(R u112 Z2274 112),Z6062,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3005,(R Z7417 u83 83),Z3005,Z3005⟩⟩,⟨⟨(R u7 Z741 7),Z5001,(R u7 Z741 7),(R u7 Z741 7)⟩,⟨(R u96 Z1643 96),Z5529,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,Z6348,Z2401,Z2401⟩,⟨Z3152,Z7524,Z3152,Z3152⟩⟩,⟨⟨(R Z1142 u85 85),Z5140,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1927,Z5681,Z1927,Z1927⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6566,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3336,(R Z7625 u83 83),Z3336,Z3336⟩⟩,⟨⟨Z1342,Z5267,Z1342,Z1342⟩,⟨Z2083,Z5801,Z2083,Z2083⟩,⟨Z2822,(R Z6966 u83 83),Z2822,Z2822⟩,Z3762⟩⟩,⟨⟨⟨Z519,Z4853,Z519,Z519⟩,⟨(R u32 Z1535 32),Z5433,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2310,(R Z6250 u75 75),Z2310,Z2310⟩,⟨Z3037,Z7448,Z3037,Z3037⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5057,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1712,Z5557,Z1712,Z1712⟩,⟨(R u112 Z2433 112),Z6384,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3181,Z7551,Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z5172,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨Z1959,Z5706,Z1959,Z1959⟩,⟨(R Z2677 u114 114),Z6644,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3455⟩,⟨⟨Z1380,Z5299,Z1380,Z1380⟩,⟨Z2144,Z5833,Z2144,Z2144⟩,⟨Z2844,(R Z7297 u75 75),Z2844,Z2844⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4740,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1445 96),Z5339,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,Z5863,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R (R Z7324 u75 75) u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z654,Z4916,Z654,Z654⟩,⟨(R u32 Z1580 32),Z5478,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2339,Z6306,Z2339,Z2339⟩,⟨Z3075,Z7479,Z3075,Z3075⟩⟩,⟨⟨Z998,Z5081,Z998,Z998⟩,⟨(R u35 Z1820 35),Z5582,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u112 Z2472 112),(R Z6440 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3228,(R Z7589 u83 83),Z3228,Z3228⟩⟩,⟨⟨(R u96 Z1242 96),Z5209,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u35 (R u7 Z1996 7) 35),Z5744,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨Z2763,Z6704,Z2763,Z2763⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4770,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1482,Z5389,Z1482,Z1482⟩,⟨(R u48 Z2243 48),Z5938,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2978,Z7403,Z2978,Z2978⟩⟩,⟨⟨(R u74 Z704 74),Z4959,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1630 32),Z5505,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2363 48),Z6328,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7499 u83 83),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u21 Z1101 21),Z5113,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5657,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2512 113),Z6532,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7613 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5253,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2048 48),Z5776,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2796,Z6949,Z2796,Z2796⟩,Z3710⟩⟩,⟨⟨⟨Z395,Z4808,Z395,Z395⟩,⟨(R Z1516 u85 85),Z5413,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2281 112),Z6076,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7421 u83 83),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5007,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u96 Z1647 96),Z5534,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z6357,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3156,Z7539,Z3156,Z3156⟩⟩,⟨⟨(R Z1146 u85 85),Z5144,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1943,Z5687,Z1943,Z1943⟩,⟨Z2659,Z6606,Z2659,Z2659⟩,⟨Z3394,(R Z7630 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u74 Z1350 74),Z5280,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5809,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2830,(R Z6970 u83 83),Z2830,Z2830⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z586 u4 4) u10 10),Z4858,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R u96 Z1549 96),Z5437,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,(R Z6268 u75 75),Z2314,Z2314⟩,⟨Z3044,Z7452,Z3044,Z3044⟩⟩,⟨⟨(R u2 Z897 2),Z5061,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u2 Z1730 2),Z5562,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2437 112),Z6396,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3191,Z7557,Z3191,Z3191⟩⟩,⟨⟨Z1201,Z5179,Z1201,Z1201⟩,⟨Z1966,Z5715,Z1966,Z1966⟩,⟨(R u113 Z2712 113),Z6656,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3462⟩,⟨⟨Z1399,Z5304,Z1399,Z1399⟩,⟨(R Z2162 u10 10),Z5838,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2862,(R Z7303 u75 75),Z2862,Z2862⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3881,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1414 32),Z5311,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2169 74),Z5848,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2870,(R Z7310 u75 75),Z2870,Z2870⟩⟩,⟨⟨(R u74 (R u68 Z606 68) 74),Z4896,(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,⟨(R u96 Z1560 96),Z5442,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2326,(R Z6278 u75 75),Z2326,Z2326⟩,⟨Z3049,Z7466,Z3049,Z3049⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5066,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5569,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2460 48),(R Z6410 u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3203,Z7563,Z3203,Z3203⟩⟩,⟨⟨(R u32 Z1215 32),Z5185,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1972,Z5724,Z1972,Z1972⟩,⟨(R Z2731 u85 85),Z6672,(R Z2731 u85 85),(R Z2731 u85 85)⟩,Z3512⟩⟩,⟨⟨⟨(R u2 Z260 2),Z4751,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R u96 Z1457 96),Z5360,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u35 Z2204 35),Z5868,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z2942,(R (R Z7329 u75 75) u83 83),Z2942,Z2942⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4926,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),Z5487,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2344,Z6311,Z2344,Z2344⟩,⟨Z3086,Z7485,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z1029 68),Z5089,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1856,Z5597,Z1856,Z1856⟩,⟨(R u112 Z2477 112),Z6494,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3236,(R Z7594 u83 83),Z3236,Z3236⟩⟩,⟨⟨Z1255,Z5227,Z1255,Z1255⟩,⟨(R Z2027 u71 71),Z5749,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2774,(R (R Z6919 u75 75) u83 83),Z2774,Z2774⟩,Z3617⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4777,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1489,Z5395,Z1489,Z1489⟩,⟨(R u48 Z2254 48),(R Z6038 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z2991,Z7408,Z2991,Z2991⟩⟩,⟨⟨Z724,Z4969,Z724,Z724⟩,⟨(R u32 Z1635 32),Z5514,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2378 112),Z6335,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3133,Z7516,Z3133,Z3133⟩⟩,⟨⟨Z1133,Z5131,Z1133,Z1133⟩,⟨(R Z1918 u97 97),Z5666,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2612 113),Z6550,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7618 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1316,Z5260,Z1316,Z1316⟩,⟨(R u112 Z2065 112),Z5784,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2815,Z6957,Z2815,Z2815⟩,Z3735⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4827,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1521 32),Z5420,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2300,Z6092,Z2300,Z2300⟩,⟨Z3029,Z7438,Z3029,Z3029⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5030,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z5541,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z6371,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3166,Z7544,Z3166,Z3166⟩⟩,⟨⟨(R u21 (R u7 Z1160 7) 21),Z5152,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨Z1951,Z5696,Z1951,Z1951⟩,⟨Z2664,Z6620,Z2664,Z2664⟩,⟨Z3434,Z7761,Z3434,Z3434⟩⟩,⟨⟨Z1362,Z5290,Z1362,Z1362⟩,⟨(R (R Z2131 u73 73) u97 97),Z5815,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2836,Z6990,Z2836,Z2836⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),Z3885,(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,⟨(R u32 Z1425 32),Z5330,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2176,Z5856,Z2176,Z2176⟩,⟨Z2891,(R Z7315 u75 75),Z2891,Z2891⟩⟩,⟨⟨Z628,Z4903,Z628,Z628⟩,⟨(R u32 Z1573 32),Z5459,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2331,(R Z6288 u75 75),Z2331,Z2331⟩,⟨Z3054,Z7471,Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5070,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),Z5574,(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u48 Z2464 48),(R Z6420 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3207,(R Z7581 u83 83),Z3207,Z3207⟩⟩,⟨⟨(R u32 Z1221 32),Z5192,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u35 Z1978 35),Z5732,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2750,Z6684,Z2750,Z2750⟩,Z3564⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4760,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨Z1472,Z5371,Z1472,Z1472⟩,⟨Z2218,Z5872,Z2218,Z2218⟩,⟨Z2962,(R Z7355 u75 75),Z2962,Z2962⟩⟩,⟨⟨(R Z692 u10 10),Z4931,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1605 96),Z5498,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),Z6320,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3103,(R Z7491 u83 83),Z3103,Z3103⟩⟩,⟨⟨(R u21 Z1044 21),Z5100,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u68 Z1860 68),Z5624,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2481 112),Z6508,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3251,(R Z7606 u83 83),Z3251,Z3251⟩⟩,⟨⟨Z1281,Z5236,Z1281,Z1281⟩,⟨(R u48 Z2035 48),Z5764,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2781 u114 114),Z6935,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3656⟩⟩,⟨⟨⟨(R (R u7 (R (R Z322 u3 3) u5 5) 7) u135 135),Z4782,(R (R u7 (R (R Z322 u3 3) u5 5) 7) u135 135),(R (R u7 (R (R Z322 u3 3) u5 5) 7) u135 135)⟩,⟨Z1504,Z5402,Z1504,Z1504⟩,⟨(R u48 Z2261 48),Z6046,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z2997 u114 114),(R Z7413 u83 83),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u7 Z738 7),Z4992,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u32 Z1639 32),Z5525,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2388 112),Z6342,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3141,Z7520,Z3141,Z3141⟩⟩,⟨⟨Z1139,Z5137,Z1139,Z1139⟩,⟨(R (R Z1923 u69 69) u97 97),Z5671,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2646,Z6560,Z2646,Z2646⟩,⟨Z3332,(R Z7622 u83 83),Z3332,Z3332⟩⟩,⟨⟨Z1338,Z5264,Z1338,Z1338⟩,⟨(R u112 Z2073 112),Z5792,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2819,(R Z6963 u83 83),Z2819,Z2819⟩,Z3759⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4848,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1532 32),Z5430,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2305,(R Z6236 u75 75),Z2305,Z2305⟩,⟨Z3033,Z7445,Z3033,Z3033⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5053,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z5548,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),Z6380,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3176,Z7548,Z3176,Z3176⟩⟩,⟨⟨(R u7 Z1167 7),Z5166,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨Z1956,Z5703,Z1956,Z1956⟩,⟨Z2674,Z6632,Z2674,Z2674⟩,Z3451⟩,⟨⟨Z1375,Z5294,Z1375,Z1375⟩,⟨Z2136,Z5827,Z2136,Z2136⟩,⟨Z2840,Z7029,Z2840,Z2840⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),Z4736,(R u68 (R u67 Z177 67) 68),(R u68 (R u67 Z177 67) 68)⟩,⟨(R u32 Z1432 32),Z5336,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2180 74),Z5860,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u113 Z2927 113),(R Z7319 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4911,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1577 32),Z5473,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2336,(R Z6298 u83 83),Z2336,Z2336⟩,⟨Z3061,Z7476,Z3061,Z3061⟩⟩,⟨⟨Z989,Z5077,Z989,Z989⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),Z5579,(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u48 Z2468 48),(R Z6429 u83 83),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3222,(R Z7585 u83 83),Z3222,Z3222⟩⟩,⟨⟨(R u96 Z1236 96),Z5202,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z5738,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z6696,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z3579⟩⟩,⟨⟨⟨Z288,Z4767,Z288,Z288⟩,⟨(R u21 Z1477 21),Z5378,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R Z2238 u75 75),Z5922,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7398 u83 83),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z697 u10 10),Z4936,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1627 32),Z5502,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2360 48),Z6324,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3109,(R Z7496 u83 83),Z3109,Z3109⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5108,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1873,Z5649,Z1873,Z1873⟩,⟨(R u112 Z2485 112),Z6520,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3261,(R Z7610 u83 83),Z3261,Z3261⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5250,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2044 48),Z5770,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2786 u114 114),Z6945,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3675⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4797,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R Z1513 u85 85),Z5407,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2275 112),Z6063,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3006,(R Z7418 u83 83),Z3006,Z3006⟩⟩,⟨⟨(R u7 Z742 7),Z5002,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u96 Z1644 96),Z5530,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),(R Z6349 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3153,Z7527,Z3153,Z3153⟩⟩,⟨⟨(R Z1143 u85 85),Z5141,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1930,Z5684,Z1930,Z1930⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6568,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3337,(R Z7627 u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u74 Z1343 74),Z5271,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2084,Z5803,Z2084,Z2084⟩,⟨Z2823,(R Z6967 u83 83),Z2823,Z2823⟩,Z3763⟩⟩,⟨⟨⟨Z522,Z4854,Z522,Z522⟩,⟨(R u96 Z1546 96),Z5434,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2311,(R Z6252 u75 75),Z2311,Z2311⟩,⟨Z3038,Z7449,Z3038,Z3038⟩⟩,⟨⟨Z883,Z5058,Z883,Z883⟩,⟨Z1723,Z5558,Z1723,Z1723⟩,⟨(R u112 Z2434 112),Z6385,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3182,Z7553,Z3182,Z3182⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5173,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z1960,Z5707,Z1960,Z1960⟩,⟨(R Z2678 u114 114),Z6648,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3456⟩,⟨⟨Z1383,Z5301,Z1383,Z1383⟩,⟨(R Z2158 u10 10),Z5834,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2852,(R Z7299 u75 75),Z2852,Z2852⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4743,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1446 96),Z5353,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u35 Z2191 35),Z5864,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R u113 Z2934 113),(R (R Z7325 u75 75) u83 83),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z660,Z4921,Z660,Z660⟩,⟨(R u32 Z1581 32),Z5479,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2340,Z6307,Z2340,Z2340⟩,⟨Z3077,Z7480,Z3077,Z3077⟩⟩,⟨⟨(R Z1014 u4 4),Z5082,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u35 Z1821 35),Z5583,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u112 Z2473 112),(R Z6444 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3229,(R Z7590 u83 83),Z3229,Z3229⟩⟩,⟨⟨(R u96 Z1244 96),Z5211,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2006,Z5745,Z2006,Z2006⟩,⟨Z2764,Z6708,Z2764,Z2764⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4771,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u21 Z1483 21),Z5390,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2247 48),Z5942,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z2979,Z7404,Z2979,Z2979⟩⟩,⟨⟨Z706,Z4960,Z706,Z706⟩,⟨(R u32 Z1631 32),Z5506,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2364 48),Z6330,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7500 u83 83),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u21 Z1102 21),Z5116,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1899,Z5658,Z1899,Z1899⟩,⟨(R u113 Z2515 113),Z6538,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7614 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5256,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),Z5777,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2797,Z6951,Z2797,Z2797⟩,Z3713⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4812,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R Z1517 u85 85),Z5414,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2285 112),Z6081,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7422 u83 83),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z773 u75 75),Z5008,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1648 96),Z5537,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z6359,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3157,Z7540,Z3157,Z3157⟩⟩,⟨⟨Z1147,Z5145,Z1147,Z1147⟩,⟨Z1945,Z5691,Z1945,Z1945⟩,⟨Z2660,Z6608,Z2660,Z2660⟩,⟨Z3395,(R Z7631 u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u74 Z1352 74),Z5284,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5810,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2831,Z6982,Z2831,Z2831⟩,Z3828⟩⟩,⟨⟨⟨(R Z588 u10 10),Z4866,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1556 96),Z5438,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,(R Z6270 u75 75),Z2315,Z2315⟩,⟨Z3045,Z7461,Z3045,Z3045⟩⟩,⟨⟨(R u2 Z900 2),Z5062,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5563,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2456 48),Z6398,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3192,Z7559,Z3192,Z3192⟩⟩,⟨⟨(R u32 Z1206 32),Z5181,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1967,Z5720,Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z6660,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3463⟩,⟨⟨(R (R Z1407 u75 75) u83 83),Z5305,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2164,Z5839,Z2164,Z2164⟩,⟨Z2864,(R Z7305 u75 75),Z2864,Z2864⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3882,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u32 Z1418 32),Z5312,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2170,Z5849,Z2170,Z2170⟩,⟨Z2878,(R Z7312 u75 75),Z2878,Z2878⟩⟩,⟨⟨Z618,Z4897,Z618,Z618⟩,⟨(R u96 Z1561 96),Z5452,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2327,(R Z6280 u75 75),Z2327,Z2327⟩,⟨Z3050,Z7468,Z3050,Z3050⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5067,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5570,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2461 48),(R Z6411 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3204,Z7566,Z3204,Z3204⟩⟩,⟨⟨(R u32 Z1216 32),Z5186,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1974,Z5727,Z1974,Z1974⟩,⟨Z2734,Z6676,Z2734,Z2734⟩,Z3514⟩⟩,⟨⟨⟨Z261,Z4752,Z261,Z261⟩,⟨(R u96 Z1458 96),Z5361,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,Z5869,Z2205,Z2205⟩,⟨Z2946,(R (R Z7330 u75 75) u83 83),Z2946,Z2946⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4927,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),Z5488,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2345,Z6312,Z2345,Z2345⟩,⟨Z3092,Z7487,Z3092,Z3092⟩⟩,⟨⟨Z1030,Z5091,Z1030,Z1030⟩,⟨(R u68 Z1857 68),Z5603,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2478 112),Z6496,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3248,(R Z7595 u83 83),Z3248,Z3248⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5229,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2028 u71 71) u99 99),Z5750,(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,⟨Z2775,(R Z6922 u75 75),Z2775,Z2775⟩,Z3618⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4778,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1498,Z5396,Z1498,Z1498⟩,⟨(R u48 Z2255 48),Z6041,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z2993 u114 114),Z7409,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u7 Z735 7),Z4971,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u32 Z1636 32),Z5519,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2385 112),Z6336,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3134,Z7517,Z3134,Z3134⟩⟩,⟨⟨Z1134,Z5132,Z1134,Z1134⟩,⟨(R (R Z1919 u69 69) u97 97),Z5668,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2626 u83 83) u99 99),Z6552,(R (R Z2626 u83 83) u99 99),(R (R Z2626 u83 83) u99 99)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7619 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1330 u10 10),Z5261,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2067 112),Z5785,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2816,Z6958,Z2816,Z2816⟩,Z3739⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4838,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5423,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2301,Z6096,Z2301,Z2301⟩,⟨Z3030,Z7439,Z3030,Z3030⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5036,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z5543,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z6372,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3167,Z7545,Z3167,Z3167⟩⟩,⟨⟨(R u21 Z1161 21),Z5156,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1953,Z5697,Z1953,Z1953⟩,⟨Z2671,Z6624,Z2671,Z2671⟩,⟨Z3436,Z7813,Z3436,Z3436⟩⟩,⟨⟨Z1369,Z5291,Z1369,Z1369⟩,⟨(R (R Z2133 u73 73) u97 97),Z5816,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2837,Z6999,Z2837,Z2837⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),Z3886,(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,⟨(R u32 Z1426 32),Z5332,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2177 74),Z5857,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2892,(R Z7316 u75 75),Z2892,Z2892⟩⟩,⟨⟨Z634,Z4904,Z634,Z634⟩,⟨(R u32 Z1574 32),Z5460,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2332,(R Z6290 u75 75),Z2332,Z2332⟩,⟨Z3055,Z7473,Z3055,Z3055⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5071,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),Z5575,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u48 Z2465 48),(R Z6422 u83 83),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3208,(R Z7582 u83 83),Z3208,Z3208⟩⟩,⟨⟨(R u96 Z1229 96),Z5197,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u35 (R u7 Z1984 7) 35),Z5733,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨Z2754,Z6686,Z2754,Z2754⟩,Z3566⟩⟩,⟨⟨⟨(R u2 Z266 2),Z4762,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨(R u21 Z1474 21),Z5372,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2227,Z5879,Z2227,Z2227⟩,⟨Z2965,(R Z7356 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R Z693 u10 10),Z4932,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1606 96),Z5499,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z6321,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3104,(R Z7493 u83 83),Z3104,Z3104⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5101,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u68 Z1863 68),Z5628,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2482 112),Z6510,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3252,(R Z7607 u83 83),Z3252,Z3252⟩⟩,⟨⟨Z1284,Z5242,Z1284,Z1284⟩,⟨(R u48 Z2038 48),Z5765,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2782 u114 114),Z6940,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3658⟩⟩,⟨⟨⟨(R (R u7 (R (R Z323 u3 3) u5 5) 7) u135 135),Z4789,(R (R u7 (R (R Z323 u3 3) u5 5) 7) u135 135),(R (R u7 (R (R Z323 u3 3) u5 5) 7) u135 135)⟩,⟨Z1505,Z5404,Z1505,Z1505⟩,⟨(R u112 Z2269 112),(R Z6050 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z2998 u114 114),(R Z7415 u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u7 Z739 7),Z4994,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u32 Z1640 32),Z5526,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2389 112),Z6344,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3147,Z7521,Z3147,Z3147⟩⟩,⟨⟨Z1140,Z5138,Z1140,Z1140⟩,⟨Z1924,Z5679,Z1924,Z1924⟩,⟨Z2647,Z6564,Z2647,Z2647⟩,⟨Z3333,(R Z7623 u83 83),Z3333,Z3333⟩⟩,⟨⟨(R u74 Z1339 74),Z5265,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2074 112),Z5795,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2820,(R Z6964 u83 83),Z2820,Z2820⟩,Z3760⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),Z4850,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1533 32),Z5431,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2306,(R Z6238 u75 75),Z2306,Z2306⟩,⟨Z3034,Z7446,Z3034,Z3034⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5055,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z5549,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),Z6381,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3179,Z7549,Z3179,Z3179⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z5167,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨Z1957,Z5704,Z1957,Z1957⟩,⟨(R Z2675 u114 114),Z6636,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3452⟩,⟨⟨Z1376,Z5296,Z1376,Z1376⟩,⟨Z2139,Z5831,Z2139,Z2139⟩,⟨Z2841,(R Z7293 u75 75),Z2841,Z2841⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4737,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1440 96),Z5337,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2182 74),Z5861,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u113 Z2928 113),(R (R Z7321 u75 75) u83 83),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z647,Z4913,Z647,Z647⟩,⟨(R u32 Z1578 32),Z5476,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2337,(R Z6300 u83 83),Z2337,Z2337⟩,⟨Z3066,Z7477,Z3066,Z3066⟩⟩,⟨⟨Z993,Z5078,Z993,Z993⟩,⟨Z1818,Z5580,Z1818,Z1818⟩,⟨(R u48 Z2469 48),(R Z6432 u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3225,(R Z7586 u83 83),Z3225,Z3225⟩⟩,⟨⟨(R u96 Z1238 96),Z5203,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u7 Z1993 7),Z5739,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z6698,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z3589⟩⟩,⟨⟨⟨Z289,Z4768,Z289,Z289⟩,⟨(R u21 Z1480 21),Z5380,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R (R Z2240 u75 75) u99 99),Z5930,(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7400,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u74 Z702 74),Z4953,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1628 32),Z5503,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),Z6325,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3115,(R Z7497 u83 83),Z3115,Z3115⟩⟩,⟨⟨Z1095,Z5109,Z1095,Z1095⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5651,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2487 112),Z6524,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3262,(R Z7611 u83 83),Z3262,Z3262⟩⟩,⟨⟨(R Z1302 u81 81),Z5251,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2045 48),Z5772,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2787,(R Z6946 u83 83),Z2787,Z2787⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z391 68),Z4800,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R Z1514 u85 85),Z5410,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2279 112),Z6072,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3009,(R Z7419 u83 83),Z3009,Z3009⟩⟩,⟨⟨Z743,Z5004,Z743,Z743⟩,⟨(R u96 Z1645 96),Z5531,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),(R Z6351 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3154,Z7529,Z3154,Z3154⟩⟩,⟨⟨(R Z1144 u85 85),Z5142,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1931,Z5685,Z1931,Z1931⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6604,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3339,(R Z7628 u83 83),Z3339,Z3339⟩⟩,⟨⟨(R u74 Z1347 74),Z5272,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z5806,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2827,(R Z6968 u83 83),Z2827,Z2827⟩,Z3764⟩⟩,⟨⟨⟨Z531,Z4855,Z531,Z531⟩,⟨(R u96 Z1547 96),Z5435,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2312,(R Z6254 u75 75),Z2312,Z2312⟩,⟨Z3042,Z7450,Z3042,Z3042⟩⟩,⟨⟨Z894,Z5059,Z894,Z894⟩,⟨(R u2 Z1725 2),Z5560,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2435 112),Z6388,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3184,Z7555,Z3184,Z3184⟩⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z5177,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨Z1962,Z5712,Z1962,Z1962⟩,⟨(R Z2680 u114 114),Z6650,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3458⟩,⟨⟨Z1385,Z5302,Z1385,Z1385⟩,⟨(R Z2159 u10 10),Z5836,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2853,(R Z7300 u75 75),Z2853,Z2853⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨Z247,Z4745,Z247,Z247⟩,⟨(R u96 Z1450 96),Z5356,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u35 Z2198 35),Z5865,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u113 Z2936 113),(R (R Z7326 u75 75) u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4922,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),Z5480,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2341,Z6308,Z2341,Z2341⟩,⟨Z3078,Z7482,Z3078,Z3078⟩⟩,⟨⟨(R Z1015 u4 4),Z5083,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u35 Z1824 35),Z5584,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u112 Z2474 112),(R Z6446 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3233,(R Z7591 u83 83),Z3233,Z3233⟩⟩,⟨⟨(R u96 Z1245 96),Z5213,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2017,Z5746,Z2017,Z2017⟩,⟨Z2768,Z6710,Z2768,Z2768⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4773,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u21 Z1484 21),Z5391,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2248 48),Z5943,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z2984,Z7405,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z714 74),Z4961,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1632 32),Z5507,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),Z6332,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7512,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u21 Z1104 21),Z5122,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1900,Z5660,Z1900,Z1900⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6540,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7615 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1307,Z5257,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z5778,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2807,Z6952,Z2807,Z2807⟩,Z3719⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4818,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1518 u85 85),Z5416,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2286 112),Z6084,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7434,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z774 u71 71),Z5009,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u96 Z1649 96),Z5538,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z6362,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3158,Z7541,Z3158,Z3158⟩⟩,⟨⟨Z1148,Z5146,Z1148,Z1148⟩,⟨Z1946,Z5692,Z1946,Z1946⟩,⟨Z2661,Z6610,Z2661,Z2661⟩,⟨Z3397,(R Z7632 u83 83),Z3397,Z3397⟩⟩,⟨⟨(R u74 Z1353 74),Z5286,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2110,Z5811,Z2110,Z2110⟩,⟨Z2833,Z6985,Z2833,Z2833⟩,Z3829⟩⟩,⟨⟨⟨(R Z590 u4 4),Z4875,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1557 96),Z5439,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2317,(R Z6272 u75 75),Z2317,Z2317⟩,⟨Z3046,Z7462,Z3046,Z3046⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5063,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1749,Z5564,Z1749,Z1749⟩,⟨(R u48 Z2457 48),Z6400,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3193,Z7560,Z3193,Z3193⟩⟩,⟨⟨(R u32 Z1209 32),Z5182,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1969,Z5721,Z1969,Z1969⟩,⟨(R u113 Z2718 113),Z6664,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3465⟩,⟨⟨(R Z1408 u83 83),Z5306,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u74 Z2166 74),Z5840,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2865,(R Z7306 u75 75),Z2865,Z2865⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u2 Z61 2) u4 4) u10 10),Z3883,(R (R (R u2 Z61 2) u4 4) u10 10),(R (R (R u2 Z61 2) u4 4) u10 10)⟩,⟨(R u32 Z1419 32),Z5314,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2171 74),Z5852,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2879,(R Z7313 u75 75),Z2879,Z2879⟩⟩,⟨⟨Z621,Z4900,Z621,Z621⟩,⟨Z1570,Z5453,Z1570,Z1570⟩,⟨Z2329,(R Z6282 u75 75),Z2329,Z2329⟩,⟨Z3051,Z7469,Z3051,Z3051⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5068,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5571,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2462 48),(R Z6412 u83 83),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3205,(R Z7578 u83 83),Z3205,Z3205⟩⟩,⟨⟨(R u32 Z1218 32),Z5189,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1976,Z5728,Z1976,Z1976⟩,⟨Z2748,Z6680,Z2748,Z2748⟩,Z3515⟩⟩,⟨⟨⟨Z262,Z4757,Z262,Z262⟩,⟨Z1466,Z5362,Z1466,Z1466⟩,⟨(R u35 Z2209 35),Z5870,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z2958,(R (R Z7331 u75 75) u83 83),Z2958,Z2958⟩⟩,⟨⟨Z671,Z4929,Z671,Z671⟩,⟨(R u96 Z1603 96),Z5496,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,Z6318,Z2348,Z2348⟩,⟨Z3100,Z7488,Z3100,Z3100⟩⟩,⟨⟨(R u68 Z1031 68),Z5093,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1858,Z5606,Z1858,Z1858⟩,⟨(R u112 Z2479 112),Z6504,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3249,(R Z7596 u83 83),Z3249,Z3249⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5230,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2030,Z5751,Z2030,Z2030⟩,⟨Z2776,Z6932,Z2776,Z2776⟩,Z3619⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4779,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1499,Z5397,Z1499,Z1499⟩,⟨(R u48 Z2259 48),Z6042,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z2994 u114 114),Z7410,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z736,Z4973,Z736,Z736⟩,⟨(R u32 Z1637 32),Z5521,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2386 112),Z6338,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3139,Z7518,Z3139,Z3139⟩⟩,⟨⟨Z1137,Z5133,Z1137,Z1137⟩,⟨(R (R Z1920 u69 69) u97 97),Z5669,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2628,Z6556,Z2628,Z2628⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7620 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1333 u10 10),Z5262,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2070 112),Z5787,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2817,(R Z6960 u83 83),Z2817,Z2817⟩,Z3741⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4843,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5427,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2302,Z6100,Z2302,Z2302⟩,⟨Z3031,Z7440,Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5045,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z5545,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z6373,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3168,Z7546,Z3168,Z3168⟩⟩,⟨⟨(R u21 Z1163 21),Z5160,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1954,Z5701,Z1954,Z1954⟩,⟨Z2672,Z6628,Z2672,Z2672⟩,Z3437⟩,⟨⟨Z1371,Z5292,Z1371,Z1371⟩,⟨(R (R Z2134 u73 73) u97 97),Z5824,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2838,Z7020,Z2838,Z2838⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),Z4733,(R u68 (R u67 Z175 67) 68),(R u68 (R u67 Z175 67) 68)⟩,⟨(R u32 Z1430 32),Z5333,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2178 74),Z5858,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u113 Z2921 113),(R Z7317 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4909,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1575 32),Z5462,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2334,(R Z6292 u75 75),Z2334,Z2334⟩,⟨Z3056,Z7474,Z3056,Z3056⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5072,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),Z5576,(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u48 Z2466 48),(R Z6424 u83 83),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3210,(R Z7583 u83 83),Z3210,Z3210⟩⟩,⟨⟨(R u96 Z1232 96),Z5200,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u35 Z1988 35),Z5734,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6688,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z3572⟩⟩,⟨⟨⟨Z267,Z4763,Z267,Z267⟩,⟨(R u21 Z1475 21),Z5374,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R Z2236 u99 99),Z5895,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7360 u75 75),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z694 u10 10),Z4933,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1607 96),Z5500,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),Z6322,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3105,(R Z7494 u83 83),Z3105,Z3105⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5104,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1865 u99 99),Z5643,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2483 112),Z6512,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3253,(R Z7608 u83 83),Z3253,Z3253⟩⟩,⟨⟨Z1287,Z5247,Z1287,Z1287⟩,⟨(R u48 Z2039 48),Z5766,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2783 u114 114),Z6941,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3660⟩⟩,⟨⟨⟨(R (R u7 (R (R Z326 u3 3) u5 5) 7) u135 135),Z4791,(R (R u7 (R (R Z326 u3 3) u5 5) 7) u135 135),(R (R u7 (R (R Z326 u3 3) u5 5) 7) u135 135)⟩,⟨Z1508,Z5405,Z1508,Z1508⟩,⟨(R u112 Z2273 112),Z6058,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z2999,(R Z7416 u83 83),Z2999,Z2999⟩⟩,⟨⟨Z740,Z5000,Z740,Z740⟩,⟨(R u32 Z1642 32),Z5528,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z6346,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3151,Z7523,Z3151,Z3151⟩⟩,⟨⟨Z1141,Z5139,Z1141,Z1141⟩,⟨Z1925,Z5680,Z1925,Z1925⟩,⟨Z2648,Z6565,Z2648,Z2648⟩,⟨Z3335,(R Z7624 u83 83),Z3335,Z3335⟩⟩,⟨⟨(R u74 Z1341 74),Z5266,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2076 112),Z5796,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2821,(R Z6965 u83 83),Z2821,Z2821⟩,Z3761⟩⟩,⟨⟨⟨Z518,Z4852,Z518,Z518⟩,⟨(R u32 Z1534 32),Z5432,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2307,(R (R Z6244 u75 75) u83 83),Z2307,Z2307⟩,⟨Z3035,Z7447,Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5056,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),Z5550,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),Z6382,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3180,Z7550,Z3180,Z3180⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5170,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1958,Z5705,Z1958,Z1958⟩,⟨(R Z2676 u114 114),Z6640,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3454⟩,⟨⟨Z1378,Z5298,Z1378,Z1378⟩,⟨Z2142,Z5832,Z2142,Z2142⟩,⟨Z2843,(R (R Z7294 u75 75) u83 83),Z2843,Z2843⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4739,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1444 96),Z5338,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2183,Z5862,Z2183,Z2183⟩,⟨(R u113 Z2930 113),(R (R Z7322 u75 75) u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z648,Z4915,Z648,Z648⟩,⟨(R u32 Z1579 32),Z5477,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,Z6305,Z2338,Z2338⟩,⟨Z3073,Z7478,Z3073,Z3073⟩⟩,⟨⟨Z996,Z5080,Z996,Z996⟩,⟨(R u35 Z1819 35),Z5581,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u48 Z2471 48),(R Z6436 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3226,(R Z7587 u83 83),Z3226,Z3226⟩⟩,⟨⟨(R u96 Z1241 96),Z5206,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u35 (R u7 Z1995 7) 35),Z5743,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨Z2762,Z6700,Z2762,Z2762⟩,Z3591⟩⟩,⟨⟨⟨Z293,Z4769,Z293,Z293⟩,⟨(R u21 Z1481 21),Z5381,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2242,Z5934,Z2242,Z2242⟩,⟨Z2973,Z7401,Z2973,Z2973⟩⟩,⟨⟨(R u74 Z703 74),Z4955,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1629 32),Z5504,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),Z6326,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3121,(R Z7498 u83 83),Z3121,Z3121⟩⟩,⟨⟨(R u21 Z1099 21),Z5110,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5654,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2511 113),Z6528,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3264,(R Z7612 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5252,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2047 48),Z5775,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2795,Z6948,Z2795,Z2795⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z392 68),Z4802,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1515,Z5411,Z1515,Z1515⟩,⟨(R u112 Z2280 112),Z6074,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3018,(R Z7420 u83 83),Z3018,Z3018⟩⟩,⟨⟨Z747,Z5006,Z747,Z747⟩,⟨(R u96 Z1646 96),Z5533,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),(R Z6352 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3155,Z7530,Z3155,Z3155⟩⟩,⟨⟨(R Z1145 u85 85),Z5143,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1934,Z5686,Z1934,Z1934⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6605,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3393,(R Z7629 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u74 Z1349 74),Z5275,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5807,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2828,(R Z6969 u83 83),Z2828,Z2828⟩,Z3826⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4857,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1548 96),Z5436,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2313,(R Z6264 u75 75),Z2313,Z2313⟩,⟨Z3043,Z7451,Z3043,Z3043⟩⟩,⟨⟨(R u2 Z895 2),Z5060,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u2 Z1727 2),Z5561,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2436 112),Z6392,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3189,Z7556,Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z5178,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨Z1963,Z5714,Z1963,Z1963⟩,⟨(R u113 Z2708 113),Z6652,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3460⟩,⟨⟨Z1390,Z5303,Z1390,Z1390⟩,⟨(R Z2161 u10 10),Z5837,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2861,(R Z7301 u75 75),Z2861,Z2861⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u2 Z258 2),Z4746,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u96 Z1452 96),Z5357,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u35 Z2200 35),Z5866,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R u113 Z2937 113),(R (R Z7327 u75 75) u83 83),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4923,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),Z5484,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,Z6309,Z2342,Z2342⟩,⟨Z3080,Z7483,Z3080,Z3080⟩⟩,⟨⟨(R u68 Z1027 68),Z5086,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u35 Z1826 35),Z5585,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u112 Z2475 112),(R Z6448 u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3234,(R Z7592 u83 83),Z3234,Z3234⟩⟩,⟨⟨(R u96 Z1247 96),Z5217,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2024 u99 99),Z5747,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2769,Z6712,Z2769,Z2769⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4774,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1485,Z5393,Z1485,Z1485⟩,⟨(R u48 Z2249 48),Z5946,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z2985,Z7406,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z715 74),Z4965,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1633 32),Z5508,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),Z6333,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7514,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u21 Z1105 21),Z5127,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1905,Z5661,Z1905,Z1905⟩,⟨(R u113 Z2602 113),Z6542,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7616 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1311,Z5258,Z1311,Z1311⟩,⟨(R u112 Z2061 112),Z5781,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z6953,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z3724⟩⟩,⟨⟨⟨(R u74 Z498 74),Z4820,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1519,Z5417,Z1519,Z1519⟩,⟨(R u112 Z2287 112),Z6088,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3026,Z7436,Z3026,Z3026⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5011,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u96 Z1650 96),Z5539,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),Z6369,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3163,Z7542,Z3163,Z3163⟩⟩,⟨⟨(R u21 Z1149 21),Z5147,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1948,Z5694,Z1948,Z1948⟩,⟨Z2662,Z6612,Z2662,Z2662⟩,⟨Z3399,Z7696,Z3399,Z3399⟩⟩,⟨⟨Z1355,Z5287,Z1355,Z1355⟩,⟨Z2115,Z5813,Z2115,Z2115⟩,⟨Z2834,Z6986,Z2834,Z2834⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z591 u4 4) u10 10),Z4881,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1558 96),Z5440,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2318,(R Z6274 u75 75),Z2318,Z2318⟩,⟨Z3047,Z7464,Z3047,Z3047⟩⟩,⟨⟨Z920,Z5064,Z920,Z920⟩,⟨(R (R Z1759 u97 97) u114 114),Z5565,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2458 48),(R Z6408 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3194,Z7561,Z3194,Z3194⟩⟩,⟨⟨(R u32 Z1210 32),Z5183,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1970,Z5722,Z1970,Z1970⟩,⟨(R u113 Z2719 113),Z6668,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3467⟩,⟨⟨(R Z1409 u75 75),Z5308,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2167,Z5841,Z2167,Z2167⟩,⟨Z2866,(R (R Z7307 u75 75) u83 83),Z2866,Z2866⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35416 ok35416)
