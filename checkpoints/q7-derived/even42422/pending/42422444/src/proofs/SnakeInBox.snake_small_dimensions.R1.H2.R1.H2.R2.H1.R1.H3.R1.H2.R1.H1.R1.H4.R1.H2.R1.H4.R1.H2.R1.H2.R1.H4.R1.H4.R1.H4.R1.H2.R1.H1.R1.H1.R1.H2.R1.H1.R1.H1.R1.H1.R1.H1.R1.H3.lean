import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s18101 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 135251071254566) (lf 90117) (lf 90117)) (lf 16443187381) (lf 16711885015) (lf 3490073)) (node (node (lf 113811198713999) (lf 137455463252086) (lf 113811198713999) (lf 113811198713999)) (lf 16980091037) (lf 194620672196642) (lf 3309941)) (node (lf 120409073885339) (lf 119310502125705) (lf 132507192074449) (lf 1117002666804314179)) (node (lf 101716168335497) (lf 1522266157712302146) (lf 69827377979483) (lf 1146892))) (node (node (node (lf 40134926082057) (lf 130855172161606) (lf 40134926082057) (lf 40134926082057)) (lf 12416639127) (lf 138003542139035) (lf 3359031)) (node (lf 114910844559503) (lf 1564861) (lf 136355549880520) (lf 711647910458277904)) (node (lf 14832345229) (lf 59929625468941) (lf 2056435) (lf 1117010363385823267)) (node (lf 59926403915789) (lf 12544308438262711230532) (lf 9372076526007534436538) (lf 107761669537806))) (node (node (node (lf 10403029131) (lf 108864805060676) (lf 10403029131) (lf 10403029131)) (lf 12416639157) (lf 14832853149) (lf 3277139)) (node (lf 14228553880) (lf 11953868501719538221060) (lf 59930564993069) (lf 819741998096760862)) (node (lf 24741763391493) (lf 61028197523471) (lf 1135043461982863540) (lf 7895981169550786134046)) (node (lf 131403519221927) (lf 1761367) (lf 140204310388959) (lf 107762206408726))) (node (node (node (lf 918820095555379338) (lf 130855977467986) (lf 918820095555379338) (lf 918820095555379338)) (lf 16845889723) (lf 14967038159) (lf 3260771)) (node (lf 1261038683667218440) (lf 1646665) (lf 61030076637231) (lf 1135002771931029550)) (node (lf 100067236446375) (lf 5436465225) (lf 1144050661371822294) (lf 127552476479496)) (node (lf 11879686289) (lf 135804653068487) (lf 3326211) (lf 1343524)))) (node (node (node (node (lf 1597579) (lf 127554489745446) (lf 1597579) (lf 1597579)) (lf 1482917) (lf 14564368537) (lf 3178789)) (node (lf 113811198828687) (lf 8523341879) (lf 16242262210) (lf 3277175)) (node (lf 981871590655615114) (lf 128107668906181) (lf 1085498367919587536) (lf 1117004865827602499)) (node (lf 128104984289445) (lf 981902380739748034) (lf 13946297033705294348346) (lf 107761535320076))) (node (node (node (lf 110512261177481) (lf 1900648) (lf 110512261177481) (lf 110512261177481)) (lf 12819292311) (lf 138003407855771) (lf 3195205)) (node (lf 792713258540826760) (lf 1548465) (lf 1117024664621220008) (lf 927820693310562320)) (node (lf 105014032031895) (lf 130306960629957) (lf 68727597867061) (lf 1117012562409111619)) (node (lf 103915460010125) (lf 121510330785989) (lf 139105067180221) (lf 135249460641806))) (node (node (node (lf 24740957921293) (lf 130855037943876) (lf 24740957921293) (lf 24740957921293)) (lf 12416622761) (lf 16980353229) (lf 3391835)) (node (lf 1252047977422454807) (lf 112163609419970) (lf 13429788191944845393964) (lf 1144001175226703902)) (node (lf 10773132748219717271556) (lf 114912858267791) (lf 2023543) (lf 7600842279266732589100)) (node (lf 131403384938639) (lf 65426780905495) (lf 1148555360443547838) (lf 127553416003606))) (node (node (node (lf 1171471) (lf 129757942218856) (lf 1171471) (lf 1171471)) (lf 8389107771) (lf 14966972575) (lf 3211625)) (node (lf 12416393367) (lf 40136939708425) (lf 140203773485263) (lf 1116991671687872547)) (node (lf 1384489) (lf 14027448525) (lf 2039929) (lf 107761266884616)) (node (lf 16174686353) (lf 9076798002144061571270) (lf 3178761) (lf 134151425392676)))) (node (node (node (node (lf 4630585349) (lf 108864805060676) (lf 4630585349) (lf 4630585349)) (lf 134702591025317) (lf 1794139) (lf 3326245)) (node (lf 927837191354318991) (lf 12819325087) (lf 62129453998121) (lf 3219847)) (node (lf 1286173) (lf 8560262142083443769540) (lf 16577896691) (lf 1135020364117164099)) (node (lf 128104984289417) (lf 1744981) (lf 140204578791643) (lf 137448349712396))) (node (node (node (lf 109962438246537) (lf 2015350) (lf 109962438246537) (lf 109962438246537)) (lf 16577388695) (lf 1126020867820241050) (lf 3162439)) (node (lf 936845489248239752) (lf 565315) (lf 8255299691) (lf 1116971880478695440)) (node (lf 855771350710796430) (lf 1062970472298815684) (lf 1675407239156768820) (lf 1135039055815114819)) (node (lf 846773498580074636) (lf 14295916741) (lf 1139548160517701820) (lf 91269531746326))) (node (node (node (lf 86321394720907) (lf 115462009143366) (lf 86321394720907) (lf 86321394720907)) (lf 16711622825) (lf 6376087631) (lf 3408225)) (node (lf 118209782210711) (lf 1468216364308684866) (lf 139104127393965) (lf 1080956277062393896)) (node (lf 11544101029) (lf 131405532684431) (lf 69826975031351) (lf 78074452492296)) (node (lf 1071953480082833550) (lf 135804250415303) (lf 3187075) (lf 91269800181786))) (node (node (node (lf 25840603750411) (lf 130857722298476) (lf 25840603750411) (lf 25840603750411)) (lf 12685107373) (lf 1827033) (lf 3342697)) (node (lf 972878684850667656) (lf 57729259970569) (lf 1144046262788145326) (lf 1116992771199516707)) (node (lf 57727112241161) (lf 14027432137) (lf 136905775554793) (lf 78074720927756)) (node (lf 133053390700724) (lf 9076798002144061472918) (lf 3178765) (lf 115459727441956)))) (node (node (node (node (lf 1122313) (lf 135253084520516) (lf 1122313) (lf 1122313)) (lf 1499191) (lf 12765696389844770185298) (lf 3309863)) (node (lf 79724190736521) (lf 17114325175) (lf 136905372803273) (lf 3383707)) (node (lf 103914386186381) (lf 8560262142083443769480) (lf 16846348531) (lf 1117009263874179139)) (node (lf 8560118005452542083208) (lf 64327135158341) (lf 9372081034555501134010) (lf 91268994875406))) (node (node (node (lf 1006739467) (lf 135254024044626) (lf 1006739467) (lf 1006739467)) (lf 3825655861) (lf 8389369933) (lf 3457359)) (node (lf 14295670941) (lf 1630403) (lf 137454927315179) (lf 1143997876692082712)) (node (lf 999903581552427150) (lf 1062970472097415308) (lf 139104933028053) (lf 1144050653250650147)) (node (lf 1062952877763625100) (lf 134705007206597) (lf 69827243728991) (lf 115458787917846))) (node (node (node (lf 112710479093899) (lf 135253218738246) (lf 112710479093899) (lf 112710479093899)) (lf 12685107355) (lf 14967070935) (lf 3539297)) (node (lf 963870386419859607) (lf 963883583378350274) (lf 1135037413930401964) (lf 1116987273641484332)) (node (lf 1324083581899038754) (lf 1071971074416623758) (lf 136905775538359) (lf 91268592222216)) (node (lf 11879702697) (lf 122609976631447) (lf 3252619) (lf 127553684439066))) (node (node (node (lf 9961593105864873598986) (lf 135255903092846) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 12685058205) (lf 1777873) (lf 3285391)) (node (lf 10404369013426501148682) (lf 110514274869385) (lf 62129722695761) (lf 1116994970222805027)) (node (lf 92919941079177) (lf 14027399313) (lf 1121531563521802424) (lf 91268860657676)) (node (lf 1482805) (lf 5973385289) (lf 3211543) (lf 115459861659686))))) (node (node (node (node (node (lf 286725) (lf 137450094542886) (lf 286725) (lf 286725)) (lf 12685058213) (lf 14564384921) (lf 3522841)) (node (lf 96217938911371) (lf 1564735) (lf 1990891) (lf 3162487)) (node (lf 102815008776331) (lf 128106595147913) (lf 132507192074417) (lf 1135017065582231619)) (node (lf 128105521160359) (lf 1522266157846519874) (lf 69827377979451) (lf 115458116829196))) (node (node (node (lf 9740061028098951421956) (lf 134153707094086) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 16577405111) (lf 138003676356819) (lf 3506491)) (node (lf 97316510998665) (lf 1564857) (lf 136355549880488) (lf 819734301515366416)) (node (lf 990895282651873420) (lf 130306155323589) (lf 1990867) (lf 1135024762163740707)) (node (lf 97318390243469) (lf 119311307530437) (lf 2072701) (lf 108861181181966))) (node (node (node (lf 10403045515) (lf 115461874925636) (lf 10403045515) (lf 10403045515)) (lf 12416639145) (lf 14832804045) (lf 3293523)) (node (lf 14228553884) (lf 11953868503918561476612) (lf 62129722466349) (lf 1116979577059827742)) (node (lf 29139809902597) (lf 12322920488879407095878) (lf 1117027414004367540) (lf 7895990176750040891422)) (node (lf 131403519221903) (lf 65426781003847) (lf 140204310388927) (lf 9076680872263355498518))) (node (node (node (lf 918828891648401546) (lf 134154512400466) (lf 918828891648401546) (lf 918828891648401546)) (lf 138001528610971) (lf 17114587351) (lf 3309923)) (node (lf 1261056277933662230) (lf 44535120453701) (lf 69826438094895) (lf 819754091852234787)) (node (lf 11678318759) (lf 7583965263) (lf 1144050661371822262) (lf 130851011411976)) (node (lf 16174686381) (lf 122609976533143) (lf 3350935) (lf 115459727441956)))) (node (node (node (node (lf 1589386) (lf 129753513033766) (lf 1589386) (lf 1589386)) (lf 16443154597) (lf 16711885001) (lf 3195173)) (node (lf 783713206245908618) (lf 8523341855) (lf 1908841) (lf 3309943)) (node (lf 981886983952629915) (lf 119310502109321) (lf 1085498367919390896) (lf 1135019264605519907)) (node (lf 101716168319113) (lf 1089988771796639938) (lf 13946306040904549089338) (lf 108861046964236))) (node (node (node (lf 110512261243017) (lf 1933420) (lf 110512261243017) (lf 110512261243017)) (lf 16577454263) (lf 1126021967399051474) (lf 3260741)) (node (lf 936828446616682632) (lf 1515697) (lf 1925227) (lf 954842291477438480)) (node (lf 105014032031887) (lf 121509793800333) (lf 66528305913909) (lf 1135026961187029059)) (node (lf 130304812884133) (lf 134705007206611) (lf 1139548161054703836) (lf 137448483930126))) (node (node (node (lf 42334217707533) (lf 134153572876356) (lf 42334217707533) (lf 42334217707533)) (lf 12416622745) (lf 14832738461) (lf 3473755)) (node (lf 1252047979033067543) (lf 116561655931074) (lf 139104127639757) (lf 774711499381112872)) (node (lf 10773132750418740527108) (lf 131405666967695) (lf 69827109511255) (lf 6051162634893771505672)) (node (lf 131404458745999) (lf 119311441748167) (lf 1148555359906676926) (lf 130851950936086))) (node (node (node (lf 25839664226315) (lf 134155988795496) (lf 25839664226315) (lf 25839664226315)) (lf 4094074909) (lf 17114587295) (lf 3228009)) (node (lf 14563877015) (lf 57729796874311) (lf 1144046262788374734) (lf 1135006070465912884)) (node (lf 31338833174565) (lf 14027448521) (lf 66528440393833) (lf 108860778528776)) (node (lf 12550856885) (lf 8191327264458147414166) (lf 3211529) (lf 135250937036836)))) (node (node (node (node (lf 2483134469) (lf 1605700) (lf 2483134469) (lf 2483134469)) (lf 12685058213) (lf 51133398278171) (lf 3162407)) (node (lf 927837191354310794) (lf 17114325179) (lf 66527500509225) (lf 3244411)) (node (lf 10537361549) (lf 7969930299079227113608) (lf 16846332147) (lf 1144027563506122819)) (node (lf 6789194545579406164104) (lf 48933972369477) (lf 140204578791611) (lf 82472901722126))) (node (node (node (lf 109962438312073) (lf 2048122) (lf 109962438312073) (lf 109962438312073)) (lf 105015642742935) (lf 1126021967331868826) (lf 3211591)) (node (lf 12147990681) (lf 581699) (lf 16040960235) (lf 1134986279256612880)) (node (lf 999886538786652302) (lf 990906280989720716) (lf 1675405039931916340) (lf 1144046255204073539)) (node (lf 1062952877965025444) (lf 16443416787) (lf 1139544861982818492) (lf 91269531746326))) (node (node (node (lf 95117487743115) (lf 127556637229126) (lf 95117487743115) (lf 95117487743115)) (lf 16711622809) (lf 6376087583) (lf 3473761)) (node (lf 100066162573463) (lf 1468220762355195970) (lf 1135039063399416012) (lf 1116985074618007587)) (node (lf 12080971941) (lf 131406606491791) (lf 1684415537923154006) (lf 82472499068936)) (node (lf 1071961176731410574) (lf 119311441649815) (lf 3195139) (lf 1261594))) (node (node (node (lf 43432789794827) (lf 135255768875116) (lf 43432789794827) (lf 43432789794827)) (lf 12685107357) (lf 1827025) (lf 3178861)) (node (lf 1269787) (lf 114912455614661) (lf 1144045712696787118) (lf 1144014369366392867)) (node (lf 57727112224777) (lf 16174948557) (lf 136905775325369) (lf 82472767504396)) (node (lf 16241836212) (lf 9076798001593970114710) (lf 3244301) (lf 107763280150566)))) (node (node (node (node (lf 22541666230281) (lf 1622086) (lf 22541666230281) (lf 22541666230281)) (lf 65424633159703) (lf 12765696389844770185242) (lf 3326247)) (node (lf 97316511015053) (lf 12819226783) (lf 136905372803241) (lf 3506559)) (node (lf 121506572230797) (lf 8560262142083443753096) (lf 16577880275) (lf 1135023662652096579)) (node (lf 8560118009301034123400) (lf 64327403610181) (lf 9372081034555501002938) (lf 107761669537806))) (node (node (node (lf 1812045835) (lf 130857453863016) (lf 1812045835) (lf 1812045835)) (lf 3825655833) (lf 14832853205) (lf 3162451)) (node (lf 12080873624) (lf 1728707) (lf 1941613) (lf 1080949679992627228)) (node (lf 303139) (lf 1695823) (lf 136905641074869) (lf 1144050653250650179)) (node (lf 1433647) (lf 14832804037) (lf 69827243728959) (lf 127553416003606))) (node (node (node (lf 112710479126669) (lf 137452242026566) (lf 112710479126669) (lf 112710479126669)) (lf 16845873339) (lf 14967070927) (lf 3162467)) (node (lf 117659959279767) (lf 113263121064130) (lf 1135039063399170220) (lf 1135001672419401772)) (node (lf 1324087979945549858) (lf 1071978771065200782) (lf 140204444672183) (lf 107761266884616)) (node (lf 11879702673) (lf 135804116164807) (lf 3260675) (lf 91270471270436))) (node (node (node (lf 87420906365067) (lf 137454926381166) (lf 87420906365067) (lf 87420906365067)) (lf 16980091061) (lf 122060556402896) (lf 3482023)) (node (lf 87421711769739) (lf 128107132035271) (lf 132507192107241) (lf 954873077803057219)) (node (lf 128104447402149) (lf 1728595) (lf 1121531562716496056) (lf 91268860657676)) (node (lf 1387141674337476644) (lf 5973286937) (lf 3277079) (lf 127554489745446))))) (node (node (node (node (node (lf 548869) (lf 107763280150566) (lf 548869) (lf 548869)) (lf 1548469) (lf 14564368585) (lf 3244315)) (node (lf 113810124955787) (lf 4228341791) (lf 1925315) (lf 3211639)) (node (lf 120409073868939) (lf 128107132035269) (lf 132507057856721) (lf 1144024264971190339)) (node (lf 128104447402121) (lf 120410953392339) (lf 68727731871803) (lf 127552744914956))) (node (node (node (lf 9740205152083120300036) (lf 135253218738246) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 101717107859607) (lf 122610245066907) (lf 3350935)) (node (lf 114908697043081) (lf 1564849) (lf 131957033337000) (lf 900799095143686160)) (node (lf 17044242358287) (lf 114912724033677) (lf 2007157) (lf 1144031961552699427)) (node (lf 130304007577765) (lf 134704738771155) (lf 68727732084845) (lf 127552879132686))) (node (node (node (lf 84671925944459) (lf 127556503011396) (lf 84671925944459) (lf 84671925944459)) (lf 12416639129) (lf 16980353237) (lf 3342675)) (node (lf 1237015) (lf 117111747322053) (lf 68726792233005) (lf 1116979577060089886)) (node (lf 10773132750418941878306) (lf 12322848423588720590862) (lf 1135041812513849524) (lf 7896017198347805163550)) (node (lf 105015105872015) (lf 47834326425623) (lf 140203773386943) (lf 108861718052886))) (node (node (node (lf 918828892453707914) (lf 135254024044626) (lf 918828892453707914) (lf 918828892453707914)) (lf 16845856923) (lf 14967038111) (lf 3342691)) (node (lf 1261056277933662216) (lf 48933166964805) (lf 13503584176538449985582) (lf 963869282075574307)) (node (lf 12215189671) (lf 5436448841) (lf 1117028513516011702) (lf 134149546344456)) (node (lf 11879653521) (lf 135804653068439) (lf 3514795) (lf 127554355527716)))) (node (node (node (node (lf 872488965) (lf 135251071254566) (lf 872488965) (lf 872488965)) (lf 2007221) (lf 14564270233) (lf 3260709)) (node (lf 927828394321764490) (lf 12819325111) (lf 66528037642313) (lf 3342711)) (node (lf 981886983818403978) (lf 128106595131529) (lf 1085498367650955440) (lf 1135019264605519939)) (node (lf 128105521160357) (lf 1089990970819895490) (lf 139105067229371) (lf 115458116829196))) (node (node (node (lf 92369178460297) (lf 1949806) (lf 92369178460297) (lf 92369178460297)) (lf 12282290327) (lf 999920078253867162) (lf 3293509)) (node (lf 936845489248256140) (lf 104466222612656) (lf 7449976939) (lf 1080943082922860560)) (node (lf 122606218076303) (lf 130305886822541) (lf 68727329169461) (lf 1144034160575987779)) (node (lf 130303739076749) (lf 14832804051) (lf 1139548161054703804) (lf 90170020102166))) (node (node (node (lf 81000834017446539126980612) (lf 135253084520516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 16711622837) (lf 16980353181) (lf 3490139)) (node (lf 1252047979033116695) (lf 116561924366530) (lf 139104396091597) (lf 900812289283219496)) (node (lf 99517413531813) (lf 131406606491847) (lf 69827109511223) (lf 76974940848136)) (node (lf 855780697969049742) (lf 135804250415315) (lf 1148553160883421374) (lf 135249997512726))) (node (node (node (lf 43432789811215) (lf 135255500439656) (lf 43432789811215) (lf 43432789811215)) (lf 8389107765) (lf 1585318752055656528) (lf 3260777)) (node (lf 12416393353) (lf 57730333745223) (lf 1144046262788374702) (lf 927841584031490102)) (node (lf 22542605918217) (lf 16174948559) (lf 66528440295513) (lf 115457848393736)) (node (lf 16308953269) (lf 9076798002144061571222) (lf 3293449) (lf 137449960325156)))) (node (node (node (node (lf 4630618117) (lf 115461874925636) (lf 4630618117) (lf 4630618117)) (lf 134702859460773) (lf 52232909905947) (lf 3211559)) (node (lf 9346855575561) (lf 12819292335) (lf 1621357445551554600) (lf 3277179)) (node (lf 12684861595) (lf 8560226109437932765320) (lf 16443662547) (lf 1080980466318344259)) (node (lf 8560118009301034123428) (lf 51132995625029) (lf 140204578660539) (lf 90169483231246))) (node (node (node (lf 900812294652559497) (lf 127557442535506) (lf 900812294652559497) (lf 900812294652559497)) (lf 135801968320663) (lf 1810525) (lf 3293511)) (node (lf 14295474329) (lf 680003) (lf 16846266603) (lf 1143993478645571600)) (node (lf 999903581552459926) (lf 1062963875027648652) (lf 1675407238955171892) (lf 1135043453861691427)) (node (lf 1062946280693858444) (lf 134704738771141) (lf 2089087) (lf 108861718052886))) (node (node (node (lf 112709673787531) (lf 129755660517446) (lf 112709673787531) (lf 112709673787531)) (lf 1531963) (lf 6375989279) (lf 3490145)) (node (lf 117658348617879) (lf 1468220762757849154) (lf 1135039063399415980) (lf 1116985074618228776)) (node (lf 12081004709) (lf 1071978771065200838) (lf 1684412239320891446) (lf 82472499068936)) (node (lf 1071961176664227982) (lf 122609976631495) (lf 3219847) (lf 107762474844186))) (node (node (node (lf 43433863536651) (lf 137454792163436) (lf 43433863536651) (lf 43433863536651)) (lf 16980091067) (lf 1810649) (lf 3244397)) (node (lf 50031738740763) (lf 119310502125765) (lf 1974385) (lf 1144014369366499382)) (node (lf 97318121824421) (lf 14027432081) (lf 1121531563521933528) (lf 90169349013516)) (node (lf 16241868980) (lf 1777753) (lf 3244303) (lf 108862791794726)))) (node (node (node (node (lf 40133852274697) (lf 115462009143366) (lf 40133852274697) (lf 40133852274697)) (lf 11437260579666835849238) (lf 138003542139091) (lf 3375413)) (node (lf 97316511015049) (lf 17114325167) (lf 132506789159081) (lf 3539327)) (node (lf 121508719730843) (lf 1679437) (lf 2023667) (lf 1144030862041055299)) (node (lf 8560118009301034107016) (lf 102762974726248130400632900) (lf 9372081034554964132026) (lf 1163278))) (node (node (node (lf 1812062219) (lf 135255500439656) (lf 1812062219) (lf 1812062219)) (lf 8120639543) (lf 14832853197) (lf 3195219)) (node (lf 14228357272) (lf 1613893) (lf 68726792478797) (lf 1116978477548199964)) (node (lf 319523) (lf 44535523106831) (lf 139104664330421) (lf 7895918111459421437968)) (node (lf 61026049777679) (lf 16443416773) (lf 14093884496544365527102) (lf 129752439291926))) (node (node (node (lf 112711552966797) (lf 127557442535506) (lf 112711552966797) (lf 112711552966797)) (lf 138001394393243) (lf 17114587355) (lf 3195235)) (node (lf 1253401) (lf 117661167575234) (lf 1957999) (lf 819750794189783086)) (node (lf 1324087980348203042) (lf 1071978770998018190) (lf 136905775308983) (lf 1114120)) (node (lf 16174686383) (lf 118211661586583) (lf 3293443) (lf 107763145932836))) (node (node (node (lf 96216999387275) (lf 135256305746036) (lf 96216999387275) (lf 96216999387275)) (lf 12684992669) (lf 876611) (lf 3178869)) (node (lf 102815008792731) (lf 114912455614601) (lf 132507192107217) (lf 1080973869248479299)) (node (lf 97318121824393) (lf 50033618231379) (lf 1121530463204868280) (lf 107761535320076)) (node (lf 12416622757) (lf 14564384981) (lf 3293463) (lf 129753513033766))))) (node (node (node (node (node (lf 1161964990027087876) (lf 115459861659686) (lf 1161964990027087876) (lf 1161964990027087876)) (lf 16443220149) (lf 16711885013) (lf 3277083)) (node (lf 113811198697611) (lf 4228309023) (lf 1990851) (lf 3252619)) (node (lf 837756402579759242) (lf 114912455598217) (lf 132507057856689) (lf 1117004865827602467)) (node (lf 97318121808009) (lf 8929206034056162730178) (lf 69827243630683) (lf 130851279847436))) (node (node (node (lf 9740205152083657170948) (lf 1720402) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 12819292327) (lf 138003676356763) (lf 3178821)) (node (lf 114910844559497) (lf 1548473) (lf 136355079848104) (lf 918813493921603600)) (node (lf 87421577519247) (lf 130306155323533) (lf 68727597867093) (lf 1117012562409111587)) (node (lf 130304007577741) (lf 14564368595) (lf 139105067245805) (lf 130851414065166))) (node (node (node (lf 1155085) (lf 129755526299716) (lf 1155085) (lf 1155085)) (lf 16711622839) (lf 14832803997) (lf 3391829)) (node (lf 30238650343447) (lf 954875284611965122) (lf 13429734148749316948012) (lf 1134993975838007326)) (node (lf 10773096719422698307588) (lf 131405666967751) (lf 1135043461982617780) (lf 7896134291938117009438)) (node (lf 131404458746023) (lf 65426781003799) (lf 1148555360443678942) (lf 115458787917846))) (node (node (node (lf 918828892453732493) (lf 137453047332946) (lf 918828892453732493) (lf 918828892453732493)) (lf 1126004373065261210) (lf 17114587343) (lf 3178857)) (node (lf 10268893321) (lf 57729259987013) (lf 132507191861423) (lf 1080962874132160564)) (node (lf 12215238823) (lf 5436448785) (lf 1144050111280234678) (lf 137448081276936)) (node (lf 16174686377) (lf 135804116066455) (lf 3547567) (lf 130852890460196)))) (node (node (node (node (lf 2483101701) (lf 137450094542886) (lf 2483101701) (lf 2483101701)) (lf 12416622757) (lf 16711884953) (lf 3309861)) (node (lf 927837190414786698) (lf 12819325103) (lf 66528037642281) (lf 3187075)) (node (lf 981886983952621706) (lf 128107132035209) (lf 1085497268139327664) (lf 1117005965339246659)) (node (lf 128104447385737) (lf 1089990970954113218) (lf 139105067163835) (lf 135249326424076))) (node (node (node (lf 109961364504713) (lf 1998964) (lf 109961364504713) (lf 109961364504713)) (lf 16577388711) (lf 1126021967399051418) (lf 3342661)) (node (lf 936845489248256136) (lf 1597507) (lf 8255283307) (lf 1116971880478433296)) (node (lf 122606218043535) (lf 130306960629901) (lf 1675407239156768852) (lf 1117024657037197379)) (node (lf 130304812884109) (lf 134704470319301) (lf 1139548161054572732) (lf 90170020102166))) (node (node (node (lf 81000834017453136196747268) (lf 137452107808836) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 12416524441) (lf 1826911) (lf 3318163)) (node (lf 118209782161559) (lf 1630279) (lf 132507057627309) (lf 900827139132686376)) (node (lf 98967590600869) (lf 122609439662223) (lf 66528440148023) (lf 7231754255613330292744)) (node (lf 1071961176731410598) (lf 119311441748119) (lf 3162371) (lf 137449020801046))) (node (node (node (lf 43433863553039) (lf 137454523727976) (lf 43433863553039) (lf 43433863553039)) (lf 12685107381) (lf 1827037) (lf 3309929)) (node (lf 119309428007049) (lf 57729259986953) (lf 1080995317913600174) (lf 963870381587218467)) (node (lf 57727112241189) (lf 14027448465) (lf 66528306077785) (lf 135249057988616)) (node (lf 12483739828) (lf 9076770979996205891734) (lf 3326217) (lf 107763145932836)))) (node (node (node (node (lf 4630814725) (lf 127556503011396) (lf 4630814725) (lf 4630814725)) (lf 16443154597) (lf 67626072694811) (lf 3260711)) (node (lf 44531361882121) (lf 12819292319) (lf 1621361843598065704) (lf 3416479)) (node (lf 14832345243) (lf 8560262138234951729288) (lf 2007283) (lf 1117009263874179107)) (node (lf 8560081976655523119240) (lf 64327672045651) (lf 9372081034555501134042) (lf 91268994875406))) (node (node (node (lf 1138699) (lf 134154512400466) (lf 1138699) (lf 1138699)) (lf 9076653869361651826838) (lf 6241869909) (lf 3342663)) (node (lf 14295670937) (lf 1614019) (lf 16846282987) (lf 1116976278524944408)) (node (lf 999903581552459918) (lf 1062970472298815628) (lf 139104664576181) (lf 1135043453861691459)) (node (lf 1062952877965025420) (lf 14564368581) (lf 69827243729007) (lf 1228822))) (node (node (node (lf 95118293049483) (lf 134153707094086) (lf 95118293049483) (lf 95118293049483)) (lf 11585104751533025091610) (lf 8523603999) (lf 3514795)) (node (lf 117659959230615) (lf 118211393167559) (lf 1080994218401956012) (lf 1134999473396146216)) (node (lf 1368103) (lf 999913480378695822) (lf 1684415537855774774) (lf 7231862342004387381256)) (node (lf 11879702701) (lf 135804653068499) (lf 3227907) (lf 108861986488346))) (node (node (node (lf 43433863667727) (lf 134156391448686) (lf 43433863667727) (lf 43433863667727)) (lf 12685058221) (lf 1810641) (lf 3244399)) (node (lf 10404369013426366930954) (lf 128106595147973) (lf 62129856946281) (lf 963872580610506787)) (node (lf 101716168335525) (lf 16174948553) (lf 1121531563521933496) (lf 7231862344203410636812)) (node (lf 16241868982) (lf 5973401625) (lf 3162391) (lf 1359910)))) (node (node (node (node (lf 40134926016521) (lf 127556637229126) (lf 40134926016521) (lf 40134926016521)) (lf 12416639143) (lf 121510733439131) (lf 3506485)) (node (lf 114908697059465) (lf 17114325151) (lf 136904835670185) (lf 684626312694005776)) (node (lf 12684861581) (lf 59928551661581) (lf 16846315731) (lf 981902379597906006)) (node (lf 1417261) (lf 12544200349672429731908) (lf 9298289549712696230074) (lf 127552879132686))) (node (node (node (lf 9597722763) (lf 135256305746036) (lf 9597722763) (lf 9597722763)) (lf 3825639449) (lf 16980353243) (lf 3227987)) (node (lf 116560313417880) (lf 11953832472922519257092) (lf 68726792478765) (lf 819741997224189982)) (node (lf 1351717) (lf 52232104501263) (lf 1135043461982863572) (lf 7895963155152276619294)) (node (lf 97318524477583) (lf 9003002018649834406084) (lf 140204578889967) (lf 135249997512726))) (node (node (node (lf 774704907479523466) (lf 129756465823826) (lf 774704907479523466) (lf 774704907479523466)) (lf 12819325083) (lf 14967070879) (lf 3228003)) (node (lf 48929945346057) (lf 117661570228418) (lf 69826438324303) (lf 1116988373153112110)) (node (lf 100617059377319) (lf 1712209) (lf 140204310192311) (lf 115457848393736)) (node (lf 11879686313) (lf 135804116164759) (lf 3318163) (lf 108862657576996))) (node (node (node (lf 113809185431691) (lf 137455329034356) (lf 113809185431691) (lf 113809185431691)) (lf 16980091053) (lf 876579) (lf 3277173)) (node (lf 102814874558603) (lf 128107668906183) (lf 132507192107185) (lf 1117002666804314147)) (node (lf 128104984289447) (lf 1522263958689046594) (lf 2056315) (lf 108861046964236)) (node (lf 1515701) (lf 14564384969) (lf 3326231) (lf 134151559610406))))))
set_option maxRecDepth 524288 in
private def p18101 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c2ef49a184362212328c6390ca1267e17b82dc911b2234169499d920e0b241fe844308f5266e25284a104a226662008578932f0b841c88906932b0b9c169468f85121a3c2de4993813200c24c8c0e70065263e17782d2931b08640b48164931705e40a7467d8cfa12024c4c2d3130f22bc1bf4985824e022a46dc25b03e9098e12e82628423084446d498386ea02ba131c2630559260620780c092ff084c0aa497d838205d40b1497b8656240a4bcc297027125de17482d292eb0db40f3850e92e705cc4b8c00f028d25be10c81668be705a40b145d78392058a026c095001a175c2f9804c92db08b40b34969845a22ca4b0c013028d242602088d691cb1a142aa469b84e206da34bc39906fd1a4607380bc8d1f179434d46878226019233fc52104ca07d233ec64306fd19ee1bf863b058519e602089688ceb16d42a94657856a2582327c2bb12110b3615b82cc8c9b092447242c385620b0a160c2b105810afe15882be828f04ec0a342d385660b4a0a5c13b0295052609d8148828b04ec0a246258cae1932003c625000d17fe31285fe8bdf18942f745fd8c9e17f22f6c64f0bd918e633d86388c931a5c32446698cf219fa303c6790c0d199e34386748be71a1c2f946638d2219a22f5c6910bd51966347867c8ca71a3c33344818cc61202236c65908d91946329846c8bc3194423640078bc2001a2e9c5d3000d0dfe15a837e87070ad41c1496b856e223a0adc13d02b5056609e815885ab0acc16a4313880a0c4a485c37112150b2615b82c887170aec1c5438985760e221c3c2bb070d0b1e15b82c685bb0ae416e42db85720b6a1c6c2bb07190e3e15d838e926f0adc49b496982260432450c35105bd227601f809900c5222609e88a08cef12bc415435d808622721acc481111219da0eac35d08e60d620e8c1d1054a075203cc03d00f1139625884e48c370acc30d49679116182a30dc13d0c35162e25885b70b1525961e482d4926b15ac2aa46898cf21a2234ac6790d291cf603780770e790b4615982d0916b04ec49a4693856622d444245d9910e18a22c5c58b0bb21a4a2eec0070bba18624b1c481000e177433149618b16230c1c1495f824e036a4aec2b305aa18ce00386330d22174a330c661070522ee451815a89cb16dc272489d824e024a332c665090117d609e88ba80f3049403c8007113a17d24adc45d0b990c5e11481f70522034a18ac31508f20c5a4acc2810b61255e1b8843d08f525561bc80ac8a7b14f44a9c4450b5d25460f081b6929f11bc2398336929b0ffc230836b08f5126e25984f28933126424d8030859b1344166494b8a2a0aec1d9838c8c37186c0ad494985720be416449478a2212224a2c517041a07d234cc2f9005d188634c86208c03195c3004943896613aa4a0c0cf01e11a163488684927f05e40a945db8bb6001a49ec0e701ad24e615b89389277120c29f4939877a0b3249bc30d059124d6161892f0291223644684808cb7196c24049338a2e14fa498c8950c6124be307862d8c9e18b2301c5230911179e2f386028c4f1204313868f0cb522ce290826503ed17a634785e88c37186c45982d2925b0f7416f492b8086002a16fc2b905bd0c4e1b8831281ff03fc00543a1886e0e8232ac65508d90e862368655074124a614a81d902be0732493c27d02a92496139828d0559248e1de80c092432424216491f8a4207ca48ec28f0559246e2898488923308240a9491788c20b5c1ab48eb83ae23aa189c2c506252456020800a9227116c23d491188b211ea487c213055924361bb850e92170b14221833292130e241c5851f085d241e15b82ca920b05340ce4903856e0b3225cc4b90911240628e81f491ff121c00548fd8082017a47dc44d0245195632886478d2e191a2f2c5e50caa11b247cc44b0246016400545f98d2217e247bc40b0af51816343860491eb12d426c48f384c2089c478c52103ed23be24f857c91db12d426b48eb84ee0ab2474c1df04ee05340d848e78a321222472c27703be0ab2471c40506e20b1418d48e1896a122246fc2b90015237610788db82ee054a462c2b71189236610481f491a702ec46980c2881b103407841a38352068c15648d7856e002a46ac291026122b615b84888c2b22b430a48d3881203c2468c3b11039233e29088c8919b0ae41ed838e91971474464c4b709110b6615c82d8918f06b40aa48c587620e32461c63f11831a1c34948bf8a3a1222339c68f0ce522f610b81549177228c0ac465d8cba120245cc6170bf719e42fd46358c9e18d22ebc5d7000d22de30486128bbf001c2eec5df0bb9178e2f1861a916b186c16a88b38bc618da2eac5d5056618cc16a48b18c6a193c30c48af8c6622b6348863c915700ec454c2c30ba3189c2e885cf8b9e001a308c5e30c210e0615a83808c77225431d4891800e22440a5415d827a0572321c64f0c8519863308480914f12041c086618cc2190633c8640914b0bdc25048a389021854348865c82bb06f40ae48978a3e225a450c16f02b5227e33084808c131a3c30445f18d1e17c244ec6870bad226615d88989137026401f808e91330ec416648978576122244ac68f0c4d224e10685409123182434785ce911f00fc005488d8cba222e34886328bb3176432fc65f09012226343865e910f1a4430a4885827a0572441c2d70621) (ReplayFast.packedGroup 6 0xab2596c17f05592cae1178b298a3a07da0f8c25b15ea09ec0f84b27848208da592c25903e92b0658e8ac0911b0acc173888c9647093429d857c9643078405843b9807a001a1dac3b5077211ea58fc13d000d2c7616e836b05bd12fe25f8534963709fc0eb81b0963312d428985a70b3d2a5e0d688c7065a135c54b84d8962f0be416e4b158722030a589c46b0b912c46241853f049a1512587c1f5048207da550c28d02aa2a840a94b0d85ea241a585c3a3120d2c26256865a91870e0446185888c4f0ac43134b078892240a582c4490b55229e15a88a696070bdc2524b01856e24aa2eac5d50c7925860d0896095ff0b840b484a695fb15c42a044c98b4a132251bc017146d2bee2b884a6947f145c0f94631947e18c257cc391017d2bde0fc80be8b27164c2e54af58a42096c2cc408186de0202569c24915a52bce241827704f61362578c2f10ad60b0456b849695df105c1c14aed84b20ab2575c30305b506e60f9826f03ed06d60da82a903712ba6120815295cf00cc01683ff06f211ea1f9c00903ca076404743ef87e611c41f74ae587fe0fa2571c2b906d60d5a570c2b1108123562918ae303ee2354148813707b22b82571c523052e034409b8ae188be0e3a56fc41707012b760b3816503e607dc14781d90492081e10382ac95b710141fe82dc834b06ac0d282ac8c770dfc31d82c095b30d241a782cb08f60bd416e453d84f614f256bc62d0cdd0b2e15c82d7129a0b2422182ca95ab0b7c27784f1096e157a286caaf13da1432486c90d13da143a548c1dd15222abc16d4ad384820592166c2cd0a8d2b462008574959f17a40124acd878a0dfa565c113020d2b261198166958f0db42844ac582ca0a5412088ea958709140b24ac186360b7255fc29f08d604da55ec391018108f61b780b0847308e411e86e88103076c04080ac95770b9c15f4ab98816101c1654ab788ce0a642e44ab589d613cc559c1dd0a1d25364a6846105960ff423d4ab185b60b7c4abc45912ad062e107818b02a52abe1bb850c955b05e45544aab8392059a554c15104ee054a19cc27b02a90cd619c84770669154637887210aa21ce2553c24f01a52a3e2b58a8f092d2a9617382c0950b2a140654aa3830a058a4abc3ff12ad2a861218a9c81a30a5c0688a9f88ca04e254ec1df04e20ab254dc63b07012a66291838a952f09ec266853d12052a5626a84d704f62a4e22485ae95230db427381dd0a192a3e31a866e88fb11fc23e800d0ba52a361d88903120e0e2c1c6830b08b2255a545c3770a112a262328132950f033416a8a858bfe18da541c5bf0ac125d627684f312ea058a540c52103e929fe2ae89d294fb10042bd4a7b87fa0e141f64a7984ee09c40fa48ef84a223ba2afc4630abd29de048808f08ca034414b80430269157e14c855f0b91134613f84d10b6129160b88497148a056a53ac3e705bd29ce207857c8a6f14dc13d8489096e16c2538c32d059129be27d8a6d053a13aa536c4fb09dd29ae21e84430719048623a812114d30eb4533c0c3017a092c0784a6589f6135a531c0390bbd1a06161862d0d012986321868094bf005c160892f925e05222dec523071d0a2e14585bc8cf70e6433d46278c4e0b0a331c65d0cc626d252ec099005d26363318685092e26342aa46278276189a45dc13d1175296e0b8815894b30f741c744e5802e0afa1acc35909c9295e1cc82c08d0f01043434a558226030a451c13d11460572330c3c70cc1294e1d9838a94a30ef44834a4f8a420ae446449c1806e002a264c9c10991293600b82c2949705bc0ac4a4982f20542523c33b0d2522de45b8158948b178c3384897896a225a521c21903f207ca520c517091128be09d8017145d28fe44a82c0947b12cc2444a3b930e0b5251cc56b0aa528de15f892f029528d631a82d0946706f40ac4a31807a177a517c627058128b615c84889457005c0a3404d80720132514c60b110e056a513c663092d28960bc81629447091c2bd4a21815a02ac0f28032943f10ec2174a1d8a42236250dc27d036d286617f82dd0802128250bc1dd0a1528560e881d303b20592509c093011a28460ed80b0941f15a42aa496f837625ba506c3c305a9282e10d815a94130f04312c3910715188e3128622940f0aec48a4a05857624aa501c5a313f928062b5849693ff0e6429a49fd8ad614c24fdc9e703ce0b2446dc3730a1d080e290820311b527e60f1850a93ef063c0a949f58d12185a4f9c1690432056a4f8c0e7005d26a61e389a893df0f0c16949ed86da0b6a4f5c17b02c527a610581f293cf24340f381e302a1279623283ec93c7083c0a949e186fe0b841e082dc93bf0f0416a49dd87ba24b416e836b05ba26fc17f89c293b7147c1c6838b0796270a4ecc3471349275e2cf85990532256a4eac27b0b65274e123857893a30d1c17d82da939f0ebc48349cd875a0e324e5c3af1205272628f83b107160e3416383cb05e6270a4e3c3b1120d2716128857893871074211847a938319cc32d49bf8a3e0e3a04dc09b00bd17462e882be937b18d416a49bb830608940b2467984ca19e24dcc36d0a1526de31a82d2936b13dc24a49b3838226c60bf8162935f075c0d949ad8ad2128a4d5c30d120d26a610d80cc934f0be448349a585e60b6a2cec2f705b5166e2ce84830b3525c60b689709347)) (q (ReplayFast.packedGroup 6 0xb6a5fecbfd120d0c464818310980326042a14bff8482091c2a04bfd9206255c1c64bfb873218ea497c92f057d27b617d89ed09412fe61068a5497ef063c48c4453842e054a142c11300c9095e0668383050a114c12b461b85d205b430d43878a3e0e1a5ccc13d17312aee00a8aba80a30ff402848b5802e22d25fac51b16b52fce08980ba957b037455e4bf18572223a17fcbbf0bae0bfc5f7c1e712192fb62d3859697d70c0c253440195d61304181818508c2129c20083ec97b32bac181818517b12bf62888afc91eb169c47a4be989f612825f3c3c30c752f962d384d493130e644c4463b802e18ea5e6c513179918c6173863117412f8e173816f0c352f862b484a6935317fc2f189a897bf129c285c1e70a152f761e1837e915f0ac400a88ae96eb12bc5ba4bdb878e18aa5ecc163010200c2303c1e5015d171e23185c685ff0d444508aab0392181c16d83ff05fe0c6a3d8c13d0f612f5e1bc831a97ab13ec2524b9b85622e6a5e9c5870aad2ab62588aac93ff27fc27d8bbe97a3144c4704bcf8c52221c0ae4bcd8b4e151243ac833096220b2438c875096221c25e5c399175527861cc89e0914f0e644534a9b882e2a6a514c7cf09621f2a0a3ca29028d2f26511854290f712b443d469d8bc6056a311c03d024a2f242ed42578836188c12b40f9807a049407c85da898b0f1c26245e78bce1a725cdc015173526a64d489a100e2001a5e4c5fb01992ab644f8689165d292628885710a8522ae00a88aa944b2ab45128179149205940a981d7052a2f1e56982ac978b0d4457549eb93d605ec562c153158a05425e1cad311d52f0614985cc977f0d440e48ad5155509362a2853f049a29f25dec4b710592ce62b483911671177609d816f0bb92e2e158831f03422e2a455c2b11155174600882f10ba12eee170839105812ece00b8bb2865f0c9c197438788f6270c1d583868bbb17745194bb9869e0d2423d4bb787c20d3c16f4bb382762eca5dac34d05bd0d66258835897670ac44b14bb1813201824ffc8a106a2072455585d70c0e27fc53b460791420d440e48aab0bae29dc01482da81f3181c07c4baf8c861a2a180c3d106020b725d6c29503992eae322862f13c327841604651878e19f21a1c65106852ea61e882dc83d307a40f380308afb091c2be4ba7852204d233dc3c50cf52e96256882c97470e6433e4ba185ce2dfa319c2b30c662dfa5cfc4690269277e19d89de8b4316fc2d04b9d87322b32455c31f115522be01d80068fbb2dfc4578acc8eeb1dd400a87dc930f0b9c1e28399130e2dfa55dc31f15752a961cc8aa4973700ec2ef4b9985660d040de8078972f18644424b958ca6125a5c9c4ad12c52e460b68b8f94520522518c2b3146127fe0f28b8c88db0acc1dc405f8132017a11dc5a513fd032623680c9019a179c11d80e4971b058c0b38243033912fe0b984be95370e6454d4b8b8902197c32d862d0cce182427284c7092228aa5c4c23502c924c6174839912612e1e17482d0970b076c1564b83878a0b522eac3c50baa2b325c0c29b026924c6160893116ff0f141694b7d843e059a197c32f08f52dde5bb80bc96f7116c50f49838462035a032c05f13060192028c40307fe02f4028802e96f3044c2174b778496100c07840f7822203da596c28f16592dd62d285888f3f05bc3cf414b802e052a5b9c23111652dc631b82d296df06140b24b6d85fa00ba5b5c28d16c917ce2f9814896d3039c07480cf02ca059c0ec819c96cf05cc5764aa7844a2a9c0b24b65851e059a5b1c5bf0b2d2d860c0816489fb018413e806282730a6c09c42ff868e13f456a41af87960bfc16e41a7835e069c1564a9b95360b025afc2510af92d7611681f296b708bc0f94b5982da009a5abc3cb05b92d561e1867c96a70bfc1e982dc969305bc315c21b02b627d449a43a7879e0e9c1c5461581ba009a306c33b15d514d61738b48898b18541bf44c186060b7225fc1490a56125a25ec5d90581052e26284bd058618bc31586110cd212fc0a544bd898212f40a5860d0a69131600b813b0562227c33286270cd2184429a84c502952d4657486648c1b19a43064a5f82de0b9c52f4a4d863a2932530c2e902da297a299ca610a652c7e078840d08060b62578c64515bd2bb60088af08cfb0ad433e45d1856217424eac28d15d914de29b89d48cc712b43314627802e189a4a6c2b71299268e09d89a2916b0ac445a4ae985662c7a4b2c24315d111f601c847c83330acc4b2419783320aac0cb4b0b86122c2a536c4b314d929ee22c8a7a94df12cc5374a838a322a0a46cc52311b1165614985949647101c5914b4f853e2c4a570c2b315c123be20588ee94e7094c5394ab9856e2ae253fc40114fd134622484d0969b148c0fb4b4b8a4607d24acc44d12b12d261cc8b4793de0f0c4c34b4580220bc41604b4384fe11142d84b4189f6128a349c2e709c910ce1a081bd0d2510c6219846f08612cfe0e08166967b0f241694b3b8a3a08c40f94b398a2e150a59bc1d70399163613a858d0b5d172e0d681508b2b165422e85ca966b12cc5204b338a3223824a3c4b3128d26362b5898c966312cc27d84ec919b146c4664b2f8b6e155a595c571094113262b884a288af12bc264428b88ae0a2a0f8c22f0a3a07cc28e822f096e16fc0f88563049a2cac13081670382) (ReplayFast.packedGroup 6 0x17f432180cb06fe037457c405b83f22d6c09d87eb00061af4135813d123e07bc37887ed0472059c0fd828f0c3a188402d80c5043a16ec143873916261b0a02dcb5b02ca1bc409d87eb014e0dec3d683c70e420fbc02d8403049e03c41f6802b08c20b6a02dc0a706f61adc05f80c707fa2794361400383f204ec0018b5b015e1fac058891f03de1bc43af827300b60594151824f04ce1adc07e80d30d86031c3d640b183f2000c5ad813b015e1fac0538219045a1eb41e385550d1617f432180cb157a0dfa02dc05b044e02c415682810e6902d648e81668163029c09d822d124a1eb437c8a81078e1fb439085830abe1ce2057c1f900062374057817502a502be010805b83de09cc1384021844e249a001c1f9014e04ec09e87db14e61ffc2d78735183609b438b80b5088e1adc11f81fb0c3a187c310860101c2000c3d880e316760fdc400837f0c7a1a142aa855305120872001c13d0ffe04ec3ed85af0e6a306c38b8447014e0dec00180df00421fd402d86ff080a0efc0a982f305ee0b140b4847b0ff61c1c24b844f087219bc2f285ed06ce009202dc019088e029c1bd82e1003a1abc616805b077e11e40588bf1015d016e164815506ea016c5904021803204f405380030fba24c41708021003a1fcc16486d30d5e0dd402d8c3681c31c5c053837b027a1d6407080e507ea0fec1df86ff0fba0be43fa40a78fbe09f409e813b014e1f6c0fe8965181d1f7e09e80a702761f6c104813d0276029c3ed87df04fa244c5a54035830e30bc01a47df827a04ec05387db04fa1f7c09e80a702761f6c13e828d11b1244e61f81528fbf08246074081810200d2392c2e109ea12920a7c40b13a5029e13e854f014e05d43ef814e8ddf1c84377854d0e49053e104814e816f16b42d9841d016d053e0538175029d02de222838c814f08246078b4b016e249405380ba8d7f08bc5fa86bf0fcb08bc3af466d8cd219b235fc0b70d7d1f8e5a68b65169a09bc05b82ad0ebf05940ec81668dcb05f40df81628b9b07040b181e715a915de2d287348a9f04ec3f041058b9a256c23185bc816f087c2a740a7814e087c1258c0e814f148c08280a7016e08b45ae8b4d04de15dc59681668aef148c08280b716ba08245b48523020a02dc2bb8b5c820b100c204838a816f029c06e813b01e205e40be802b030a1eb43f280b70782041460786bf969a0814138cb6b0559041609d8219044e08bc06582ad0fd617f4102868b169624d449287e90766030a05bc52307160b7405b83b317ea303c4e986e4814f03740b28227045a08bc35f875f081203c41d983ad13a61f8c2de80a705be2c7448940a7814e0aec0058b4b0b7a041413882ad04ce270c18786e5029e1f7e0eb81628dcb04ec3ef87eb0f5a1fa43f283c90ad61c82053c2bb00162d2c2de810500620b7413882ad04ce029c4e14271827609d4138898b0fbe1fac3d687e907921c8c39085290dc91f8e5a5822d04320f043f18a85006225040b14a8582760b840a987df0f5a2a14169494182762e14138898b0fc11f8e1ea8c0308f51d7e35f8b4b02ca08bc116838d15321164201894107e2030c0b1827308822e1423d82fd00611afe0b2822f045a086406e813b016e0e3454c84590782100c1f88209040a08343f587ad0fd2032c2fe868b126a1f944a0816306062e140184577816e0e2a13ec13b0fc6082409e87f902761f8c35f817b106a05dc13e8a7316b615dc41b46bf8276054c3f14577907215dc2b586e884fb04ec3f181f902a604f43fc81f902761f8c0bb815504fa031461c8a9d0a5b0a3c564427d83f204ec3f18169187a20dc09e87f902f21d7c2968c3b106a2d6c41c8aed102a05540bb85770ad61c5c1db81750f7203c405d8c4104fa0ab411381ef0de20a4414980c70d7d2d6e28e8b5a988320d441b88390aee15ac35b4c3f953a055261ec1f9027629cc3f1452d83f204ec3f1852d14e7145c605452d827a1fe409d87e303f230ec1c880c1018620dc2d78a730a5614b439a4c3b82f6054a2d7c44d050216cc2d788c70cfe048a61cc13d16961fe43dc822d03dd220e1ff8882986f07940584c3587fa111423d49b9896a12dc4dc4133852e035c0994c3386d20ccc19a844909a9192612d8a8088371784324841a81f703ec09b4c0984fa06c25c2c2951709082e28b820b181130ae13e82ad03be30aa618c1df143530be0f08150924f249c1564c2d83c207940a74c2b83c200b2085c1eb0b7a0e3405c810b021a010c06843ab8756301a4a0c245128130a613e8c1c984f0ad42ef4add8a2e2b72612c5a7096a2c642cc845d087610b2611c22303fe07ca610c1c71591307e24381f303ea090c4924c018766301c28a838b1492116460083f0983b02ec06084470245285e28b81f4916f003c0b688b702911f563ea8843082e213a364c20503dd04d6113822d02691afe35f86c30a9a1b221c6c5230719139e1b684e7142d1bce11885668a9f07fc607454b8aa2152c2a786f293f3133c4fc46f78e461c942c186f6964f2d345938b4a983714b429386e89833092c0694c1787de0fb41ff82da982b08840ff81ee9827079c0b14c11820e0a5c0fb4b9f81162e7c0474c0f8a4607ca606c0e701a9302e0f98c09954207d2603c51507193016205857492a713ec26b84d304fe254a5b1c4b716c5300e17e803106de))) (q (q (ReplayFast.packedGroup 6 0x8cc14d80d292b70f0431282c0925f0ba40b6892e928305bc30f493f927e1f341ee8858927f0f6c1ef87c4926301bc01248a383ea2c3c475446b83ce090c156413588d62d3c33f8134826f245409b46dd87fe0b5c45141d385420aa40e946a380ee01b436e86a3125b076c056429d853a1722493c3a9120522962698b1b09ad082e4528b0304a226644cf40b5841602d248ec4a509420764480c251055923fe28a8a5291b3079c24e8aae91970c2448348c1854e2302461c443081f0dc423d4253881e094c2bc457b893e23bc2bd85110a892306154827b04fe05540c948b984de2472458c22d15b9031e0aa80c702a519ae28e8a3c8ccf2b540b344ad89ee12b44da84c70cce19aa457cac502c522ae14a8bc2915313ec4a141af93a206bc23d83d51769229e1d1847a91470dac18c489f856618844f7489184360f24065488d86de30da3a5c011002a1d2a401c12701a50fa623283e88ffb119406983ee8ff70d1c23d47ed865a240a099c133026d1fae0ef84d48fd3134c0f181b088530ec4383410b885222cc085867e8fcf116c16f47df81ce02ec02b8c28883f24b452c83dd13ba2d4c22d8735163a107c23d445f88be11942de47d1910a22e406647b18962228a0c0c17d03020ab22d0c519096e16823d6c3690ef30c14164473988c20b241b4899c8e6b0e2c5bd838e8e4f0b24192899c8e470c0c018472191fe07da38bc2a704923072385c3fd07d119de33b88328e0f2ff41c546ff82b222c416a46f9802224c237bc23116511bc60a882c9099e1292377c043025a284a374c2c3112a095a371c23101b51b4e25b88ac8d872e9441546bd834225ca35bc2b711951abe3108b828d130adc467467d879218aa204c2b1063a1022337c4ad0471199629183b3041a1512331c3c503f519861e2861c8cbf0f1c30e465d8c2209aa32dc8870439195e0fe8b96828b05bc0a246518bd209c231fc03d082e1872319c88511620b4a311c88704f9187615a861c8c43222c10e461f802e052230ec5df0705176e15985da8c03003c0b685fd8b9e05222f2c00d03f9177e00386448bb7001c5b845d3926a1a2413445d18376291a2e7c1fd0c1d000e0018a628b77000c61345af80062d522c5c0031745162600189a88b0b000c457458380062ab22bbc003173515d60018b508aa3000c2e8454f800622aa2a6c0030ca1152e00188a68a63000c330452d8006188a294c003172512060018b8a8773000c1dc447f80062242236c0031461115e001846c8873000c3194409800622a21fdc00311190fde001845687eb000c4b1436780062c221acc0030cc50a26001867c850f000c1ac42838006162a13ec0030ba509c600185ce84db000c2ed426b80061992134c003113d095e001865a847f000c32f42398006120210ec0030cb907f600185de800f000c0034079800601e20fdc00312b903e600180f8838f14645b1404d8006013209ec13b12f62c3423d413b876e0eec23d40f58a3a07ca070c1df033502d628b89e8816311841f640a7957215ea001c003014e153c1048a73016215d42bc818d02a502c62038980814f04ec09e851d1846038c3ed822f16b607dc10280b501c604ec09e87e50fb5000e09d813d000603843ed82090162029a071c2090163240428e8c2303e60a3448940a7827a04ec3ed820914e61ffc053847f100215ac3fd815317ee05540c4818d01c61fcc1cc80f5123e07bc4018255153a0a4c12f80b10fa20f0420b86571186153429486e281eb029c09e813b0fb6082453987ff0fe60e64400837b043203d4114828d05321ec44698a1d078e16bc40186f706fe18f42fc80cb01ba030422383fd077d03d609e87f302761f6c1048a730ffe029c1bd8237055a068c0d28927040609fc3bc87fd0176030c401831f0b4a03ac1df84430e15038e09e813b0fb6082453987ff100215ac3fd8153031a06240aa80a701c603d411b82ad034a249c101827f0ffa02ec40185a5019e267c39183c30fe903d609e813b0fb608240a9818d031205545fb880114e6029c1bd8229051a0a643d888d3143a0f1c2d788030dee0fbc17b82c9094201742678a1a81c704f409d87db014e11fc48f81ef10060954489829304be02c43e883c1082e2bbc32b863f0a9a230437185290b1103862a78021841223740a981550042031e0f78b6b153902c62a586ee804305e40ba820911ba08b401088d280b70b84253400380061ba40ff8209040a016c09e813b0fb61d7c0b382ad053a071c479828f0e721f9c3f681f70b6e14743f540af8ebe059c14d82ac80b71ba4104813b041a1fa409e87db014e0864116822f03d61eb43f586f9078e155434586830bfa190c32c80cd07060dfc29880f5086e16141348256800704ec09e81f900061af4135805b0fb629cc06180bb0ffe02bc12280b10452054c0aa8a9d034a28743fe8b430aee200a058c24504320e4409e813b0fb602c40fa828d02a604f409d8c3f0fb502c63d8813d014e147440083c706fe2ebc2aa40af827a04ec3ed81f9014e07cc48f81ef0de21474401823902a6055440081fb049e2a7430e82830526097c310821d0aa21f440628a7b082e1c9a02dc00303f2016c46e80c30176102405781ef02a605545128a9d0a5a03c2057c1f9045a24fc078405b83f22d6c00180a702761fac02d8219045a1eb41e385550d16) (ReplayFast.packedGroup 6 0xf2c40a4b9b90ca0f5442c4b1f8512265c44f49c3860e0b221c7c51f08f6270c1ec838e953f039c54f4a358cde0d0451a451b8a3610a22e7c00f0b9d27d617c8a50857f0c7c15f40bd81862c7c05e449d893a2fba3bbc5a5106d0a9655a829d0b9213bc15288da8eaf086c50589f50aad1d3e3a78013001a1d5a3a7c777001e1d3a58fc24b163d2e4e0b6861e857f1d2c15f4b7f85b60b7c1f1840e94ff05d40bb82ac8af329fc123857905b921ee5bf8997159921c643884af10f5210e15a884288bf117c5d34533873214cc34b4b918732153225fc6530c120bc40b984bf15d92e3e158825704d618242f1861f15eb056c0fc8219181d260e1cc83c706fd259e2d48af492ab27944b3898e8b370e645f340fb81ce260a03dc697175e24d2019c0e713e200cc0f2807b032a0a8c12480fb0175076e0b7821b171d071e103864880fb00cc016807d03b62552082c2a10552096c5c9859b096e041205bc5a1038e096c05b40ff841a03fa5bdc2e91311275e1e18b430c862bba0bec17d13ad2b2e1028b2487370e6c17282c08b9f173c4b84a87864a0b1a501c1f9140607aa532cb7b03e522e612488b8949b010c04941938486064a1f5c3ff07d522161c88a4c8fa300f44d14657854a2e4203bc4b314c901d60c0816280e701045654071856601c43e880cd150e17ec03a826c80e30acc038863705aa01dc039865680e3178c574807111091926324891f172f087c1564b938a4207dc2cf81f504f609041564b5796520ab40ff8221123d194617a8b56804f19440134b9183ca2e7a5c5c2f517512b0e1278ac2970b0cac1634ac7856a2072545ca8b158e0b6a5c1c00f0eb52e065ef84a084a729441294aad955a030a099c3e714ea3034073846902652dee13781f696ef003c5c84aa18a06128a216c45b0c0e10b421e864e832707640af819293cb05cc00781488d4701a43514953984a2dd2310c2b30c4109d617a82748ddf11cc37747398966254a2f2c2b30bc91bce17c8738845f1474379419b8546066a09ac22f026903fe1de80fe8cdf0acc337453984be3042149c2490525101e20385388e97005c3a548ed842e2a82441c01705810dae1b5888291b30d4416d48c3887a2792303c405118512fe00784be8aeb0acc2ba453d94e20cb40d685cb118e2364476853c80530de4014860695232a440b1453d82a2240c164853d09b6136425988d886ff0ad41bf4ae7834225c2056c0ad005d26fe230846309d50db61b6835a869702341a9834a925f0f4423d40ad88f6100c05680ab03ca2b9a482c017125d19364e189be86970d2c23d429f88c62f02149c1df1209017613b864d029a00241528293053e06c402e8106922310f44884b75841a2f32298c2b50a6110b621e845b085918861a084b10c420b524dbc9b716851096212847a962b148c2b34aa788b20fc423a842e89d30ae4118851d0dee13a42444721845a010c0938aa7162a1c8412f82ad13ae06fc0f2808a962b045412c8106955b2ddc1c542078402081a54fc20d076603024fcc37313f10d6627b82e115161b441ac46f18c5a190c4f04629807e02645cf45f18c5e184431488871559063e0c7830d0de10b0e08988fc82230f2410d8432811f02345c0808e809f17c444a804f0586044458a429b85362a7a29cc539088a0efa5b8c1e703292cf659e863516852da60b6816f0ec12cb6291822d16592d96194832308f5287650e82091542247a5b1c16f171d2c8e2038b23144607ca5adc2bb14792d5615a82568a27144c25a8bec93d3146c4f446af856a1aba3f1c7e3181d2d4e1d8838896a30ebc6034b43856608e2596c7e303e509be1378b6b0ebe2f1a594c2050c91266615589991336079c2534b2187aa0ea423d4b1b8a2a10a2589c903120e0dc419b45438906150a4adc2e712b62652058c2dd01620b6a044c469011204e2586c51f08512c2615d888e95f3049c579c0e701a52b96291842895b70aec4e04ad5927a039c3f287fd15ca241a063c8dd045a08240634ac983f22cea148c29112251fee1a687fa8e731ce458b4ac585ba1ce639c82da957b0eec0604ab984ce07ba557c2b50572002c01b800717952ab630f815b153b07e4542c219147d2a060b48b8e94f7083459d4a73841a28fa531c03711bd294e10488c68bff17fc3464a47823e234a518c5230412302a513c20916b5286e0e28ac894270a3414b810693bf0b9c4f7409b807e026a4afc35d13be257a464c51f057623220cdc2a5044e066a496c18512591f9628e8c2316b608bc3f281f71172059a4f4c3db11f70e3c2c9c38b05be2c7422d843b15b611ea274c48305be159c233829309d2164a080c273020223ea4f2c45b06d211ea2bcc40b0af1267615a827c8f5b11844ce45df898226ac4a48aeb07fa110c23087ad08f50dfe2ef837e925b058c15b830d126e00c41ba800b00fa015449649d7837e05824e9c2a10552073234ac4af04d21a545ba49d1933e16744dac2f70e7109d656d890681ff145c2a282b7142e030c13a80ff11f507b62b58a27043907ae0f581ed13ad24c649881588153079405449a9842e22f428884d10a8919b62b589fd0cda125a4c5c2db05be0bd41f1847a93030b244838369027500d616280e70d3200d41ba8055015a04ec1f180e7181a00bc097809f027525ce0f280ac92c72bcc0aa495d9592)) (q (ReplayFast.packedGroup 6 0x2db21e6c2db15c101b605383b1014e01b41ea83dd0796269c48382f70dba0bcc23d8903017b112c05e429b90de21a42d2886a80db01b405381690832025c159885900de0a6c4d58853075e0f3442b83b505c200ac05f866d12b22bda1e6c5150e0d0ebe159809710aa106442d85a30b4a215c28a824c853701bc159801b0f161e8c04b88550832216c053876b0152025414d86b30b4a2c6c42b429b814e106404b8b1b160e16aa0c1c0950d6502fe159885710b20c34602818280df0ec4053406d8a36029a00dc0a70832025c15882b300360f6c1eb83df079a216c42088550f460ebc42b85a5017e2e9422684770b561c6c54383050dba00a447787110d6601b4037829b0dc102fe15980a707b60f5c1e682b110820ec415982b1108202fc24d8906875f0ebc4e580bf081e241a00dc0a7003610341a2849307a20f641e78b1b098611320c1c18310a5130e1928307126e0ed21e8c2b310b2025c42a841910b6029c26183ff061a0fc4429846f08b2252c60283d08987271c053449387960f5417c84f908f60ec4543440d814e0ac4159876b0ed2124c261401d864a0b2200dc0a700320074206801b09860d1227cc3a91709130e1e583dd07aa0ec40908a8708f5006e053801d081a0f541ee83cb0032106415883c105ae124c42687c106360e7423b801b0766252c5bc80bc89270f541e582f3089b02fc23d440d8032029c20c809705620acc42d884110aa216442982cb07fe0c6423b832513962b441e8c8570b5606ba165c2cb014d0ed6159885310b2025c42a82b11082106442d8ad1076a215a165c2b30562271c42041af8b4a060e2b58736803b029c15882b3003a210405f89c705620acc4208b0b060a2e8c23d40bf875225ea00ec019014e0f2c1ee83d5003a0bec090847a803b029c1ea80bf07ba007400c8121035d00761588419109e029c1ee87c1109a0f541e5801902d20f042e388490b6e1c143ab880505b6060c1ad80f106de1ae400e86b4817f0bdc39340a7856a0ac442182b310a2029c2ce82b110860acc15a8851136a029e158884307a20ef415a885d017e025c15988510596127414983d10562210c17c876d05e60b5c1ff886508320abc053898b08f61f1c4df88f707c3150c29b893a814f0ac4421846f12061124152893b1622029a149c2b510ca025c42f84190526219a1e8c2b50562210c05f886510ba025c42f841910ce218c56885a50ad61cdc2d58445160d0b2e15a80bf10ca21741588843012e217c20c88670596218c56883b58b4a15ac39b85ab088a1032165c2b114a2210a149c8610b8e13dc2db8732817f0ac442182b3056a214405f89f5056a02fc42e82b1108605a43b68a510562210c15a82b310a20f8420c82e105e60ed4265890304ff1444224853f0a8a15a40fc84970ce218444f289a90fe102fe04b841905660ad442883e107a22d7c249885f10ce218c2d2885d04fe218454584f70e5e1cc42d585ad08ee09ec05f86e684ff025c20c82b3056a21441f083d116be124c158884313b209fc24889fb16e109fe15982b510a20ac442189d909960f445af809710be106443388630b4a0a4c3978737089216b4384827f09861b62149c2b3056a2144158884313b2132c04b841907c20f445af849310be219c43185a510ba15bc05f82cb05ae0be409d8435160e0ac415a87310e361c4437584f905261b6c1cf84c30c8e1c342f08ab108a21caa165c2b3056a2144158884313b20b2c16d440d88920b1a05fc2b3056a2144265809710be106443385a503f214ac05f840d091a1cc42228714881b1c0c22286fa817f0acc15a885109960f9c1f082b110860be4206813b017e113438d4493856a217c43388630b4a217415888430566214415582a7049216b437587370a561c6c486873109ee21844ec813a8923143c5598c1288330ad420c8826891f123c397870109221b52247c48f0d9a1234368448f8926123c37e44198a3e1064289406d8aaa01b435885270d65155636285270d8d144e1a2844f07960f54289847a899b0bcc26682c68a272724266c3691349132e1f0892e81ef03dc061449b860e11ea227c2b3103510de28f8419883a273200dc2b110960b8442682fb06f22114602856b126a1554358868300362e521cec2b11086086410d87e31009025e04b834486c71ad42db8848868b0ac44094097958e2e7c15a82b3174e0ca41968323122211ec22783e108c2118c2328b9b07aa1e341b1886305b60bdc17c890b10ba30143b6856b0e1e1ca439d86c50b021c6424d84370dbe1064508864b0d6218e404b806d06890d8e52882b5158e2e7c5d38323065211ec1ea83e30f8e0f841598b9b065a0bdc17c890b0eda23dc4998ac7173e2e9c191832908f60f5415a82f710ba0f841598b9b12221184231851310ce0f8c3e382f90eda23dc2c0856d065a242c292844f0562133426589bf10c216dc389872d0e3a1ccc21b83630caa0e722c0c2b50e521cec2c085b70e6e2184266894291ef0ad442e82e10ad223dc511825102ca201c10d8a44974f240c5638b9f05920bcc5b2cb2109c70ad4413449b856a06ec24d84e310c12b1e5b282b3158d2e9615982b1076221025b2c2b1056621045cf8ba507622d9448149c38646270a5d2c2b1056621045d1c45907620e322aac0cb0bfe15525cfc3ff07fa241c57082b1056a) (ReplayFast.packedGroup 6 0xb1600288ba856b112419942b387862dea158c005063e1ba2157c2e90b350a96002816d043a095c443860902b62a745c9429b8b7a2a645a68b1508ba16542df8a1e85270ba4441427f844e2e5a137c88b110e0b4c57f815a849b0c3c28084a884972a7c1068c008407080c15641b5800a188c0ae41af968a176452d418382420b6a0bec3db11fd04ce29183dd0b262962042c3e714ea04cc0428c0c82f72fa445485690ce905ce00283c30ba502f615d83db119a0c0445f8591017901f64b5817d0302002c1568161049601f20afc15b05ce12f2096c2ad02fe08da046c12d011904e600285f482430f2c5dc40f1800a28ba06fcb5d04de23c205fc2fd08f500161588005102502f62b0857d0acd00162718005113102ae0ce82a31429029e14a84f0812f1e740de87f680df148c47d406d880a0ffc54c4049890613ba00fc44115590016271844f000a0d14024801f01e20dc416282f5084a0e22024c44f068a0124266834500da0bdc037404987620d12002c345000a007c1628a98803f271c1a240058566029c1a2809708320014024806f08ee11cc1ba842f16a2007c018876a80930acc053841910b6025c42a87d700921e8c1a2837107fe255c036830d0ed62d4442b85a5017a0cac224878b0156060a05ec2b30832216c04b885510ae169423d85ab08ca0f6436381250f89029e1a280bf014e0dc417b806c814f01241a280a7017e2a241ed80050832025c037847706e62c0c4e78ad10b56123c3d287d90f920a6c05e40bf855e0d1416f8b53076210f422d8920814f0f7416f83dd05ba0b14216838880930ac415980df06d201240538841017e025c00282d707ba0cd41988993024102fe06f82b10566029c420834f00920da415780bf0c0e03c43278915066502fe15882b3014e0b7442040a780920ec402480a7120e255c1c640a781be04e41a980a7017e057a09cc1390092037c1b4835508c2116c5a94139814e037c1b482f700de267a053c0df06d201b402480a706a604e40af84750c9e2814024415f8092037c4618b528273110c45340a781be0da4036804907620da41c4845b118619441aa4049856a012415988510562210c06f836900de0b72024c2b501be0acc428835110c20ac44218369063a0bd417c82f717721db442e83290656112c42f85090f1a13dc35d804902d2029a024c4f705c20d64256888d00921ab206fc0df09c503c621e84430711037e15882af05662b9442080df15320b64447890a81bf2b942918a6b012e0cc41b883cc803f0acc20c885b000a215442b85ab0b4a1acc381801f0dad032e26883390b6102fe1848980817b0494363406d80de0ffc0368319056a0acc428851b05660b144ab82b510a2106404b83af16a22c1405f406d80de0b141ff89a705ae01b41ea83dd017a11ea036c06f058a269c17080050832025c15a806d099611243b6885d10ce217c05386d704fe1dda053c17302e21fc4457880680db029c03782d7058a001420c8097056a0cdc4a7885d10ce217c432844900da0a4c15284830196093456840cb856a24ec0d7886280db12444f3806c814f01bc16b82c5134e0ffc20c8097056a0cac3b6885d10ca032c23d8b7f08c61f1c47b80a70a12236c55a82a90b6224ea053c097055e0a4c1f084ea80df241c1fe844308f601bc5b280a681970ad4432809710be1064433885d0b56218c56881ae814f0ad41598851139e0f5c1da406f8f5a167448382b505662342036c2b50fe2217c42e88070f1a05bc0d081b50d95006e0ef869a800b0d14053800507960ffc1654005814e00141d4890700360014053806f075201b416b80bd014e249c002406f814e0014237806d0a360fc2002c06f12d60012037c06f012e2c4a054cbb9134a11ea036c0a7056601b200dc0a7056600bc00d806d87ba206a017c3ff07fa241a00dc005003600bc053806d07522c8423d83d707a101b64d3844e805f0c1c04f802e8037006c05382b31036093c20183dd01e20ec44d3401b849e100c06e8005014e106415883c115c2213c1ee83db0f8203c4426802b11b221241ce8b2f0bfe032a002c0a702d2025c15883c1003601b457088470f120f2c1ee83db0f82213400280dd049e03c41ce80cb0bee17ec304861712c2282c3f781791009001600d80a912e6029c0368ae107aa0f2c054847b05620f6c42683dd0f82006c3c48097066a1e8420c884f02720b5c1ce80050b72037c017876881bf10d415882b5012a1a7c35386a501be0d942f083ad0c8e0e7c355400580da0ac40538ae107b621341ee87c100361e243d08097108e05a400283c10eae155c402868b0d0617b430489610fde05e40bd81770ed221142488a7d012a1ab4358848d004904e6054806d0562029c57083db109a006c3c487a10832213c04b88470272171c424850b06c616dc399809509ee1da45758844827301b405483cd0782025c20c806d014e2b841ea83db05620f743e0815f0b6a21343d0801b093a0e74278813912521b0435186ec82bf2b84158884d02d21d5c40282db093a0e74333829d02be1bd2054c06d0562029c57083db109a0f743e0801b0f12025c19a87a10832213c423835f07be1da405480950d3e1a9c06f832106c613741a386a9068616e422a86b5169e1a821a1c2b306850d8e158884d0832213c2e3836287bf2b8417e83cd06de)))) (q (q (q (ReplayFast.packedGroup 6 0xc3c05289f08223147c40d841f09820f041ed87b70a4e20c2027c04f0f39014658b834d00a211ec09d8b84809f209c088804f0d1211b202ac937061a01520e8c2e106890446027844f08da0b3c0ab81d503a20444007882d10621d74253833702d205bc0a0882906c615a2253c3c1078a03ec3db4111801e1d7400983c30f020adc2a482cf02ae20b408884330f6e0864190803288bb16fc28c84b70b42166421f85b2889f013c22e844f0d6e013c2278a4f002e2042236c0171025117602780170026003c227846d02ae206c3ae88130f020be446f830708ba2c5a236c4b70a4222b442087890ed20c8446f84c10606117602880b0889f113c22e86c3105220b40b784ca88bb113c00780131036150c3ae878105f229c2227c00f002e206c3ae85df10250b4e290851a84db05bc30786190a760522027c04f104d093619082fc809f1e74136803d0936013c414422f896a15b2027c22f009e148401e827d0bd6115c322863708da1864415824d105e19bc5de88ad1026159c5ce82d30eb9093601e85750a4200f413e85eb08ae18dc236861902ae12ac36188ad102614fc2b381690eba113c41885710b7e2a0c253824d1542158c48b8bad09e5113e2b082d386421eda117c4b50a42115c32280f3089e20bc16988ad10261a5c5ce83c10f6e1b8c55f822e809f1624290803d04e220ac3c081a108ba07e448f82190a6e2ef44568813063e013a2c4c4b50a4200f413e85eb08ae18bc322863708da1864079844f105e22b4409853f0ace295c5ce81690eba0b844c887b685a720bc22b86450c6e20c41e18a0d05a61a5c1a082e110260c64416444f96ea0e445ee844f1061126e0fe849a84db09b4413458395d613043918461014a0d6a24dc61909350c8629080e7062e0c845ab426d8f3a1604136803d0b76186424d882884db206c4e8826c88c7239c418426d807a09b43208271112a204c23189e1105d118e41582b9007a246c2318bbc8a8700f44148543102516061f0881a8afb2dd444284b51632169c47a825b0fd115be5678270879b19fc1e688b282bf05bc0af8a4314bd15b610384ff17c903de1c8837d01ed138600b8b82833313840cc453b83f214ec44443f184320fc22a2c16f12c1126e0b7849b11110ce619c8bdc8937151424d4569868206f43a444358c32056c10c891f03f210d22b3c01702da2e1c17489308ac30f2429345558a6e20ea2a2c1f90a75150e0b7853f802e14fa17ecb29041a25145398c1d04c2091417e454182de14fe2dd849b0c3207e40ad853b8432247a233c03d08cd14de01e81b48a5b005c40a452b801e05b42568a328a53005c009877c8a4f086c232451b8b4e2dd459188928a2b0f0c30e451389f61352288c13d07c62ed2287c9991371142e00983e88a130c7445a44e7837e26c224ec18515460c0c57584e70949048646c8bbf093a175a06fc521045a037a050c3d5079611ec09081bf014229da283c33b05c205ea280c2e9167913e62c681ee89ef06145f544e991ca087217dc47b05f6060a271c3bd0fda03fa266c61104d5132e0de81388987086416243cd84320f32254c3c1095112f644a8256895b07f430c44a984621592002c0050b9d009e0028026894700143e8449b800a17f2249c0050cb5124600285d2891f001434a41ed800a07b2246c0050f61000e002800281f3001407c447f800a1622239c0050b05119e00285dc88cb00142964463800a14a21dcc00507711176002847e87ef00141fb4367800a0d9a143c005050d0a0e002828288ab00144d1427d800a09f2138c00504e109b6002826c84d700141354269800a09a212bc00504ad08fe002823e8473001411c421d800a08720fec00503f9001e0028006809b00140264079800a01e2227c5190ae2169c4a9854104c208021ffc20d128a163c57e43f596ea17c41c8888287d300141fa403380162bcc49e803307fe0fa21ecc00b0067065401943b784aa07ba18cc90717d22f541db89c480672bcc49e846500650b1e22785230762231454c8aa7079e0f64217847714d6110416386910631113e2918899076223145358a9907aa10ba226c16917c1110e15b8a3c886b001430043d1800a09ac308816d001e0f44216ca430291109626689da88330adc470426f8d0a09ba207ca6d156e2cc2206c1bb123a0b84319440581ba2d621f8c1f916c509be507826e8307060c16e4201896a2dd410082070a76141c5f284a3034e23a21f3c21b05890f960b782c487c30ae41efc52111c10f5e1cc814a87a305b416243cd83f22dda1abc46706ad0ed61c88b74875f069454a8154875314f42598a96859b085c45e83bd05990e7e06b81690c2904de00580e7127a00fc4ae80d307ca04da1cec3c3163d071e47981c6871306141818bd4829f2f540a78b4086cb081c50b4363926e0c344fc84a486bf085c528802b12450d660fc8c1c869f0f9c27440359292269c15b803500150d1654789ee860f0be4183405580aa27c21a1c3c305de2a3c4c74339932e27ba19bc341037a1bfa19ac0050cba2b9a139c2b7041a25141de80c304e623e4481432b8372039c49e831707820ab44c4819105c22642190c0a3032200b20cac9f1032a2642183c9f113220c1c0cac1e504860652183c8df127a2bcc1f180328603295c56b8a0085fb039c11b42d78ad209ba165c2a711a5) (ReplayFast.packedGroup 6 0xf54047424d904e206c09987b683db2dd441740fb80b60574027408581f6004c04282bd0526013a0aec88f0f0903ee0f68085810a03ec236815d04da18d45d0881281f7013c1a680f382ba013c24d80f301f50216042815d009e093417d80130076150217dcb010fa503ee3e9867f07e222ca042c08505f605743db816f0a42016c02780fb002e003c3c48769111e02640738a5d062e00b41708b5707e60cec1b582d1127a18dc10c869c81f70b3c02d80fb062a204c02d8157032e05bc02782e70d9e223c3c040fb902609b4316863502de0b9c4ca89df0d262a9416883c1063a0cec0fe803701f6013c3c7887d0132018c27e889b07ea26ba17dc15d10261edc009826d05f62dcc2bb87d285f7004c136862d0c6a05bc1738abb13be2a9443983f510f9021602d804f02ae0214009800f05f60cac5f882b7061e0c1c3a6432b85f60adc0428013009e0bf6447877e85f70d8c042c08503db016c46b8037016d057602d8828810b204c042816d009e0f343e9853f01e700ec1a24085809e03cc042804316e6237c3e240858eba206c46f80850f6d03ce02780f3019a1f4a079c04f068a03cc023805b0f6e07b4316815c83db1d7417d800903d90bee023805b02ae0bf41ec82e114ae20ba0aec60f10521d74594894101ce0d6202dc04f02ba281402d42d787aa0bea14fcbc515d60c0c14f415d82ba013c580805a82bb057416b4321857224aa16bc75d079a016a13ec21915f1057602d804f0cfe083406688b3043207e4413881302ba20bc1e28b9d0a660b5c31e40cd808607b202dc0cd00b6013c13e851f0852013c066805b04fa0aec447852884fb004c29682b7111e1e0a066c0cd161a0eaa066c0cd1025066601d8780819b0eac56d80cc82bf18d4316815f12ed057619587b6819b03943ae8321075603340ae84dd07ad033615d804f111e09f42fc80070c5e18dc0fe868b0c32039428f857f096a28f44738349033221dc43c839b019a0cac3e541998c3220c45a1832b0f6e06644d04349800e18bc2be8b750692108c1d283850a0a0e1a1d5c05b104d0d2625a8b750b4e0e4420484d2853f0d2428f818307b6276c20e83ab088a0a7c287899a853f165c14f859e86430ec402d804f0eba209c40d852107c205b44ee882b0f6e23ec1ed88310436051c0d0832087631f4c1d8804e87af1b0c5d943b19026206c1f08bc517e21b0c1d3c7810b0a09aa1b1c04f069b005c4088bf10a510d16190881a8673001c5d5433787860f143e1432b8a42039c18b8b5703220274016405b809e016c192c013002e0a4a187c88f0ee50a4e409824d92d61e0202dc7d3009e093402d8813056e274440d89c1056e267400383e911161914149405b8f6e055c187881b078a0c9401b803b0f02016c41783990df219ec4c485d50eba0c74170833b0016026444e80611326297444d81d70166307a02dcb2914e6251410c82610c361d7404c862903761034319849908d6016a192c157000e10e4072853f0c8a0b843ae8169173a264c4178afb05f90c3e1f0882b061e20bc1cc854f06432fc43c0430f8a4229cc4a28a2d04c2163c1ff8bff046d09363e9824d009d0ace1e0814585c20512126c24d10260adc46b89d1006e206c57486370c8a09ac149c3390956118a126c5210526206c126882f07320acc4188b3b184608c40fc832b14c21d72159c39907860acc1bf875d00760c843c0424d82ae29cc10c823110620f0c30d824d0eb90a4e15c83e1069e0a4c25586c31236228446c882f07820b845fd4293857214840ab823907a21bc43ae882f111e0bf2145c2b7036b27041f4415d919220b20a2c99113e624f2027c1b50026005c02787d3028a1e6c15b89150ee1051602787d30cfe22cc10c81f9036a05740b7815b0c2618240a2819f00260a2c4848780851719fc45982410a42003c00b85290eb601045948113058614e405182ac82bb013c3e981b50026005c0ae881712121e120aec1b50526013c3e988b30432003c009828b056e233c361815d056e233c3b18787126e26ac33c8325084e04ea149c1b5096a013c3e98521115a0a2e13288b3001e005c294875b0cf20c84039842712f106d60da804f0fa622cc10c867f03f22d8c414415d892605720dac04f0fa6042c0da879c840324a40a741b5836a209c02787d31166086403882650cfe0a2c10c81f915020802038c3c500e1080629084b7115a204c0fc87b70dee08a4100882b128a0f5c417428b843220b421983c507861edc37b8830836b1e740da882d0497293c40d42018402053a0dac04f0fa622cc10c81b5006e07b646f881a817b09b431a80bc82d70ba400780070bb618bc0afc3c10c4a0a4a072c00f02da07f421a40cd9416086c1e4889102d6155c06680e50bce0a2a088c2e103d902f60af8a091329013e027879c814b12b4505404f809e029401e875d119214ac41640a5817a029400b804f01f3147c2148812814b013c052803d016f126c41440a596520b3c07980a50496147c15d87b70222158451e883108ba02dc12a841101f104463db8b99105902f605e8111009e11b40bec3b10849044605e8017009e2b9440840bd82220c3c02780f311aa00f428f849b066e0d140be80bc868b1eec41e821b149e155219bc3dd18190c3e088803d0936207a088c111009d029621b851f0576002c1d38045071e)) (q (ReplayFast.packedGroup 6 0x2994565827e85bb010c46b881285b3010c48a8113090e14e45328acb043e0ab40df83470135045655582270bae1c843f2812d040a04540e48b7d11a50ad60218a4d011622340b1427b84f62b72158c09900590a7e0b281670ebe06740e282a715a62ae214dc9ad09d109ee113821f049b27541b24235834a135a079c10f124a0422058c2f7133e1674058846101e6286210dc2df0dde305a101c22d015625b20edca9103ce143206bcac307a6089406b41af85460aac110817d840e28fa0b8c34103f5057611a839f171104ce11687e501ce05f449e87fd0e1502fe0cf80be823b0814469411786822832082c1710685033e1d1864c807700ec20b8514817f0c741fb40bd85de176a013c0dd004d02b627d820300ed029e4ff8120811f02fc037c08f00dd029607389f105b60dbc510407f85f2007c58b82db08c202c423c807e811f13045b7855d09ed021e08b80c280ff100c23a80ac805f0be400f82b905ba0b6c230802f00160fb4043807f02ce033c34c408587320ce2040c03f087a11045d84079918e0112037c01f09820c0c575808508022dbc0c28aa3019e160c040401f826627a4572801f106101b6170829a803f28c408e8523017a01bc1a6807917e2007c45083c102ae293c40988d900da0c6c1bb8351014e0f5416b87e116d20414047825f0b9213ac25583d0811f01b418d847707aa0de403c842f011e117c1c6803701220e4405281bb035e1eea082c7530ec22d243b2401f817a007c03c806f057204142de82fd1256016c2174105878201bc3f0804f020901be037811d817a01e429188fb02ba007e29183ad003e2732072c11d0219028641984731059023e03c83cb011d01be3f080bd102602840378079069a1fdc414882f05fe12fc43a825680df03941e0806e81cb01e43ac87e305fe086413d40a19026042c3e9807901ca028417f87f6814301e41d384ab0fee01bc3f18437014207aa072cbf100f102f605e80e5098201e414f83c1178a041641987b7105a086c23940e5817a204c3f0837b059e20a41268079009e005c0ab852303b607e40f98b4b051a08dc1538a0504cd02f605e87f700f202fe5f88bd8817b02f43fb852300f201bc3f189ff0dca143405f83d5043e089c23b80e4817b1fdc2918079057201bc3f186e505fe02fc10f822708ee02f415684b9083a041214dc26b0bc6086c505844d09d1060e4528a9309a902fe47d83d5079601e405f818284070ad426a4079946201e20dec8dd040502de15882de80f32b943f0879d037a02dc03c8a4f0a460ae451e8813002e0a6c33b82b90472245400187808537005c09987d305b20a6c3db42d9802e1f4c16c82b90a4628f440583b907990b6609987cf101e0a6e1dc85270c5e0f0416c40b780f2148c532806f04320f041bd82cf1026005c1268465016e1f4a143c86f092221fa03cc1330fc201e40dec9e9106101e60de80790216148c14387a70f261e643d5821b096211cc1b183d1078213043a84287853620b429182f30f660a1c3e742f390660e943fb429b90921f041ee8804837b06f435f8830837b01e4416806f0a46299410c83c108e6042c41940798fc21f4c1ec83ab00f21e9c17987a10f520e1c1ed87ab05b212c425e407987e2005c3e982cf00f21f2c3e6893f070a1ecc14d82d904322f3a03cc017007a0ee431783f305b20f6c43c880d0a5606f4233876f00f2183443642d98a460b621f8c9e910990eae1ec83f10f4e1e841c383ab0f550fc61ec83f1002e0fcc1fa4287945206f45c783d1050e05bc3aa833b15d61f221fac03d10ea0fa21f9c04f0fed0fc642487c1100a013c1eec3a5109d0f663ce806f0a46299410c83c11026005c23287b687af013c41943cd895e09aa1d8c1bd096204e21d5c017057212c40da43a5843612321cdc3b904d50e2601e879c870f1e640278794870b1ebc02787b281571d7c055816485e71e8400b8794814f148c0fb8b270abe029a00ec2f300390ac658e82b115810db6008800d0ef903860a980e102a9082e27d820a86d7054c618815486c7086c3cf82c485b31cd416c435f8cee0fa21adca6307d109ee3b184730ecd07ae10f8227060e0ab413d81ea868f077c0b1420392fa080a03ac2ad038201d205bc52314ca087c113806f07aa0f2c0998acb055a17340e0834700ea02da1acc1f5140607da1a6c3b311fe0f2c2918a73041a2f2216cca9917760b621a4c965046d0d16170898c8633243c0aa42b188e20d6a0c4c189050904de11a8136802b0054158412d848604b215fca510631011e02382be8657076432b428580820a1218bc24f0e2d02f623780bc861f14a43ba40cb8892032a183c8f30c910bf622c87e685f70d7c22942d78e961d3a149c1d9117109b628e8c22809f04fc027425184a215ea0bec22d15a905761e582d681f725bc14340f386da1672072c0e514d602f426d40e594f2069c0d881d700e902f621f8c35071902de23d811714d102161c4849c80b71f84027c04f010a016c00b801305762c34136405b810a042c3e9804f016e016c24d803b0525016e042805b057603ea02dc08502161f4c01d852100b6205c0728a8d0ec102de07980850576016c02780bd02ba021408587d300b600ec05b40f3810a0aec02780f300260bf45f8817d0a5109b6447877c817b147c00b80bc810b0214413408f97ae) (ReplayFast.packedGroup 6 0x1eda047c053011e0f1c43a80a10a9a08641cc80b794e620ba047c053011e160429083c7028212ac40d8a65043202dc0e3817f02c6077414d40b7878e15242bc89ed17020b8431d8399105d023e1e380c50a92014c00b82bd028212ac40d80b7011e034410c84650fa609945d98037021e104415a41418a4228b440d4133878a0dfc32f85db03f60e541c982e3067e106a098c99d0d0a197c1e38bd307d104b60ce84e080a7014c40940d790921884427407f845a30844dd80d680a701fc0a088270f3a04b4496805313860b3c0988a71065a0b84185831107221f7409987b68263004c3c040538fca0b3c096805309ba24b400982b70262067433b8133122a1f4c1398239043a0bfc31a86430d0a2bbc440886f02e621fa098c2b7030a233c33b40538fca014c43882fc80a704b416781d500260adc0a186c30266002c594891511e60fbc3e98131030208e417f863500a6049416941438d8606120a0c82700fe050c10084430a3a0adc0a0883084031a2415b8677036905060a0800a83a718dc346827e836326cc13d40d79366035c15641438fca01fc3ce8143056e0f7c43a82fc82e305c441641438f3a1b0c17e4141806e0a1a03fc07f1035014e39f87470282050c3a0874500a607fc475873d0e85067629088f314ca087c145407f90261bcc03f812d801e1d7203fc79d00fe206a08ecc0903620a9c08e407f8fca01fa07dc201081d01fe413807f13a2204a06bc2590d9101fe0e9807f10260ae407d89d90f6e25b411681c102ca1bcc0ce80d715862b4c55e816681f704b41018831105220bc1e388d7006e267432f80fb06fd080e59a835e83a701fc409887507d204b601e87d3121207aa058c20312da08b45b081d3015e2bca03fc24b00fe204c40d80df0fca02c203fc8131036148420c87e50d86037c1cd87d3121201fc09642eb8c5e18dc4ad41738786227c2d78173141a28e417682eb072e0cfc34742fd847218d44168831022e209a0c2c39d0f1d03ce5b781851682091c5ea89b3154604d417e8b890ab60024454808915c6116c07942ff878a0f0c3e642fd947a06145b781350ab22d020d0c82f034220c216ec831128e20ba165c32d0e72240a140c4fb096601dc26a8a9515260a0416542d38f96045c3e6427f8786283428389ee83d700e43c041d7906200e414341a1949220a2053c039014d059e3fd898a826b06140a78b6e81f70e441be8345120d02ae05181d70585029e04a856e811f02ac0b34085807a021203ec01f1035011e0938106805f03ec03e83e110561f84017807d014e1b0c4098047011e2fc441484810f01011e03e80a7105a1b0c01783670ce62254304881300fa2fc43c08481063e06844b080471052131c0b48724805f1f9403e80a713a21f844b5802f02590396210826301c904b6361826b0c2220ac3c088290d7a1d7203ec82710361f8407d852111e61f9403e81c91556175c06f81eb08860b74096827f026a20fc41e87bf130e20620f5c07d0fc203ec16984b7039225d43f28831026b16d42eb8169155608641e185570d06182409a81f90d12187c40941358b6a2aac10c81c90bae0c1c09a81e501220cec0f542d381f6096c03e428b965201d213fc4b709da259c235412d81be12dc2eb8aab0fca23cc27384fb025a0c1c2d4827709a9096e2eb8aab01be1f944798b29025907ae1e18557137a1a2a03ec7e5106203ec14587e105fe0c941e182d3096a07ac13f87d300fa20b441487b7105e15ac0f3881312d606640fd81fd09be1a2c2a941e7873218c203ec3c3096a07ac3f288f30a4208e413486350cd220a441781e70922263c1ac881304321d7412d82b700fa247a13fc4b503d619fc0fc827f05f90bfe06f80fa85fb20a44aa875c85171f9441880fb0fc21b0c17e83250b5e20bc1cc828b10250bf611c86430c6a0f0c4798525038e06fc27388b105fa005c44f82d50b5e0e0c1b083f908a20e8217ec2570c1208e431a83c305fa1f4c414898f0eba0fa4314819885fb19fc0fc85f283d71f9429084e703d62992169c7e5038e139c16942dd896e071c2d384ff0fd50a7e266861e83db0e441cc81ec850f0f0c1bf89970bb50a0e5b7882883cf0f0c2d7858b076a20ba07dc82701f6079c14180a70fa621d441984170fca0ad420b822d14e6152c417428383ce03ec14181c91556175c5be87d3045a089c3f082871036066400b8833082e19843db4287807e18a419582ad040a291a141c7e501f6079c43a88330fa6105c14188750fca086a141c82510420a0c2a58255128a208a0f3c0fb03ce204c3f28273005e274414f822d050e1f4c20b80a710ea0ad63db853110610a1e10c89d1014e21d444087cf078e0a1a0f3c7e501f610c43f087d303ce2aac11683ef056a1f54408822d0fca0cdc38f888f045a066418786610f810ad6555822d0fca235c4b580371066105c15a88250f6a1dfc009865e856b105c3c087b7002619820f3c81310ea1f9446b896b006e079c40d821b93ae20c20f3c8750a161e4208ac23301b503ee41387e504fe1c8416c811504360cec05388330f6e20c41e3882d01f6028208ac8270fc20b7440d82d904fe1c843f282fd0392175c15a8169169e04545c681e709e213b419d84ab09661abc5aa86090f7a28ac0d0877285fb1f9443a87b705e71d74280883084ff010c00584870dca))) (q (q (ReplayFast.packedGroup 6 0xf400084e30fc201ec15b81570cd620bc4138829106205bc5ed87b7021e206c082875d006607440ca4049976e2e2c054403d800204d403d806d08e2138c3f082b702ae01542558875104e13ec165866b023a00f402489bf0f0203ec418881b0f3a0144170830d0026074c23f84690eba17bc3db840501b1015641380010fc2138c02a82b70f02004c11c89c10b7501560008a7105ee206c41387ed072229c417082cb056e20b410e826911161904168809106821f4c495879c80a313ec259807c80930adc33582be807b012407c4001800204fc05f882a800320ac41380010cee00f413585e304ae196430487e1056e20a40b78961106620bc3c088890432014420b89150fa501462d2848f01ae09540fc81f713fa1474418400180021f840288055061a24dc4d5894f077601b41ba89f10cee023a048cadf1065015633b875d10560cd43c040518cee00040288055011f209c40d80cb0f6d015615b80550015014615b888f0fc219dc00082570c1209ac40d875d10661e740b6800f12e20f4422b83b10292067c28e87d3105a07e4089868705860a1452a80bb062607941298aa0807b0ef407f8bf904e500064e887e1000219dc12b8609105620a42a2878080032fc43f089d10cee055c10e8001110e237c028882d1052025c52540018fc22da412b82c50272182410c803d011e00040a481f901ea04b2047c7e1047211543ae403d97e2055c01e80971059014617c89d900a20b6a03cc09100f2023c071820902a605a406d80e10f7220d441b867d1071038604780790122038c104815302d2036c41788290f6e20c41e2862a81b71ed4411881f103a2f6c4124091904e0ea40c7881b00f604d403680a3011e0adc04884ab10ea1e043ae8a3d09f6003407183af03ae04bc3ce409180f201ec0c780a30752082448c815511a605a40d581a50246097c072407980f20ea40ab82b70412055404880f301c208840748c15017603f406940918412062c00587df034a08a412f81ee80f304d40c780a3075201ec10489190266055461b81a5045207bc147829100f202444a680da80f301e446b413586461de2099c0a3041202940aa81ef04520692047c3bd117a29442298939042e0b34268808e825f120c0e585c509d903460068286806b00d44e8812f01a104c60cc87d2825f138c071820902a605a44178827106220a45ed87b6825b1edc1f38830824b07ac3ce411d841613ec3fd85c1128500d646b8035105601ec1d4810f10ea00dc1f4875d001a1e02087c9d904ea059a07cc07b056e0b2c33582bf060a0c341848281023a11ec0e1835314d9012603d82b7096619ac51e84fb057e0c14186830908f626fc1a9812f0092036c0c9814e81e7054c18b80e0819708740658268814b082412f80a481cb130c0f740d182ae274407240cb8c82222c43d40bf81a2032c3f080f305f602fa00dc187041205541b5801b036e02ec0f782a101ce0d22065c7e1019612ec0ab80e58de60392079c15709761f8406580e5841205540a980e103be090c12782a3054e06dc0f78bf304cd032e3f080d10976274406580bf897619dc41888331036209c41783c3136e0b8410482c9017e055206bc2c5091e08641db40d181c61f82065c3bd14a2114c49c8217093e032c2a340c983120542062c2a701c9029e00680a6816300fc5d840a59226028e0c689e2805f00bc01c408f8816094203eca6d14de274c59b818280f70ca41dd890280eb12bc00a406d8276232c23d4053879201b459e403d93b2144201cc7e10f3a00e435f8039165a1edc01c8ae500fa014c01e80390a4601ec409807505e501f6029803d0072148c08580a280eb1f8c113821f159601d201ec08f00a600e43e9803d014a01f45d9881280fb029411c84a300fa1d72052c52301470aec51e8676811f00e40298b2d00f61f4c04787b68143148c5ad408f811e0f24418408f811e00f4291812d1026115c232816b05d60864141875c811f148c36940538072014c59687b680ff2b94409407d925a0b1a029c0390d7e20c403d83c9007201f400b80530792042c3e9803d02e101f603d83c900fa035c572803880fb03e401c407b80fa00e2037c0a3058500e641380390f39014e4198621105900e601c87e5106100e603d806f0786014c00b808f106618fc3e980390f6e08b46108b3f02fa20bc2cd82e700fe20a201cc3c30a92028401c8781014a149437c81e70b161d7441481350ced02961e182cf105e02941fd81b110510296255867715ba089c10f824d034e070427f84d709de13b41938356814320cc4c18131105e086456e408f80f601bc02980170afe037c3db808f007a1f4c132867f03f2251441783990df2079c0a5875d105203cc415408f87861984331899d087204cc20a8413067a17e417282e9024a032203dc06f07861524029882d05fa0d0443a86c303da28ea037c81b00a601bc03d808f0f6e08b46108b3f02fa20bc050822d18422cfc0be882f073205940b482b9002e01fc48a882916ce0c043ae82e10149028600b80850fa5023e40d801714c60ae44c18203105d01ee125806f811e01ec037881a80f7014c03d80b10f6d01ee40d8017057201ec43a835a80f7005c2908a6504320f1c41481b500f61b0c5e8882e811f023c02980a110ea1edc116896d02ca28540b48b6b03de07e414f40a181be) (ReplayFast.packedGroup 6 0x28f40d58962804b25f461082ad044a0092023c36d002500966108a7f02c9008e01187e100ca004c0b68047033e25c4305888702b206ec2f5888b0c22183c0078069003212ac0fe803700f202343ce806b004a0b8453888130ace206c15c801f1482209c5e5882e811b0194009816d008e067c4b8860b110e05640dd888b001e051c10c804f10ea049c4af808d103501e60928043017607844c24065804601943fb4047808e21d44b483f300461f82023c0230fc201e4027804680f3004c007802300ca01a43fb816d00f2025415c801f069e2cd44138831105e0284414806d05e20c02050c4ab014628b204ac02300f2004c03287f702da01a4255881b012a209c0508077063a028c456881305d2241427281f90be22c9406b40a380d201dc2558513089213ec28e851701f62a5427c40a19036004c41480a10a3a145c4188105105d0286009881b10520bbc0b68069003212ac22180a309110256050806880f3008c03287f700d201e40fc8321012a02844134095967620c401180650fee206c036807d8786004c157861b150a20ba03cc043024e004c0b6800f16ee22dc0a482190376182c046888b12be206a032c7210071011e03489690a4219fc085807d16e61fe4117841900d2004c3f988010ffe0abc1f087f48047035403c806900ca011c0d681a5046604a406980dd143605940b48022808f035404a8079008e02cc0ba81508167098c15682330252034c08380b302a9011e04a80690026006425582a9018a16a412e84d509b20dcc0058155056e09e4023833280cb035403c806910ea0146610897d00a1011e023806481ab006c3fb409580361fdc03c8069115e025411980ec8193004c177800701a90256457807900d20254069812901d9025606e88af02d20104021802380261e043ce800d012a008c2f5847c80f301e400d89e302d205dc1248243031a093c401879700d2231c00d80130ef6202446b80c9100903061208c1881770d7411e89848153148c0af80a8816f27ac01740698026006433b86c3016e01a43ce85d70242072440d80bb005e1f8408581f101be003c41887b7079203045c68829065600dc05e40c18cee02dc361806904b61e7205dc0b701761b0a05bc0b70fed01a63618069007202ee07c8676816f00d433b409780020c3a009c0e9006a004c33b80a110e9004e009882680f70c74340401381fe03a400d88750eba19dc3f080170026206c15c8b35155e20ba009c0971062129c00d87e1002620a41738be3131200ae10c80b6802720c433b8875095613ec015898905c212945f4819100f608642ad801280f709b428e81f701ea06e4149807b055900ae43a867709f620c441782dd099200ac5954097812e20bc1e1854900361f8433b887502ae29cc4a280bb04320a3411b8be30486091c5a08828817729cc11480ba812f21d433b83990a6a025c41440bb81ce0f0c43a801b0fc219dc15e84ab041a28fc4a281af018202ec10c8391124a30ac5f18b4709fe135441482e1080e128207fc06d01d103e647981bc81e7259411981a481db29fc0d2897e81d31fdc074875c81d7289401740e98956289401780e58576180a070c8dd034a0552067c51f019e0e2a06dc211034a05440aa821514fd036601787da81af144c549807681ab19c424a40c985e2029a048c0bf0122206c00080c38a3a15244098017043a08e41e88093110e18b4321875d105203242928571018608e4321851d159a0a2425487b6819320bc2c58b9d14ae0f040a287b681870e4410681a0812302fc00088271026005c15d81b480570644015809081272d543048092817f006c3f040ad896602b205aca550186047c13340a98c32183c0b68af5172502964a2820d0cca0ecc4a58101018501be03781ff01da2fca051c01b02ae065c18a86ce813f005c173816f1282125c16081f91671025e1e18bdd168e28ec31e82e106761a140bd409382de10b41f2406f9596044c29c82ad034e01ba040c4310102017c2154091841a307c05d408f88f6027c1a5408d86a2024a02fc04101320d4c046403f807e017a03ec261045223c202ac4170fa5012612f81f6803728c400d402d82a22aa44a8802c807b083c18b8152803702d4036820901c6054c0aa816900fa209c000801b0412231c50e8677105e20c4415839907ce16945aa82390f6e1964321852f15be15ac3e9882917ee029402a803d009101f650e883280f7170c5984075842606a40aa405594aa2fcc089803f014627dc0d1812b11a603ac1df843b0211006e413806d0412054c0b480e3143a20cc3c0882f10620e6403a882b00361edc2628a0a803720bc1cc80e310621e0450e88330412054c0b4800102ae006c3ae8aed105204cc3e9858515e1006e104815301c6015400d407992ca3054074810301a501ce0d1815080db000440940558316039c0aa88c7017603040d581a5183a111c1df83fd02520352028c1a50631012605181a301910006000804f0fc22874000403d825201ca01ac04f143a1f82019c0b90052019a000cae50001004e27585d109d900060098001097600d403c4013904e0004271803310ea00f413486410fc201ec414816f00a225ac0098b010fa602441c88907105e0444418401382de21d412b860900921e0440d80130196052456487b680a305bc43a826b0bc620b4519879c8067)) (q (ReplayFast.packedGroup 6 0xe0c1c0804b072220bc539820d128a0a3412a80b5026203da01cc02100d1003600f802f104e204c01c8a27018e20bc418800d0f6d008600f8021005d017e413801f803e017c00b807e80bf28c43f0400b801605e40a88aa902a603cc0b0805f0106030200fc2bb003e002a030ca7f00e5017e0df81c505590026004813680830a8c0204039928a29cc476802f05760294447803880a705340b288ab02c501061508297015d00ce50380530066044c020806500d2018c0fc81ff040a08343fb805f0a7201bc3f08813104e20bc156875d073201840b6850880c7014c0348063102501a600087f680cb24240298033022601043fb805f159614e43f0882b1026209c0278063002e20cc0fc81ff041a0ab4417806104760e6403d40618226010403040638082044c02f8539159607cc5f98245055a018c030c06103c21a1a031ca55072200cc18e80490fc1017e243891480a700cc16c8038800b00140294015800a005202ec00501e1014600282a4809b00141e8404b800a152a024c0050c4d011e002823e808b0014065403f800a09aa01ac51d04560122019c041022608240a98bf302aa093c0d1825f142607ba015c88f0013002400d802a8013002415d88268013002401587d30fc20ae440d804f0066001410d88328067001415b80c280130024015c2bb01d61fda004c0090fc200ac3ce848703e6001410c82bb056e121c15c88271026206c00b8071012608743db8829046220c41e1826e8057001400480350fc200ac243848505760adc15c81f900660cec3ce88271026206c41980170682024c5aa882d1052196427984ef14da140c415823b105e081c14c80488067001415d82b9104e206c357826b043a1edc2f1888b05aa0acc1684009800a00ac24282bb01d60adc15c80090132226c0458469025600cc155803f04ca03f4058809b063a0da40cf81df034e078c1aa8031066213b41708607010e2d3c0fc80910fe628dc06c403f806600ac0048099011604ac44d811305560adc004810d0162026c21e8369034e0cc2019c02b00120264045812b090e00cc0fa8b0f055a046413b803e806700ac0048099011604ac44d8469130a121c24282bb0572099412c80fd055a02c401f836903660d5419784cf09da03bc5a78a5d044615cc1f585648057121c24282bb01d60024015803305560a9c58781cd039e099402f8081008e06cc02280b102120cbc2678127011203bc27582b1053a017412180f4808b121c01582bb01d60aac0e681cf00be2c3c004811b0089011e243802b057603ac15581cd039e017c04c8b0f0012018c47e844b008b03f404780ef05620a4c60f4033890e00ac15d80eb0156073415682590232228c01f402b852a0122006c0051721001e0068006804f289401c4025800a0872011c0050b5d007e01b80068033001412b4013800a08e2008c8c70b9629c419681ad00661fb2007c00507f5001e1f48005800a12ac0728826800b0dec008800500f2004403480130032287410487f710ea30ec0a980e103362aaa002c06900260014007800d0fc208244638780800b0dec0038011000a251453988ed00f1001e0088069024a1fdc529802e800b0dec00880050f6e1fdc417802f000e2874104801f0d1a20cc61d83c70cbe161c51c8828803f038c4184011800202fc0098011003e204c0548827078a1be4015861a803f007c1eb80be803f004440d80bf00da12c441682b9002605b40348b35105e007c30786191726056c50581f9043203d4418401f817e01b400f88270026003c37840118f6e0016013800510ea00d43fb4005800a01440238011009a1e04414801302da008c00d8019004a0b5c098804505e21544025856e80a300140cf8011004e00940348013003212ac27d80770a2602b4619837114da29bc5ea8be903b22304480404d804e1fda002c027000a00f2023c027007b03543f04005804e008c0098011026200143fb401180260114008803c808b0094409403d80461f4c01e802700d21fdc3f0804f10ea011440d82b9003e2fc4413879d010a2cd44174045804e1fdc02788330026008c3e982e9008a209c54d882f008a209c01387f714f6083403e8830808b009c3fb80a9002500f606a802780d2008c01e804511ba27ac0098025102600442e580ed02d21f4c41482f1008e009c4ae404794360e22022c02f161200e201ec02300d2014443a802500d2008c0238131009a0dec017803d13d620a4032881b11be22bc0228a1b01d90196009802510260bc405e827107820f0c2f4815d10610146046803d00a101360348897104d0096034806506520c8c012806b104e01a40328025009a0cb415b80131666235c01b87811062034440d406b871e0f3c067402580021fdc046804d00d201941968023002612ac4f588751842009445780db054e05a41d784f502621e0440d8829001a0322026c001158a01a403283290646007c196831d00260bd423d83e30fee00bc45782df15b211a40358155033e1e04026879c80d701a4569811501d9019603588750002019404687f680cb000415b806900ca1fda046cb2d005d01ae15b88cf161a00040358079805e1fda035c01300d214f43c0800d004604c415b87f7104e2ccc418806b050e206a035c9eb05920b84034853d0f02004c25588af03b605a40bb80a7046a286c3ce4065804a) (q (ReplayFast.packedGroup 4 0xaf400680d48007000c3f04001803e209c4098011000a006c00387f7000a2374000881b0016003c03a8061008a009444587b7184220b43ce882b022e28d4177883100121d72005c0011036004c013875d11ae00dc2f28780800f0044002800110360adc034888f125604c43c0804500261edc2f2875d02f2039c005802c8003007c001800101aa28943ae80d511ae00dc003848b003a1e02008c8290022000c01e4005803e0012000c00101b1004600f80b68007007c09f802f0fee000402f80031025001601780688007007c09f802f0fee005c0108033007e006400987810c22225432980030f3a010c0088391073220bc106805111be206c002809f0341004600f8017027e00bc3fb8013004200cc3c080030f3a0174024801505c20c74415801110621474136803515960134156875d013a24ac018848503d2077c26b401180460332007c96b00210016014875d10360f0c007802510520084002826f04fa1eda014c029005625ac3ad40298036016c014881b10661e044098b0100761f4a014c01b012d007603a88af003a29fc09e804100520f8c08a402992d622bc562802904ea237c46e8a250072014c0238a6711c6019a023c0b900b2240a01cc15500ae234a010c03900421f4c3fb80d50fc2204c0278047002620cc302864300aa) (ReplayFast.packedGroup 0 0x30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18101 : (runProg 6 (evenMask 217) (s18101,get4 s18101 0) p18101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h85 h89 h101 h114 h115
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
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6461 u21 21) u37 37) u85 85) u101 101)
  have u80 := (R (R (R (R Z6462 u21 21) u37 37) u85 85) u101 101)
  have u64 := (R (R (R (R Z6463 u21 21) u37 37) u85 85) u101 101)
  have u128 := (R (R (R (R Z6464 u21 21) u37 37) u85 85) u101 101)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s18101 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7576 u21 21) u85 85),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u89 Z1337 89),(R u112 Z2274 112),Z3437⟩,⟨⟨Z336,(R (R Z7817 u37 37) u101 101),Z336,Z336⟩,(R u96 Z1561 96),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3848⟩,⟨Z654,Z1853,Z2872,Z4579⟩,⟨Z1023,(R (R Z2108 u9 9) u57 57),Z3108,(R (R (R (R Z6974 u21 21) u37 37) u85 85) u101 101)⟩⟩,⟨⟨⟨Z161,(R (R Z7656 u21 21) u85 85),Z161,Z161⟩,(R u89 Z1389 89),Z2331,Z3572⟩,⟨Z389,(R u96 Z1643 96),(R (R Z2675 u114 114) u115 115),Z3983⟩,⟨(R u74 Z715 74),Z1944,(R u113 (R u89 Z2937 89) 113),Z4681⟩,⟨Z1114,(R Z2162 u10 10),Z3157,(R (R Z7129 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7733 u37 37) u101 101),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1440 96),(R u112 Z2378 112),Z3703⟩,⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z1736 u50 50),Z2744,Z4207⟩,⟨Z895,Z1996,(R Z2994 u114 114),Z5216⟩,⟨Z1181,Z2189,Z3254,(R (R Z7354 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z7799 u37 37) u101 101),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u89 Z1505 89),(R u112 Z2432 112),Z3771⟩,⟨(R (R Z586 u10 10) u16 16),Z1818,Z2803,Z4415⟩,⟨(R (R Z984 u81 81) u115 115),(R u48 Z2035 48),(R Z3046 u115 115),(R (R Z6823 u21 21) u85 85)⟩,⟨(R u96 Z1241 96),Z2232,Z3327,(R (R (R (R Z7504 u21 21) u37 37) u85 85) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7606 u37 37) u101 101),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u89 (R u74 Z1341 74) 89),(R u112 Z2281 112),Z3488⟩,⟨Z346,(R u32 Z1579 32),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3855⟩,⟨(R Z666 u73 73),Z1858,(R Z2887 u128 128),Z4611⟩,⟨Z1028,(R Z2131 u73 73),(R Z3130 u57 57),(R (R Z6993 u37 37) u101 101)⟩⟩,⟨⟨⟨Z186,(R (R (R (R Z7661 u21 21) u37 37) u85 85) u101 101),Z186,Z186⟩,(R u89 Z1398 89),Z2340,Z3633⟩,⟨(R Z400 u80 80),(R u96 Z1649 96),(R Z2679 u115 115),Z4019⟩,⟨Z762,Z1967,Z2959,Z4699⟩,⟨Z1138,Z2167,Z3193,(R (R Z7150 u37 37) u101 101)⟩⟩,⟨⟨⟨Z261,(R (R Z7744 u37 37) u101 101),Z261,Z261⟩,(R u96 Z1450 96),(R u112 Z2388 112),Z3735⟩,⟨(R (R Z534 u3 3) u9 9),(R (R Z1761 u66 66) u114 114),(R Z2759 u50 50),Z4249⟩,⟨(R Z907 u50 50),Z2010,Z2999,Z5423⟩,⟨Z1193,Z2209,(R Z3260 u128 128),(R (R Z7371 u37 37) u101 101)⟩⟩,⟨⟨⟨Z300,(R (R Z7803 u37 37) u101 101),Z300,Z300⟩,(R u32 Z1523 32),(R u112 Z2436 112),Z3794⟩,⟨(R u74 Z594 74),Z1822,Z2827,Z4457⟩,⟨Z989,(R u112 Z2058 112),Z3052,(R (R Z6840 u37 37) u101 101)⟩,⟨(R u96 Z1247 96),Z2236,Z3351,(R (R Z7509 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7643 u21 21) u85 85),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1348,Z2295,Z3496⟩,⟨(R Z351 u67 67),(R u96 Z1601 96),Z2647,Z3868⟩,⟨Z671,Z1865,(R u113 Z2921 113),Z4643⟩,⟨Z1034,Z2136,Z3145,(R (R Z7015 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R (R (R Z7665 u21 21) u37 37) u85 85) u101 101),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u89 Z1402 89),(R Z2346 u101 101),Z3642⟩,⟨(R Z405 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 Z2692 49),Z4039⟩,⟨(R Z771 u80 80),(R Z1971 u101 101),(R (R Z2968 u50 50) u57 57),Z4715⟩,⟨(R Z1142 u85 85),(R u74 Z2171 74),(R Z3208 u128 128),(R (R Z7320 u21 21) u85 85)⟩⟩,⟨⟨⟨Z275,(R (R Z7769 u37 37) u101 101),Z275,Z275⟩,(R u96 Z1457 96),(R u48 Z2403 48),Z3759⟩,⟨Z557,(R (R Z1788 u3 3) u51 51),Z2780,Z4299⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z2022,Z3018,(R (R Z6740 u37 37) u101 101)⟩,⟨(R Z1197 u85 85),Z2223,Z3318,(R (R Z7411 u21 21) u85 85)⟩⟩,⟨⟨⟨Z314,(R (R Z7808 u37 37) u101 101),Z314,Z314⟩,(R u96 Z1547 96),(R u112 Z2473 112),Z3800⟩,⟨(R Z616 u80 80),Z1834,(R Z2838 u115 115),Z4501⟩,⟨Z999,(R u112 Z2067 112),Z3080,(R (R Z6889 u21 21) u85 85)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z2240,Z3372,(R (R Z7539 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7650 u21 21) u85 85),Z141,Z141⟩,Z1360,(R Z2316 u37 37),Z3505⟩,⟨Z380,(R u96 Z1605 96),Z2671,Z3881⟩,⟨Z705,Z1869,(R u113 Z2930 113),Z4663⟩,⟨Z1039,Z2144,Z3153,(R (R Z7099 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7671 u21 21) u85 85),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u32 Z1414 32),(R u48 Z2362 48),Z3684⟩,⟨(R u74 Z504 74),(R u113 (R u65 Z1701 65) 113),(R (R Z2731 u85 85) u101 101),Z4119⟩,⟨(R Z775 u80 80),(R Z1975 u101 101),Z2984,Z4725⟩,⟨(R Z1146 u85 85),Z2179,Z3223,(R (R Z7336 u21 21) u85 85)⟩⟩,⟨⟨⟨Z282,(R (R Z7774 u37 37) u101 101),Z282,Z282⟩,(R u89 Z1498 89),(R u112 Z2428 112),Z3764⟩,⟨(R Z563 u67 67),(R Z1812 u115 115),(R Z2785 u114 114),Z4359⟩,⟨(R (R Z959 u3 3) u51 51),(R Z2026 u101 101),Z3029,(R (R Z6806 u21 21) u85 85)⟩,⟨(R u96 Z1232 96),Z2228,Z3322,(R (R Z7462 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z7813 u37 37) u101 101),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1557 96),(R u112 Z2481 112),Z3823⟩,⟨(R Z644 u9 9),Z1848,Z2852,Z4541⟩,⟨Z1018,(R u112 Z2074 112),(R Z3101 u128 128),(R (R Z6959 u21 21) u85 85)⟩,⟨Z1307,(R u48 Z2253 48),Z3424,(R (R Z7571 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7577 u21 21) u85 85),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u89 Z1338 89),(R u112 Z2275 112),Z3439⟩,⟨Z340,Z1572,(R u113 Z2515 113),Z3850⟩,⟨Z658,Z1854,Z2873,Z4583⟩,⟨Z1024,(R (R Z2109 u9 9) u57 57),Z3109,(R (R Z6975 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z7657 u21 21) u85 85),(R Z162 u3 3),(R Z162 u3 3)⟩,(R u89 Z1390 89),Z2333,Z3595⟩,⟨Z391,(R u96 Z1644 96),(R (R Z2676 u114 114) u115 115),Z4003⟩,⟨(R Z721 u80 80),Z1962,(R u113 (R u89 Z2939 89) 113),Z4685⟩,⟨Z1133,Z2164,Z3158,(R (R Z7137 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7741 u37 37) u101 101),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1444 96),(R u112 Z2385 112),Z3704⟩,⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z1737 u50 50),Z2750,Z4241⟩,⟨Z897,(R Z1998 u37 37),(R Z2996 u114 114),Z5229⟩,⟨Z1184,Z2203,Z3255,Z7360⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z7800 u37 37) u101 101),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1508,(R u112 Z2433 112),Z3773⟩,⟨(R (R Z588 u10 10) u16 16),Z1819,Z2807,Z4421⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u48 Z2038 48),(R Z3047 u115 115),(R (R Z6825 u21 21) u85 85)⟩,⟨(R u96 Z1242 96),Z2233,Z3328,(R (R Z7505 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R Z7607 u37 37) u101 101),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,(R u89 Z1342 89),(R u112 Z2285 112),Z3489⟩,⟨(R Z347 u67 67),(R u32 Z1582 32),Z2628,Z3856⟩,⟨(R Z667 u73 73),Z1859,(R Z2890 u128 128),Z4613⟩,⟨Z1029,(R Z2133 u73 73),(R Z3131 u57 57),(R (R Z7001 u37 37) u101 101)⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z7662 u21 21) u37 37) u85 85) u101 101),Z187,Z187⟩,(R u89 Z1399 89),(R Z2342 u101 101),Z3637⟩,⟨(R Z401 u80 80),(R u96 Z1652 96),Z2681,Z4023⟩,⟨Z764,Z1968,Z2962,Z4703⟩,⟨Z1139,Z2168,(R Z3205 u128 128),(R (R Z7151 u37 37) u101 101)⟩⟩,⟨⟨⟨Z263,(R (R Z7745 u37 37) u101 101),Z263,Z263⟩,(R u96 Z1451 96),(R u112 Z2389 112),Z3738⟩,⟨(R (R Z536 u3 3) u9 9),(R (R Z1762 u66 66) u114 114),Z2768,Z4255⟩,⟨(R Z908 u50 50),Z2013,Z3005,Z6717⟩,⟨Z1194,Z2217,(R Z3261 u128 128),(R (R Z7373 u37 37) u101 101)⟩⟩,⟨⟨⟨Z303,(R (R Z7805 u37 37) u101 101),Z303,Z303⟩,(R u32 Z1531 32),(R u112 Z2437 112),Z3795⟩,⟨(R u74 Z595 74),Z1824,(R Z2834 u115 115),Z4463⟩,⟨Z991,(R u112 Z2061 112),Z3054,(R (R Z6848 u37 37) u101 101)⟩,⟨(R u89 Z1281 89),Z2237,Z3352,(R (R Z7510 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z7644 u21 21) u37 37) u85 85) u101 101),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u74 Z1350 74),Z2302,Z3498⟩,⟨(R Z352 u67 67),(R u96 Z1602 96),Z2648,Z3869⟩,⟨(R u74 Z702 74),Z1866,(R u113 Z2924 113),Z4647⟩,⟨Z1036,Z2138,Z3146,(R (R Z7060 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R (R (R Z7666 u21 21) u37 37) u85 85) u101 101),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1403,(R Z2347 u101 101),Z3644⟩,⟨(R u74 Z497 74),(R u49 (R u1 Z1675 1) 49),(R u113 Z2708 113),Z4043⟩,⟨(R Z772 u80 80),(R Z1972 u101 101),(R (R Z2970 u50 50) u57 57),Z4719⟩,⟨(R Z1143 u85 85),(R u74 Z2172 74),(R Z3210 u128 128),(R (R Z7324 u37 37) u101 101)⟩⟩,⟨⟨⟨Z276,(R (R Z7770 u37 37) u101 101),Z276,Z276⟩,(R u96 Z1458 96),(R u48 Z2405 48),Z3761⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1789 u3 3) u51 51),(R Z2781 u114 114),Z4301⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z2023,(R (R Z3020 u51 51) u57 57),(R (R Z6767 u21 21) u85 85)⟩,⟨(R Z1198 u85 85),Z2224,Z3319,(R (R (R (R Z7426 u21 21) u37 37) u85 85) u101 101)⟩⟩,⟨⟨⟨Z315,(R (R Z7810 u37 37) u101 101),Z315,Z315⟩,(R u96 Z1548 96),(R u112 Z2474 112),Z3810⟩,⟨Z618,Z1845,(R Z2839 u115 115),Z4509⟩,⟨Z1005,(R u112 Z2070 112),Z3088,(R (R Z6920 u21 21) u85 85)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z2241,Z3375,(R (R Z7568 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R (R (R Z7652 u21 21) u37 37) u85 85) u101 101),Z158,Z158⟩,Z1380,(R Z2319 u37 37),Z3506⟩,⟨Z382,(R u96 Z1606 96),Z2672,Z3885⟩,⟨Z706,Z1870,(R u113 Z2933 113),Z4667⟩,⟨Z1040,Z2150,Z3154,(R (R Z7108 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z7674 u21 21) u85 85),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 Z1419 32),(R u112 Z2375 112),Z3697⟩,⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u113 (R u65 Z1705 65) 113),Z2734,Z4175⟩,⟨(R u49 (R u1 Z840 1) 49),Z1977,Z2988,Z4727⟩,⟨Z1148,(R u74 Z2180 74),Z3224,(R (R Z7337 u21 21) u85 85)⟩⟩,⟨⟨⟨Z288,(R (R Z7775 u37 37) u101 101),Z288,Z288⟩,(R u89 Z1499 89),(R u112 Z2429 112),Z3765⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1814 u67 67) u115 115),(R Z2786 u114 114),Z4363⟩,⟨(R (R Z960 u3 3) u51 51),(R Z2027 u101 101),Z3032,(R (R Z6819 u21 21) u85 85)⟩,⟨(R u96 Z1235 96),Z2229,Z3323,(R (R Z7489 u21 21) u85 85)⟩⟩,⟨⟨⟨Z328,(R (R Z7814 u37 37) u101 101),Z328,Z328⟩,(R u96 Z1558 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3830⟩,⟨Z646,Z1850,Z2867,Z4563⟩,⟨Z1019,Z2083,(R Z3103 u128 128),(R (R Z6963 u37 37) u101 101)⟩,⟨(R (R Z1328 u10 10) u25 25),(R u48 Z2260 48),Z3427,(R (R Z7572 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7589 u37 37) u101 101),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u89 (R u74 Z1339 74) 89),(R u112 Z2279 112),Z3445⟩,⟨Z341,(R u32 Z1575 32),(R u113 Z2516 113),Z3852⟩,⟨Z664,Z1856,Z2878,Z4587⟩,⟨Z1025,Z2110,Z3115,(R (R Z6976 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z7658 u21 21) u85 85),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1394,Z2334,Z3613⟩,⟨Z392,(R u96 Z1645 96),(R (R Z2677 u114 114) u115 115),Z4011⟩,⟨Z735,Z1963,Z2946,Z4689⟩,⟨Z1134,Z2165,Z3163,(R (R Z7146 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),(R (R Z7742 u37 37) u101 101),(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,(R u96 Z1445 96),(R u112 Z2386 112),Z3706⟩,⟨Z512,Z1749,Z2754,Z4243⟩,⟨(R Z905 u50 50),(R Z1999 u37 37),(R Z2997 u114 114),Z5241⟩,⟨Z1191,Z2204,Z3257,(R (R Z7362 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z7801 u37 37) u101 101),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u89 Z1511 89),(R u112 Z2434 112),Z3774⟩,⟨(R (R Z591 u10 10) u16 16),Z1820,(R Z2813 u51 51),Z4445⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u48 Z2041 48),(R Z3049 u115 115),(R (R Z6826 u21 21) u85 85)⟩,⟨(R u96 Z1244 96),Z2234,Z3337,(R (R Z7506 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7610 u37 37) u101 101),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u89 (R u74 Z1343 74) 89),(R u112 Z2286 112),Z3493⟩,⟨(R Z348 u67 67),(R u96 Z1599 96),Z2645,Z3857⟩,⟨(R Z669 u73 73),Z1860,(R Z2891 u128 128),Z4615⟩,⟨Z1030,(R Z2134 u73 73),Z3138,(R (R Z7009 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R (R Z7663 u21 21) u37 37) u85 85) u101 101),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u89 Z1400 89),(R Z2343 u101 101),Z3639⟩,⟨(R Z403 u80 80),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u49 Z2682 49),Z4035⟩,⟨Z765,Z1969,Z2965,Z4707⟩,⟨Z1140,(R u74 Z2169 74),(R Z3206 u128 128),(R (R Z7308 u21 21) u85 85)⟩⟩,⟨⟨⟨Z270,(R (R Z7746 u37 37) u101 101),Z270,Z270⟩,(R u96 Z1452 96),(R u112 Z2390 112),Z3739⟩,⟨(R (R Z538 u3 3) u9 9),(R (R Z1763 u66 66) u114 114),Z2774,Z4275⟩,⟨Z920,Z2020,Z3006,(R (R Z6719 u21 21) u85 85)⟩,⟨(R Z1195 u85 85),Z2218,(R Z3262 u128 128),(R (R Z7375 u37 37) u101 101)⟩⟩,⟨⟨⟨Z309,(R (R Z7806 u37 37) u101 101),Z309,Z309⟩,(R u32 Z1532 32),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3797⟩,⟨(R u74 Z605 74),Z1826,(R Z2835 u115 115),Z4483⟩,⟨Z992,(R u112 Z2064 112),Z3060,(R (R Z6856 u37 37) u101 101)⟩,⟨(R u89 Z1284 89),Z2238,Z3357,(R (R Z7511 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7645 u21 21) u85 85),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1351,Z2308,Z3500⟩,⟨Z354,(R u96 Z1603 96),(R (R Z2651 u50 50) u51 51),Z3870⟩,⟨(R u74 Z703 74),Z1867,(R u113 Z2927 113),Z4659⟩,⟨Z1037,Z2141,Z3147,(R (R Z7087 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z7667 u21 21) u85 85),(R Z192 u67 67),(R Z192 u67 67)⟩,Z1406,Z2348,Z3649⟩,⟨(R u74 Z498 74),(R u49 (R u1 Z1679 1) 49),(R u113 Z2712 113),Z4047⟩,⟨(R Z773 u80 80),(R Z1973 u101 101),(R (R Z2971 u50 50) u57 57),Z4721⟩,⟨(R Z1144 u85 85),Z2176,Z3211,(R (R Z7334 u21 21) u85 85)⟩⟩,⟨⟨⟨Z277,(R (R Z7771 u37 37) u101 101),Z277,Z277⟩,Z1466,(R u48 Z2410 48),Z3762⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1791 u3 3) u51 51),(R Z2782 u114 114),Z4303⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z2024 u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z6771 u37 37) u101 101)⟩,⟨(R Z1200 u85 85),Z2226,Z3320,(R (R Z7445 u37 37) u101 101)⟩⟩,⟨⟨⟨Z316,(R (R Z7811 u37 37) u101 101),Z316,Z316⟩,(R u96 Z1549 96),(R u112 Z2477 112),Z3813⟩,⟨Z634,Z1846,Z2840,Z4511⟩,⟨Z1016,(R u112 Z2071 112),(R Z3099 u128 128),(R (R Z6947 u21 21) u85 85)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z2242,Z3385,(R (R Z7569 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z7653 u21 21) u85 85),Z159,Z159⟩,(R Z1381 u25 25),Z2327,Z3563⟩,⟨Z385,(R u96 Z1607 96),Z2673,Z3886⟩,⟨Z707,Z1924,(R u113 (R u89 Z2934 89) 113),Z4671⟩,⟨Z1041,Z2157,Z3155,(R (R (R (R Z7110 u21 21) u37 37) u85 85) u101 101)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z7676 u21 21) u85 85),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1420 32),(R u112 Z2376 112),Z3699⟩,⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z1712,Z2742,Z4177⟩,⟨(R u49 (R u1 Z846 1) 49),Z1984,Z2991,Z4778⟩,⟨Z1167,(R u74 Z2182 74),(R Z3235 u64 64),(R (R Z7338 u21 21) u85 85)⟩⟩,⟨⟨⟨Z293,(R (R Z7797 u37 37) u101 101),Z293,Z293⟩,Z1502,(R u112 Z2430 112),Z3767⟩,⟨Z565,(R (R Z1815 u67 67) u115 115),Z2787,Z4375⟩,⟨(R (R Z962 u3 3) u51 51),(R Z2029 u101 101),Z3035,(R (R (R (R Z6821 u21 21) u37 37) u85 85) u101 101)⟩,⟨(R u96 Z1236 96),Z2230,Z3325,(R (R Z7502 u21 21) u85 85)⟩⟩,⟨⟨⟨Z329,(R (R Z7815 u37 37) u101 101),Z329,Z329⟩,(R u96 Z1559 96),(R u49 Z2500 49),Z3842⟩,⟨Z647,Z1851,Z2869,Z4575⟩,⟨Z1021,Z2084,(R Z3104 u128 128),(R (R Z6972 u21 21) u85 85)⟩,⟨(R u89 Z1335 89),(R u112 Z2269 112),Z3428,(R (R Z7573 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),(R (R Z7605 u37 37) u101 101),(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,(R u89 Z1340 89),(R u112 Z2280 112),Z3446⟩,⟨Z342,(R u32 Z1578 32),(R u113 Z2518 113),Z3854⟩,⟨(R Z665 u73 73),Z1857,Z2879,Z4609⟩,⟨Z1027,Z2130,Z3119,(R (R Z6978 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R (R (R Z7660 u21 21) u37 37) u85 85) u101 101),(R Z165 u3 3),(R Z165 u3 3)⟩,(R u89 Z1397 89),Z2337,Z3632⟩,⟨Z398,(R u96 Z1648 96),(R (R Z2678 u114 114) u115 115),Z4015⟩,⟨Z761,Z1966,Z2958,Z4697⟩,⟨Z1137,(R u74 Z2166 74),Z3189,(R (R Z7148 u37 37) u101 101)⟩⟩,⟨⟨⟨Z247,(R (R Z7743 u37 37) u101 101),Z247,Z247⟩,(R u96 Z1446 96),(R u112 Z2387 112),Z3708⟩,⟨Z518,(R Z1759 u114 114),(R Z2757 u50 50),Z4247⟩,⟨(R Z906 u50 50),Z2009,(R Z2998 u114 114),Z5286⟩,⟨Z1192,Z2205,(R Z3258 u128 128),(R (R Z7370 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z7802 u37 37) u101 101),(R Z299 u66 66),(R Z299 u66 66)⟩,(R Z1516 u85 85),(R u112 Z2435 112),Z3793⟩,⟨(R u74 Z593 74),Z1821,Z2823,Z4455⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u48 Z2045 48),(R Z3051 u115 115),(R (R Z6828 u21 21) u85 85)⟩,⟨(R u96 Z1245 96),Z2235,Z3339,(R (R Z7508 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7611 u37 37) u101 101),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u74 Z1347 74),(R u112 Z2287 112),Z3495⟩,⟨(R Z349 u67 67),(R u96 Z1600 96),Z2646,Z3866⟩,⟨(R Z670 u73 73),Z1863,(R Z2892 u128 128),Z4639⟩,⟨Z1031,(R Z2135 u73 73),Z3140,(R (R Z7014 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R (R Z7664 u21 21) u37 37) u85 85) u101 101),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u89 Z1401 89),(R Z2345 u101 101),Z3641⟩,⟨(R Z404 u80 80),Z1659,(R u49 Z2686 49),Z4037⟩,⟨Z768,Z1970,(R (R Z2967 u50 50) u57 57),Z4711⟩,⟨Z1141,Z2170,(R Z3207 u128 128),(R (R Z7312 u37 37) u101 101)⟩⟩,⟨⟨⟨Z272,(R (R Z7747 u37 37) u101 101),Z272,Z272⟩,(R u96 Z1456 96),Z2401,Z3756⟩,⟨Z548,Z1765,Z2776,Z4276⟩,⟨(R (R Z931 u81 81) u114 114),Z2021,Z3009,Z6721⟩,⟨(R Z1196 u85 85),Z2219,Z3317,(R (R Z7376 u37 37) u101 101)⟩⟩,⟨⟨⟨Z310,(R (R Z7807 u37 37) u101 101),Z310,Z310⟩,(R u96 Z1546 96),(R u112 Z2472 112),Z3799⟩,⟨Z611,Z1828,(R Z2836 u115 115),Z4489⟩,⟨Z993,(R u112 Z2065 112),Z3066,(R (R Z6861 u37 37) u101 101)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z2239,Z3359,(R (R Z7523 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7646 u21 21) u85 85),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u74 Z1353 74),Z2314,Z3503⟩,⟨Z366,(R u96 Z1604 96),(R (R Z2652 u50 50) u51 51),Z3875⟩,⟨(R u74 Z704 74),Z1868,(R u113 (R u89 Z2928 89) 113),Z4661⟩,⟨Z1038,Z2142,Z3152,(R (R Z7095 u21 21) u85 85)⟩⟩,⟨⟨⟨Z194,(R (R Z7670 u21 21) u85 85),Z194,Z194⟩,Z1411,(R u48 Z2349 48),Z3651⟩,⟨(R u74 Z501 74),(R u113 (R u65 Z1695 65) 113),(R u113 Z2718 113),Z4109⟩,⟨(R Z774 u80 80),(R Z1974 u101 101),Z2979,Z4723⟩,⟨(R Z1145 u85 85),(R u74 Z2177 74),Z3222,(R (R (R (R Z7335 u21 21) u37 37) u85 85) u101 101)⟩⟩,⟨⟨⟨Z281,(R (R Z7773 u37 37) u101 101),Z281,Z281⟩,(R Z1490 u21 21),(R u48 Z2411 48),Z3763⟩,⟨(R (R Z562 u67 67) u73 73),Z1796,(R Z2783 u114 114),Z4307⟩,⟨Z936,(R Z2025 u101 101),(R (R Z3025 u51 51) u57 57),Z6796⟩,⟨(R u96 Z1229 96),Z2227,Z3321,(R (R Z7453 u37 37) u101 101)⟩⟩,⟨⟨⟨Z320,(R (R Z7812 u37 37) u101 101),Z320,Z320⟩,(R u96 Z1556 96),(R u112 Z2478 112),Z3821⟩,⟨(R Z643 u9 9),Z1847,Z2841,Z4529⟩,⟨Z1017,(R u112 Z2073 112),(R Z3100 u128 128),Z6949⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u48 Z2249 48),Z3422,(R (R (R (R Z7570 u21 21) u37 37) u85 85) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z7654 u21 21) u85 85),Z160,Z160⟩,(R u89 Z1388 89),Z2328,Z3569⟩,⟨Z386,(R u96 Z1608 96),Z2674,Z3975⟩,⟨(R u74 Z714 74),Z1943,(R u113 Z2936 113),Z4676⟩,⟨Z1095,(R Z2158 u10 10),Z3156,(R (R Z7112 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7685 u21 21) u85 85),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1425 32),(R u112 Z2377 112),Z3701⟩,⟨(R u74 (R Z508 u73 73) 74),(R Z1735 u50 50),Z2743,Z4205⟩,⟨Z883,Z1995,(R Z2993 u114 114),Z5202⟩,⟨Z1180,Z2183,Z3248,(R (R Z7341 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z7798 u37 37) u101 101),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u89 Z1504 89),(R u112 Z2431 112),Z3769⟩,⟨Z574,(R (R Z1817 u67 67) u115 115),Z2801,Z4411⟩,⟨Z967,Z2030,Z3044,(R (R Z6822 u21 21) u85 85)⟩,⟨(R u96 Z1238 96),Z2231,Z3326,(R (R Z7503 u21 21) u85 85)⟩⟩,⟨⟨⟨Z330,(R (R Z7816 u37 37) u101 101),Z330,Z330⟩,(R u96 Z1560 96),(R u49 Z2501 49),Z3847⟩,⟨Z652,Z1852,Z2870,Z4577⟩,⟨Z1022,(R (R Z2107 u9 9) u57 57),Z3105,(R (R Z6973 u21 21) u85 85)⟩,⟨(R u89 (R u74 Z1336 74) 89),(R u112 Z2273 112),Z3430,(R (R Z7575 u21 21) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18101 ok18101)
