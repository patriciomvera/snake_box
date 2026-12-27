import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s29645 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 8043708244528061857822) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276964839556) (lf 1157554860700041298) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1639378441600868428) (lf 7748380198661611896868) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 42333143965709) (lf 9371783738148436525072) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026184060967) (lf 7896107283534492270646) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858267791) (lf 7231925392399170682888) (lf 114912858267791) (lf 114912858267791)) (node (lf 2040025) (lf 1062957271581818948) (lf 2040025) (lf 2040025))) (node (node (lf 14161240211) (lf 7896017195049270280216) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 738678858970333196) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 945832894944395276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178765)) (node (node (lf 50031738740763) (lf 7379535384781250838556) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 1125988427864424474) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 6567779563046216957974) (lf 14967070935) (lf 14967070935)) (lf 3359031))) (node (node (node (lf 1155205) (lf 3277179) (lf 1155205) (lf 1155205)) (node (lf 100067236446375) (lf 9150485872852442087464) (lf 100067236446375) (lf 100067236446375)) (node (lf 40136939708425) (lf 7305541231908302716936) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399170220) (lf 891802893555384356) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 918828892453732493) (lf 9371648634557661675544) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288703017) (lf 8043744296414825070664) (lf 3288703017) (lf 3288703017)) (node (lf 16174948557) (lf 6567680478356856487948) (lf 16174948557) (lf 16174948557)) (lf 1144052860663513306)) (node (node (lf 14295670917) (lf 7896107267041817853976) (lf 14295670917) (lf 14295670917)) (node (lf 8120639543) (lf 725164211931660302) (lf 8120639543) (lf 8120639543)) (node (lf 16711885001) (lf 7305604285601620901902) (lf 16711885001) (lf 16711885001)) (lf 3277079)) (node (node (lf 981886983952629915) (lf 8855419025868775440412) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 1125990077601628196) (lf 12819325111) (lf 12819325111)) (node (lf 1056861) (lf 7748434234160559046678) (lf 1056861) (lf 1056861)) (lf 3195205))) (node (node (node (lf 1122313) (lf 5756068777307456864272) (lf 1122313) (lf 1122313)) (node (lf 12416524455) (lf 9372080991117006307372) (lf 12416524455) (lf 12416524455)) (node (lf 7969930299079227113608) (lf 5682272789415183171592) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13577380161132188794928) (lf 8707745999584586399782) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113811198713999) (lf 9371657641756916432920) (lf 113811198713999) (lf 113811198713999)) (node (lf 32439284441139) (lf 9372081016405773746266) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771796639890) (lf 7231817308207136849932) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 14093889002893577273406)) (node (node (lf 10256632915856673923078) (lf 9372080980121890029592) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1531963) (lf 1157562552718147598) (lf 1531963) (lf 1531963)) (node (lf 16846119067) (lf 8707610878401625505806) (lf 16846119067) (lf 16846119067)) (lf 3490077)) (node (node (lf 14832607389) (lf 6862963501421172195358) (lf 14832607389) (lf 14832607389)) (node (lf 96718788214909369626001440) (lf 1157562554328760358) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 6125057707475405668378) (lf 1777825) (lf 1777825)) (lf 3457359))) (node (node (node (lf 110511187435657) (lf 7526983229984559317008) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532865974057410572) (lf 8043618184630142189620) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14832738501) (lf 8707556831907562078216) (lf 14832738501) (lf 14832738501)) (node (lf 17114800371) (lf 882803390882021426) (lf 17114800371) (lf 17114800371))) (node (node (lf 82209907429036952849055752) (lf 6420241640352802766872) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825639475) (lf 882794046778015752) (lf 3825639475) (lf 3825639475)) (node (lf 47834326425623) (lf 7748380185467472363532) (lf 47834326425623) (lf 47834326425623)) (lf 3195139)) (node (node (lf 10330428900450345598984) (lf 7379454319987958022172) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227824150620029082) (lf 1125988427595989014) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 891790798927478798) (lf 14832853149) (lf 14832853149)) (lf 3391789)) (node (node (lf 8191210140627843072142) (lf 7527109338470707314718) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9445588753034933305504) (lf 945863679390810145) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16711983273) (lf 7748434236359582302234) (lf 16711983273) (lf 16711983273)) (lf 3473761)))) (node (node (node (node (lf 1196164) (lf 3252619) (lf 1196164) (lf 1196164)) (node (lf 125906229469349) (lf 9298140884738121613342) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528711) (lf 1157562557281550418) (lf 4899528711) (lf 4899528711)) (node (lf 139104396091621) (lf 7231925407792333471780) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42334217805837) (lf 9298239956233342550032) (lf 42334217805837) (lf 42334217805837)) (node (lf 61027123585039) (lf 9372062982216054931510) (lf 61027123585039) (lf 61027123585039)) (node (lf 122609439662223) (lf 801715507845021704) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827377979451) (lf 1062958371093446726) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14295441555) (lf 7822239225953552613400) (lf 14295441555) (lf 14295441555)) (node (lf 12416639143) (lf 801729253753634828) (lf 12416639143) (lf 12416639143)) (node (lf 5973401625) (lf 6124994650483552600078) (lf 5973401625) (lf 5973401625)) (lf 3211535)) (node (node (lf 10404369013426501156891) (lf 7896044218846057807900) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16980091053) (lf 801730904430362660) (lf 16980091053) (lf 16980091053)) (node (lf 14967038159) (lf 8707601875600417259542) (lf 14967038159) (lf 14967038159)) (lf 3522871))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 9150512894450206359592) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 9224002615577585745928) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574799) (lf 9224317882944665042980) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 17043571204107) (lf 6641539518842936737816) (lf 17043571204107) (lf 17043571204107)) (node (lf 7583703057) (lf 9372026965513663807564) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 8707502790911056789516) (lf 1728595) (lf 1728595)) (lf 1144052310303523002)) (node (node (lf 954862087250788484) (lf 9298059816646293913624) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8120639529) (lf 801729253887852558) (lf 8120639529) (lf 8120639529)) (node (lf 51133398278171) (lf 6125057700878335901710) (lf 51133398278171) (lf 51133398278171)) (lf 3473689)) (node (node (lf 33537051025421) (lf 9372026939125384740892) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292335) (lf 882796790993436705) (lf 12819292335) (lf 12819292335)) (node (lf 106390194915959185433296928) (lf 7305793441184017317910) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342661))) (node (node (node (lf 22541666164743) (lf 5829873768000938803216) (lf 22541666164743) (lf 22541666164743)) (node (lf 12416524453) (lf 9150485876150976970798) (lf 12416524453) (lf 12416524453)) (node (lf 1786062) (lf 7231799291609604079624) (lf 1786062) (lf 1786062)) (node (lf 1990835) (lf 8707755006783841157158) (lf 1990835) (lf 1990835))) (node (node (lf 113261375783055) (lf 6715371531134182948888) (lf 113261375783055) (lf 113261375783055)) (node (lf 102816619602099) (lf 9372081032898448162936) (lf 102816619602099) (lf 102816619602099)) (node (lf 5704933445) (lf 693631315811188748) (lf 5704933445) (lf 5704933445)) (lf 1153061709118423230)) (node (node (lf 100615582834835) (lf 6715326497336932417564) (lf 100615582834835) (lf 100615582834835)) (node (lf 11585104751533025091634) (lf 747686058896179222) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241869901) (lf 7305712371992677990414) (lf 6241869901) (lf 6241869901)) (lf 3260709)) (node (node (lf 34636696870935) (lf 6715398556030482104350) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564833) (lf 891810593559330866) (lf 1564833) (lf 1564833)) (node (lf 1990885) (lf 7748371185964799000602) (lf 1990885) (lf 1990885)) (lf 3277139))) (node (node (node (lf 900803498022609028) (lf 7379454313390888255504) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879686285) (lf 9371864822732938641460) (lf 11879686285) (lf 11879686285)) (node (lf 14832738445) (lf 7305649318299359805448) (lf 14832738445) (lf 14832738445)) (node (lf 17114800311) (lf 891810590136778802) (lf 17114800311) (lf 17114800311))) (node (node (lf 7674566190327676371080) (lf 6862972505321892069400) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094074917) (lf 1157540562082611208) (lf 4094074917) (lf 4094074917)) (node (lf 14564384979) (lf 7231925394598193938444) (lf 14564384979) (lf 14564384979)) (lf 3293443)) (node (node (lf 10268893321) (lf 7379472334386467536924) (lf 10268893321) (lf 10268893321)) (node (lf 4094124061) (lf 747686059164614682) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 1062927584767868942) (lf 14832738461) (lf 14832738461)) (lf 3522861)) (node (node (lf 270361) (lf 8855274911780210950174) (lf 270361) (lf 270361)) (node (lf 46734412128261) (lf 1157554859760517188) (lf 46734412128261) (lf 46734412128261)) (node (lf 16174882985) (lf 7748515301152875118618) (lf 16174882985) (lf 16174882985)) (lf 3178861)))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284316102788) (lf 6715425583125804515368) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118211393167559) (lf 137449758998638) (lf 118211393167559) (lf 118211393167559)) (node (lf 132507057627309) (lf 9224173767756588924964) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95118293082253) (lf 6198808653873847435288) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702671) (lf 8043699252721969889338) (lf 11879702671) (lf 11879702671)) (node (lf 5436448785) (lf 7748524298456525225992) (lf 5436448785) (lf 5436448785)) (lf 1702429936701104186)) (node (node (lf 12147990681) (lf 9297978751853001097240) (lf 12147990681) (lf 12147990681)) (node (lf 12282388631) (lf 945844441829752844) (lf 12282388631) (lf 12282388631)) (node (lf 8120901657) (lf 7748308128972945932302) (lf 8120901657) (lf 8120901657)) (lf 3375377)) (node (node (lf 102815008792731) (lf 9297996768450533867548) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 891802896977936420) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 7231871356900223533078) (lf 14966972575) (lf 14966972575)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 10920724719606218145800) (lf 9372080988917983051816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399367) (lf 6124958618387998687240) (lf 14027399367) (lf 14027399367)) (node (lf 8523735087) (lf 7231925408891845099558) (lf 8523735087) (lf 8523735087))) (node (node (lf 25839664226311) (lf 7526983234382605828120) (lf 25839664226311) (lf 25839664226311)) (node (lf 11879702673) (lf 9298239993616737894484) (lf 11879702673) (lf 11879702673)) (node (lf 185823505580115) (lf 7231799293808627335180) (lf 185823505580115) (lf 185823505580115)) (lf 8389500989)) (node (node (lf 17044108140551) (lf 8043708241229526974488) (lf 17044108140551) (lf 17044108140551)) (node (lf 12416639129) (lf 891801246435426318) (lf 12416639129) (lf 12416639129)) (node (lf 14832853203) (lf 7748371179367729233934) (lf 14832853203) (lf 14832853203)) (lf 3195163)) (node (node (lf 10478164982626875817996) (lf 6641584558137745408030) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17114325167) (lf 891803996489564198) (lf 17114325167) (lf 17114325167)) (node (lf 2105567) (lf 891795196973989910) (lf 2105567) (lf 2105567)) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 7379400270195359711248) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550791341) (lf 9298140893534214635566) (lf 12550791341) (lf 12550791341)) (node (lf 51132458639373) (lf 675614718278418440) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389599317) (lf 945847188595556390) (lf 8389599317) (lf 8389599317))) (node (node (lf 9346855575561) (lf 7600815246673852039192) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816619585683) (lf 725157614459142152) (lf 102816619585683) (lf 102816619585683)) (node (lf 14295916741) (lf 7305649320498383061004) (lf 14295916741) (lf 14295916741)) (lf 1056889)) (node (node (lf 118209782145171) (lf 7600770212876601507868) (lf 118209782145171) (lf 118209782145171)) (node (lf 16845873339) (lf 882794047717539862) (lf 16845873339) (lf 16845873339)) (node (lf 8389369941) (lf 9224173755661961019406) (lf 8389369941) (lf 8389369941)) (lf 3211559)) (node (node (lf 52231030431771) (lf 7379508364282998194206) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548449) (lf 1062947379399721010) (lf 1548449) (lf 1548449)) (node (lf 1876133) (lf 7231871359099246788634) (lf 1876133) (lf 1876133)) (lf 3424597))) (node (node (node (lf 1006739467) (lf 9371720687753653223440) (lf 1006739467) (lf 1006739467)) (node (lf 15906218149) (lf 9298113875234985246772) (lf 15906218149) (lf 15906218149)) (node (lf 130306960629901) (lf 9224110701968642834440) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114521783) (lf 1062947375977168946) (lf 17114521783) (lf 17114521783))) (node (node (lf 1237139) (lf 7895990173451506008088) (lf 1237139) (lf 1237139)) (node (lf 12148170917) (lf 141296371875848) (lf 12148170917) (lf 12148170917)) (node (lf 14967038163) (lf 801717706868277260) (lf 14967038163) (lf 14967038163)) (lf 3416479)) (node (node (lf 7969822190145161576584) (lf 6715398554930970476572) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 1157532866709061658) (lf 8389107765) (lf 8389107765)) (node (lf 6376087631) (lf 6125012669280108625942) (lf 6376087631) (lf 6376087631)) (lf 3326257)) (node (node (lf 1319065) (lf 7822320294045380313118) (lf 1319065) (lf 1319065)) (node (lf 1459212463857246212) (lf 1157562556342026308) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 131956697792680) (lf 8707755000186771390490) (lf 131956697792680) (lf 131956697792680)) (lf 3342701)))) (node (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 3154452519) (lf 7822239234749645635624) (lf 3154452519) (lf 3154452519)) (node (lf 14362984647) (lf 5682227753418909384712) (lf 14362984647) (lf 14362984647)) (node (lf 139104127393965) (lf 882795694300626980) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552966797) (lf 7379400274593406222360) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105872015) (lf 9298140900131284402234) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 1125974681821495304) (lf 14027448521) (lf 14027448521)) (lf 139105067229371)) (node (node (lf 14295670937) (lf 7896044216647034552344) (lf 14295670937) (lf 14295670937)) (node (lf 1515577) (lf 141296640311308) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 6051225688587089690638) (lf 14564384921) (lf 14564384921)) (lf 3490065)) (node (node (lf 120409073901723) (lf 8043699236229295472668) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 1062939682818326564) (lf 8523341879) (lf 8523341879)) (node (lf 1056863) (lf 747680008897871894) (lf 1056863) (lf 1056863)) (lf 3506497))) (node (node (node (lf 4764852231) (lf 3441023) (lf 4764852231) (lf 4764852231)) (node (lf 92919941079177) (lf 9298113870836938735660) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399365) (lf 7748272096877392019464) (lf 14027399365) (lf 14027399365)) (node (lf 62129856946225) (lf 801732000519438374) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81604190059559036492267526) (lf 8043492068447412797464) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16174686381) (lf 9372081014206750490710) (lf 16174686381) (lf 16174686381)) (node (lf 133605361377491) (lf 675616917301673996) (lf 133605361377491) (lf 133605361377491)) (lf 1153060609606779068)) (node (node (lf 47832447000599) (lf 7896161310237346398232) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622837) (lf 1157554856136638478) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 6567788565847425204238) (lf 16846151899) (lf 16846151899)) (lf 3375389)) (node (node (lf 12684861595) (lf 7822176178857304195102) (lf 12684861595) (lf 12684861595)) (node (lf 516153) (lf 1157554857747251238) (lf 516153) (lf 516153)) (node (lf 2105565) (lf 9224317875248083648534) (lf 2105565) (lf 2105565)) (lf 3490125))) (node (node (node (lf 79791760605869319544422404) (lf 9371648630159615164432) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1523886) (lf 9372062977818008420398) (lf 1523886) (lf 1523886)) (node (lf 100344827939109294114897932) (lf 6567734519353361776648) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 204517485248596) (lf 1125991174495911974) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 82208726765350394861289480) (lf 8855193843688383250456) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1089971177462849682) (lf 725164211529007112) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1761367) (lf 9224110704167666089996) (lf 1761367) (lf 1761367)) (lf 2105593)) (node (node (lf 963870386017198226) (lf 9150296715071022415900) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12550824091) (lf 1157540563022135318) (lf 12550824091) (lf 12550824091)) (node (lf 8389369885) (lf 882783599672721422) (lf 8389369885) (lf 8389369885)) (lf 3457321)) (node (node (lf 7010483411371519295630) (lf 7379517371482252951582) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105529) (lf 1125997774183022642) (lf 2105529) (lf 2105529)) (node (lf 909383) (lf 747682207921127450) (lf 909383) (lf 909383)) (lf 3318163))) (node (node (node (lf 15944059559947) (lf 7896026197850478526480) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915460010125) (lf 9372080995515052818484) (lf 103915460010125) (lf 103915460010125)) (node (lf 61029271330831) (lf 7748380183268449107976) (lf 61029271330831) (lf 61029271330831)) (node (lf 139654621479094) (lf 891820485741428804) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 10403111059) (lf 9371729699350954491928) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 725162012774154252) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 882782500161093644) (lf 14430134423) (lf 14430134423)) (lf 3547567)) (node (node (lf 32437539397643) (lf 6863008536317934354460) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685107381) (lf 1062938033081122842) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 7748326147769501958166) (lf 8523604055) (lf 8523604055)) (lf 3309875)) (node (node (lf 1315079681447624741) (lf 9298059819944828796958) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1026937276964864197) (lf 141300532625478) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 68727060930637) (lf 1062934181837635610) (lf 68727060930637) (lf 68727060930637)) (lf 3408241))))) (node (node (node (node (node (lf 90117) (lf 3539313) (lf 90117) (lf 90117)) (node (lf 95119098552453) (lf 8043744273325080887326) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 115459526344786) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868396) (lf 8707610890496253411364) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 42334217707533) (lf 7527172381168909221904) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060943) (lf 9150485880549023481910) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972615) (lf 7305712368694143107080) (lf 14966972615) (lf 14966972615)) (node (lf 2039993) (lf 1126007667170328644) (lf 2039993) (lf 2039993))) (node (node (lf 14161436819) (lf 6863008534118911098904) (lf 14161436819) (lf 14161436819)) (node (lf 34638307581975) (lf 1157515273583230988) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 9224434963340837355532) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 50031738707979) (lf 7527109337371195686940) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058205) (lf 1157562553523453978) (lf 12685058205) (lf 12685058205)) (node (lf 14967070927) (lf 7231862349700968775702) (lf 14967070927) (lf 14967070927)) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3309947) (lf 11074117765) (lf 11074117765)) (node (lf 11678318759) (lf 9298059825442386935848) (lf 11678318759) (lf 11678318759)) (node (lf 48933166948361) (lf 7748263089678137262088) (lf 48933166948361) (lf 48933166948361)) (node (lf 1135037413527748780) (lf 9224263839749136498724) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918828892453707908) (lf 6198817661073102192664) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288702993) (lf 9150548940839411433544) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 7231763265011608305676) (lf 14027432081) (lf 14027432081)) (lf 1144052860663513274)) (node (node (lf 810733705035399300) (lf 8043681219631762702360) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 3825639449) (lf 738678859104550926) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 7748326143371455447054) (lf 14564270233) (lf 14564270233)) (lf 3375385)) (node (node (lf 981886983818403986) (lf 9150566931048665137180) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325103) (lf 1157562554194542628) (lf 12819325103) (lf 12819325103)) (node (lf 729169) (lf 8707664925995200561174) (lf 729169) (lf 729169)) (lf 3227973))) (node (node (node (lf 13745036271623) (lf 5829855753602429288464) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342766217) (lf 7379508373079091216430) (lf 11342766217) (lf 11342766217)) (node (lf 14698537165) (lf 6051207670890045292552) (lf 14698537165) (lf 14698537165)) (node (lf 1153054011597390000) (lf 882796793812254758) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 113811198828687) (lf 6346436649659320827928) (lf 113811198828687) (lf 113811198828687)) (node (lf 168228903354419) (lf 9298276037806919712880) (lf 168228903354419) (lf 168228903354419)) (node (lf 1089990970819895442) (lf 7305604284502109274124) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 115457138711704186097745982)) (node (node (lf 10256777031044749778950) (lf 6198817663272125448220) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 33539064487963) (lf 725164212468531222) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224371956933029675162) (lf 747675610851360782) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178789)) (node (node (lf 8117414157133615939724) (lf 7379472335485979164702) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564861) (lf 882803388063301665) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 6567779565245240213530) (lf 2105553) (lf 2105553)) (lf 3162451))) (node (node (node (lf 110512261177481) (lf 7600770206279531741200) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068532865973856010252) (lf 7822320306140008218676) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15906480325) (lf 6125057697579801018376) (lf 15906480325) (lf 15906480325)) (node (lf 16712098007) (lf 9224254840246463135794) (lf 16712098007) (lf 16712098007))) (node (node (lf 79724190736521) (lf 7600833261072361553944) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074931) (lf 1157532865501102088) (lf 4094074931) (lf 4094074931)) (node (lf 12617996333166656897094) (lf 8707610877302113878028) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3219847)) (node (node (lf 10330573028833030774806) (lf 7600815248872875294748) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1548349) (lf 1157562553255018518) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 9224263827654508593166) (lf 14832804045) (lf 14832804045)) (lf 3440941)) (node (node (lf 1318945) (lf 7822257243650597011486) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 945863684692525124) (lf 1613893) (lf 1613893)) (node (lf 15369576617) (lf 8707664928194223816730) (lf 15369576617) (lf 15369576617)) (lf 3490145)))) (node (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 9371927861033094037534) (lf 99517413499013) (lf 99517413499013)) (node (lf 5839118407) (lf 141303082762348) (lf 5839118407) (lf 5839118407)) (node (lf 132507057823917) (lf 7305712384087305895972) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 80999653353768227677749252) (lf 9372026932528314974224) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11142112670088899641358) (lf 9372080996614564446262) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 999913480378695822) (lf 7305793433487435923464) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727731871803) (lf 1126008766681956422) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12147990675) (lf 7896026202248525037592) (lf 12147990675) (lf 12147990675)) (node (lf 105015642841255) (lf 882794047046451212) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901717) (lf 6567716508253387145230) (lf 8120901717) (lf 8120901717)) (lf 3244303)) (node (node (lf 10404369013426366930954) (lf 8043618171436002656284) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091037) (lf 801730902282879012) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 738672809643114518) (lf 17114587351) (lf 17114587351)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 7896161319033439420456) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 5534662808028219293704) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826572574767) (lf 1062939679395774500) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25839664226315) (lf 6715326495137909162008) (lf 25839664226315) (lf 25839664226315)) (node (lf 91882494582086001678942224) (lf 9372062994310682837068) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 50033618231379) (lf 639588120282644492) (lf 50033618231379) (lf 50033618231379)) (lf 2072701)) (node (node (lf 954862087519223940) (lf 9371846792941266337816) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8120639513) (lf 1157522970298957838) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694811) (lf 6567779558648170446862) (lf 67626072694811) (lf 67626072694811)) (lf 3490073)) (node (node (lf 51129237069837) (lf 9372080982320913285148) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819292319) (lf 882796797234806822) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 882787997719232534) (lf 1827037) (lf 1827037)) (lf 3162439))) (node (node (node (lf 13745036271621) (lf 6641530507245635469328) (lf 13745036271621) (lf 13745036271621)) (node (lf 11342749833) (lf 9298113871936450363438) (lf 11342749833) (lf 11342749833)) (node (lf 1679437) (lf 7305586267904576503816) (lf 1679437) (lf 1679437)) (node (lf 16846315731) (lf 891803993067012134) (lf 16846315731) (lf 16846315731))) (node (node (lf 927837191354318991) (lf 6862945483724127797272) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 133602945179827) (lf 88520082333708) (lf 133602945179827) (lf 133602945179827)) (node (lf 12544200349672429731908) (lf 6125057699778824273932) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2105473)) (node (node (lf 118207768879251) (lf 6862900449926877265948) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665754) (lf 1157516373765963798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369947) (lf 7748434229762512535566) (lf 8389369947) (lf 8389369947)) (lf 3309861)) (node (node (lf 52228882915351) (lf 7379481342685233922078) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105535) (lf 1157533967831318578) (lf 2105535) (lf 2105535)) (node (lf 1982692) (lf 8707601877799440515098) (lf 1982692) (lf 1982692)) (lf 3293523))) (node (node (node (lf 900812294115631236) (lf 7379472327789397770256) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 15906250925) (lf 9298086853637220974644) (lf 15906250925) (lf 15906250925)) (node (lf 15906480269) (lf 7748371176069194350600) (lf 15906480269) (lf 15906480269)) (node (lf 16711868599) (lf 9224263847445717893170) (lf 16711868599) (lf 16711868599))) (node (node (lf 7674638256168252850316) (lf 7379481339386699038744) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363464596172608782372) (lf 1062938031873163272) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14564384967) (lf 7305712370893166362636) (lf 14564384967) (lf 14564384967)) (lf 3318163)) (node (node (lf 14563877015) (lf 8043555121041219354652) (lf 14563877015) (lf 14563877015)) (node (lf 8389107771) (lf 801729254693158938) (lf 8389107771) (lf 8389107771)) (node (lf 16980353181) (lf 9224434964440348983310) (lf 16980353181) (lf 16980353181)) (lf 3359023)) (node (node (lf 270353) (lf 9150422816960100646942) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 107762944950340) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16711753897) (lf 8707745992987516633114) (lf 16711753897) (lf 16711753897)) (lf 3244397)))) (node (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682362613892) (lf 7379508369780556333096) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117661570236615) (lf 141304022384750) (lf 117661570236615) (lf 117661570236615)) (node (lf 139104127590605) (lf 7305793448880598712356) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479126669) (lf 6420169582758764707864) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 8043735281518988918842) (lf 12819226791) (lf 12819226791)) (node (lf 5436416017) (lf 891787500392595464) (lf 5436416017) (lf 5436416017)) (lf 1702428837122097210)) (node (node (lf 14295474329) (lf 9371765728147973521432) (lf 14295474329) (lf 14295474329)) (node (lf 12819292327) (lf 1157540562351046668) (lf 12819292327) (lf 12819292327)) (node (lf 14564384981) (lf 8707538820807587446798) (lf 14564384981) (lf 14564384981)) (lf 3408145)) (node (node (lf 102814874558611) (lf 9371783744745506291740) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341883) (lf 1157533966891794468) (lf 8523341883) (lf 8523341883)) (node (lf 17114587295) (lf 7305658333195195957270) (lf 17114587295) (lf 17114587295)) (lf 3408193))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 10920724719606218129416) (lf 8043618180232095678508) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564270279) (lf 6567680476157833232392) (lf 14564270279) (lf 14564270279)) (node (lf 13503584177088541343790) (lf 7305712385186817523750) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 25840603766799) (lf 7600770210677578252312) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686383) (lf 9372026969911710318676) (lf 16174686383) (lf 16174686383)) (node (lf 185823505596499) (lf 7305586270103599759372) (lf 185823505596499) (lf 185823505596499)) (lf 114852675792889672121417788)) (node (node (lf 30238650343447) (lf 9150512885654113337368) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622839) (lf 945844441963970574) (lf 16711622839) (lf 16711622839)) (node (lf 16846135515) (lf 8707601871202370748430) (lf 16846135515) (lf 16846135515)) (lf 3244315)) (node (node (lf 10478164998020239958042) (lf 6715371534432717832222) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325151) (lf 1157533967026012198) (lf 17114325151) (lf 17114325151)) (node (lf 1826977) (lf 9224263832052555104278) (lf 1826977) (lf 1826977)) (lf 3375437))) (node (node (node (lf 40133852274697) (lf 7600761199080276983824) (lf 40133852274697) (lf 40133852274697)) (node (lf 12483674284) (lf 9371927869829187059758) (lf 12483674284) (lf 12483674284)) (node (lf 59928551661581) (lf 9224047651573859532808) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389599285) (lf 9224317884044176670758) (lf 8389599285) (lf 8389599285))) (node (node (lf 26939175854089) (lf 7822176175558769311768) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213631667) (lf 1157503178686709768) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564368581) (lf 7748371178268217606156) (lf 14564368581) (lf 14564368581)) (lf 1056881)) (node (node (lf 118209782210711) (lf 7895918118056491204636) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325107) (lf 891801246972297238) (lf 12819325107) (lf 12819325107)) (node (lf 6241820701) (lf 7305793436785970806798) (lf 6241820701) (lf 6241820701)) (lf 3260711)) (node (node (lf 34636696838159) (lf 7822230222052832739358) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105533) (lf 1157554858552557618) (lf 2105533) (lf 2105533)) (node (lf 15906676933) (lf 7305658335394219212826) (lf 15906676933) (lf 15906676933)) (lf 3359063))) (node (node (node (lf 1812045835) (lf 6715425569931664982032) (lf 1812045835) (lf 1812045835)) (node (lf 12684992653) (lf 9298122882434240004148) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898083468) (lf 6567788562548890320904) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654621708502) (lf 1125997771565678642) (lf 139654621708502) (lf 139654621708502))) (node (node (lf 1269907) (lf 8043564126041450856472) (lf 1269907) (lf 1269907)) (node (lf 12416622757) (lf 1125988426656464904) (lf 12416622757) (lf 12416622757)) (node (lf 122609976631447) (lf 9224173754562449391628) (lf 122609976631447) (lf 122609976631447)) (lf 3449251)) (node (node (lf 1269787) (lf 7379481341585722294300) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 891801247240732698) (lf 4094009373) (lf 4094009373)) (node (lf 8523604059) (lf 6567734527049943171094) (lf 8523604059) (lf 8523604059)) (lf 3162419)) (node (node (lf 1319057) (lf 7896107270340352737310) (lf 1319057) (lf 1319057)) (node (lf 117111747322053) (lf 945864784204152902) (lf 117111747322053) (lf 117111747322053)) (node (lf 136354744303784) (lf 891797395997245466) (lf 136354744303784) (lf 136354744303784)) (lf 3285391)))) (node (node (node (node (lf 1122437) (lf 3195259) (lf 1122437) (lf 1122437)) (node (lf 3691323431) (lf 9150404808059149271080) (lf 3691323431) (lf 3691323431)) (node (lf 1646665) (lf 6051162634893771505672) (lf 1646665) (lf 1646665)) (node (lf 1135039063399366860) (lf 9224254832549881741348) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 774704907479523460) (lf 7600761203478323494936) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 855780697969049742) (lf 9371927876426256826426) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948559) (lf 5534662810227242549260) (lf 16174948559) (lf 16174948559)) (lf 139105067032763)) (node (node (lf 12147990661) (lf 8043618169236979400728) (lf 12147990661) (lf 12147990661)) (node (lf 3825655861) (lf 1125988426924900364) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 6125012664882062114830) (lf 14564368585) (lf 14564368585)) (lf 3522833)) (node (node (lf 120409073868947) (lf 9371864809538799108124) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228243487) (lf 1157554857613033508) (lf 4228243487) (lf 4228243487)) (node (lf 778273) (lf 9224119716864478986262) (lf 778273) (lf 778273)) (lf 3522881))) (node (node (node (lf 2617434119) (lf 3473791) (lf 2617434119) (lf 2617434119)) (node (lf 11342766245) (lf 9298140892434703007788) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 8707502788712033533960) (lf 14564270277) (lf 14564270277)) (node (lf 13577380161132323242064) (lf 9224173768856100552742) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 81605370651179753903570950) (lf 8855148807692109463576) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879653521) (lf 9298239996915272777818) (lf 11879653521) (lf 11879653521)) (node (lf 120410953375891) (lf 6051225687487578062860) (lf 120410953375891) (lf 120410953375891)) (lf 9445872513899808129212)) (node (node (lf 30238650327047) (lf 8043744270026546003992) (lf 30238650327047) (lf 30238650327047)) (node (lf 12416524441) (lf 88520216395790) (lf 12416524441) (lf 12416524441)) (node (lf 14967070875) (lf 7231871352502177021966) (lf 14967070875) (lf 14967070875)) (lf 3391773)) (node (node (lf 121506572230797) (lf 7895963155152276619294) (lf 121506572230797) (lf 121506572230797)) (node (lf 499761) (lf 91270270533670) (lf 499761) (lf 499761)) (node (lf 1810593) (lf 1062931982814380054) (lf 1810593) (lf 1810593)) (lf 3539277))) (node (node (node (lf 110510650499205) (lf 6346391609265000529936) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 9372080992216517935150) (lf 1417261) (lf 1417261)) (node (lf 14027432133) (lf 7231817306008113594376) (lf 14027432133) (lf 14027432133)) (node (lf 204517485248564) (lf 7305793456577180106802) (lf 204517485248564) (lf 204517485248564))) (node (node (lf 82209907356971112272592904) (lf 9150341748868272947224) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1089973376486105234) (lf 738678858701897736) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 48934106587207) (lf 6567788564747913576460) (lf 48934106587207) (lf 48934106587207)) (lf 2105585)) (node (node (lf 963870386419859607) (lf 9297870667660967264284) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16845856947) (lf 1062938032812687382) (lf 16845856947) (lf 16845856947)) (node (lf 14832853205) (lf 9224254820455253835790) (lf 14832853205) (lf 14832853205)) (lf 3506473)) (node (node (lf 8191075032088930599054) (lf 7527091324072197799966) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1450145) (lf 1157562555134066738) (lf 1450145) (lf 1450145)) (node (lf 909351) (lf 9224119719063502241818) (lf 909351) (lf 909351)) (lf 3375457))) (node (node (node (lf 15944059559941) (lf 7379535378184181071888) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 7379535399074901999670) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879407095878) (lf 8707610875103090622472) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 139654218825910) (lf 9224263857341322543172) (lf 139654218825910) (lf 139654218825910))) (node (node (lf 12013723795) (lf 6715425574329711493144) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796951) (lf 725164211797442572) (lf 31339772796951) (lf 31339772796951)) (node (lf 14967038151) (lf 9224254819355742208012) (lf 14967038151) (lf 14967038151)) (lf 3383707)) (node (node (lf 50031738724379) (lf 7379517370382741323804) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 1157554856941944858) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 693636813369327638) (lf 6376054815) (lf 6376054815)) (lf 3326259)) (node (node (lf 1315075283132653572) (lf 7822338308443889827870) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 954875284611965060) (lf 1126008769299300422) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 68727060930605) (lf 6567788577942053109796) (lf 68727060930605) (lf 68727060930605)) (lf 3441009))))) (node (node (node (node (node (lf 141837671120900) (lf 3277173) (lf 141837671120900) (lf 141837671120900)) (node (lf 125905692598437) (lf 8855419026968287068190) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302198343) (lf 141301337931858) (lf 5302198343) (lf 5302198343)) (node (lf 1639371844329504812) (lf 747687705479266340) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 24740957888517) (lf 9371864802941729341456) (lf 24740957888517) (lf 24740957888517)) (node (lf 61027123585063) (lf 9371900852629469298742) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893165199) (lf 7748434226463977652232) (lf 13893165199) (lf 13893165199)) (node (lf 2056315) (lf 8707809067571555745862) (lf 2056315) (lf 2056315))) (node (node (lf 10537345171) (lf 7379517368183718068248) (lf 10537345171) (lf 10537345171)) (node (lf 11437260579666835849238) (lf 747686058225090572) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5973401685) (lf 1125976880844750860) (lf 5973401685) (lf 5973401685)) (lf 3293453)) (node (node (lf 10404224882845128286218) (lf 7600896313666168111132) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16980091061) (lf 747687708901818404) (lf 16980091061) (lf 16980091061)) (node (lf 17114587355) (lf 7305649325995941199894) (lf 17114587355) (lf 17114587355)) (lf 3473719))) (node (node (node (lf 13221601413) (lf 3342715) (lf 13221601413) (lf 13221601413)) (node (lf 12215189671) (lf 9371864816135868874792) (lf 12215189671) (lf 12215189671)) (node (lf 12101460473106039095304) (lf 8707493781512778776584) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8523751535) (lf 8707809048879858073636) (lf 8523751535) (lf 8523751535))) (node (node (lf 7527046286980976582788) (lf 6346391613663047041048) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288670225) (lf 9372081006510169096264) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 7305550241306580729868) (lf 14027399313) (lf 14027399313)) (lf 1144052860663316666)) (node (node (lf 954848893111255172) (lf 8855337958876459368472) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120639541) (lf 1157515273717448718) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 8707556835206096961550) (lf 16711884953) (lf 16711884953)) (lf 3408153)) (node (node (lf 981886983952621714) (lf 9298140883638609985564) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325087) (lf 801732003941990438) (lf 12819325087) (lf 12819325087)) (node (lf 1056857) (lf 801723204426416150) (lf 1056857) (lf 1056857)) (lf 3260741))) (node (node (node (lf 22541129293831) (lf 7379382255796850196496) (lf 22541129293831) (lf 22541129293831)) (node (lf 11879653541) (lf 9371756733043346669614) (lf 11879653541) (lf 11879653541)) (node (lf 1687756) (lf 6124994647185017716744) (lf 1687756) (lf 1687756)) (node (lf 2056435) (lf 9224254833649393369126) (lf 2056435) (lf 2056435))) (node (node (lf 95668115996815) (lf 6420223625954293252120) (lf 95668115996815) (lf 95668115996815)) (node (lf 168229171789875) (lf 9372063014101892137072) (lf 168229171789875) (lf 168229171789875)) (node (lf 1089990970954113170) (lf 7748326142271943819276) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 14093889002892771967038)) (node (node (lf 10256777044238889312262) (lf 6346391615862070296604) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 67624193450011) (lf 738678859641421846) (lf 67624193450011) (lf 67624193450011)) (node (lf 1810525) (lf 9224119712466432475150) (lf 1810525) (lf 1810525)) (lf 3195173)) (node (node (lf 1302559) (lf 7527046288075924013086) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 882803394304573490) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 7231862351899992031258) (lf 1712289) (lf 1712289)) (lf 3195219))) (node (node (node (lf 110512261243017) (lf 7895918111459421437968) (lf 110512261243017) (lf 110512261243017)) (node (lf 90673421238059478307602444) (lf 7896107282434980642868) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758931085) (lf 6567779555349635563528) (lf 13758931085) (lf 13758931085)) (node (lf 16712097975) (lf 7748524321546269409330) (lf 16712097975) (lf 16712097975))) (node (node (lf 114908697043081) (lf 6641611576436974796824) (lf 114908697043081) (lf 114908697043081)) (node (lf 3557187621) (lf 891801246032773128) (lf 3557187621) (lf 3557187621)) (node (lf 103366625961301253300994070) (lf 747674511339733004) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3227907)) (node (node (lf 84628054252200188107210760) (lf 8043537106642709839900) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 738678859909857306) (lf 4094124085) (lf 4094124085)) (node (lf 14832803997) (lf 8707809036785230168078) (lf 14832803997) (lf 14832803997)) (lf 3457325)) (node (node (lf 270367) (lf 7896044219945569435678) (lf 270367) (lf 270367)) (node (lf 46734412161093) (lf 945863682545041476) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712081609) (lf 801725403449671706) (lf 16712081609) (lf 16712081609)) (lf 3514795)))) (node (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 9372026940224896368670) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839052807) (lf 1126029660020228204) (lf 5839052807) (lf 5839052807)) (node (lf 139104396091597) (lf 8707664933691781955620) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81000834017446539126980612) (lf 9372080975723843518480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142328850567594819598) (lf 7896107285733515526202) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436448841) (lf 7748515291257270468616) (lf 5436448841) (lf 5436448841)) (node (lf 69827243499579) (lf 1062964968163213394) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14295474323) (lf 8043600154838469885976) (lf 14295474323) (lf 14295474323)) (node (lf 100617327796375) (lf 1157532865769537548) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 7231799294908138962958) (lf 5973385241) (lf 5973385241)) (lf 3260687)) (node (node (lf 10404369013426501148682) (lf 8855274910680699322396) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564735) (lf 1157522971775352868) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 9224110709665224228886) (lf 14967038111) (lf 14967038111)) (lf 3391803))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 26940786647049) (lf 9150548923247225389096) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512069) (lf 5682236760618164142088) (lf 13490512069) (lf 13490512069)) (node (lf 62129856700463) (lf 9224434976534976888868) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43431850270731) (lf 6862900447727854010392) (lf 43431850270731) (lf 43431850270731)) (node (lf 11879702701) (lf 9372081008709192351820) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846528083) (lf 6051207673089068548108) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 8389615725)) (node (node (lf 954862087519273092) (lf 7822347312344609701912) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416639157) (lf 882794047180668942) (lf 12416639157) (lf 12416639157)) (node (lf 12765696389844770185298) (lf 7231862345302922264590) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3522841)) (node (node (lf 51131384569883) (lf 6346436652957855711262) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325175) (lf 882796795087323174) (lf 17114325175) (lf 17114325175)) (node (lf 1827033) (lf 7748524306153106620438) (lf 1827033) (lf 1827033)) (lf 3211591))) (node (node (node (lf 22541129293829) (lf 6715317483540607893520) (lf 22541129293829) (lf 22541129293829)) (node (lf 11879653513) (lf 9298122879135705120814) (lf 11879653513) (lf 11879653513)) (node (lf 44535388872717) (lf 7748308125674411048968) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846315699) (lf 9224263840848648126502) (lf 16846315699) (lf 16846315699))) (node (node (lf 113261375897743) (lf 7379454317788934766616) (lf 113261375897743) (lf 113261375897743)) (node (lf 133603213615283) (lf 88520753422358) (lf 133603213615283) (lf 133603213615283)) (node (lf 14564368595) (lf 6567779557548658819084) (lf 14564368595) (lf 14564368595)) (lf 1056895)) (node (node (lf 100615985504407) (lf 7379409283991684235292) (lf 100615985504407) (lf 100615985504407)) (node (lf 11585104751533025091610) (lf 801729254424723478) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869853) (lf 8707664921597154050062) (lf 6241869853) (lf 6241869853)) (lf 3326245)) (node (node (lf 34636696870927) (lf 6715425577628246376478) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548473) (lf 945853789087875122) (lf 1548473) (lf 1548473)) (node (lf 1941733) (lf 738675008666370074) (lf 1941733) (lf 1941733)) (lf 3342675))) (node (node (node (lf 900812294652502148) (lf 7527046280379342618640) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12684992677) (lf 8043735278220454035508) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323533) (lf 8707601867903835865096) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114751191) (lf 8707809056576439468082) (lf 17114751191) (lf 17114751191))) (node (node (lf 7674638256168252850312) (lf 7600842268271616311320) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622771) (lf 1157554855733985288) (lf 12416622771) (lf 12416622771)) (node (lf 119311441649815) (lf 7748434228663000907788) (lf 119311441649815) (lf 119311441649815)) (lf 3326211)) (node (node (lf 12416393353) (lf 9297933718055750565916) (lf 12416393353) (lf 12416393353)) (node (lf 4094074925) (lf 1157522971104264218) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1125977980356378638) (lf 1826911) (lf 1826911)) (lf 3457327)) (node (node (lf 1319071) (lf 9297996769550045495326) (lf 1319071) (lf 1319071)) (node (lf 1459208065542299652) (lf 141300398407748) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 136355549839560) (lf 882790196742488090) (lf 136355549839560) (lf 136355549839560)) (lf 3260781)))) (node (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682631049348) (lf 7600869298665473605672) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13826064583) (lf 5239505895649074839560) (lf 13826064583) (lf 13826064583)) (node (lf 139104127590573) (lf 7748515306650433257508) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552868493) (lf 6715317487938654404632) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745419407) (lf 8855419042361449857082) (lf 11745419407) (lf 11745419407)) (node (lf 7583965201) (lf 945830695921139720) (lf 7583965201) (lf 7583965201)) (lf 1702429936633724986)) (node (node (lf 12147957893) (lf 7379535382582227583000) (lf 12147957893) (lf 12147957893)) (node (lf 12282290327) (lf 1157554856002420748) (lf 12282290327) (lf 12282290327)) (node (lf 14564384969) (lf 675618016813301774) (lf 14564384969) (lf 14564384969)) (lf 3440913)) (node (node (lf 120409073885339) (lf 7527172387765978988572) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 945846092506480676) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 7748380190965030502422) (lf 778333) (lf 778333)) (lf 3440961))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1543626759) (lf 1543626759)) (node (lf 97318121824421) (lf 7527172396562072010796) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502125705) (lf 7231763262812585050120) (lf 119310502125705) (lf 119310502125705)) (node (lf 1974385) (lf 7748434242956652068902) (lf 1974385) (lf 1974385))) (node (node (lf 43432789811215) (lf 7822131139562495524888) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686313) (lf 9372081013107238862932) (lf 11879686313) (lf 11879686313)) (node (lf 120410953392339) (lf 7748308127873434304524) (lf 120410953392339) (lf 120410953392339)) (lf 139105067049149)) (node (node (lf 47830836387863) (lf 9298086838244058185752) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622761) (lf 1157540562485264398) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 738668411596603406) (lf 14832853147) (lf 14832853147)) (lf 3277083)) (node (node (lf 10478164998020239958028) (lf 6862945487022662680606) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9371806279240076607646) (lf 945847192018108454) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810649) (lf 8707809041183276679190) (lf 1810649) (lf 1810649)) (lf 3391821))) (node (node (node (lf 40134926082057) (lf 7895909104260166680592) (lf 40134926082057) (lf 40134926082057)) (node (lf 1425580) (lf 9298239972726016966702) (lf 1425580) (lf 1425580)) (node (lf 12249052440094493409292) (lf 6051225685288554807304) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8120868917) (lf 1062940778907402278) (lf 8120868917) (lf 8120868917))) (node (node (lf 44531361898505) (lf 7895963151853741735960) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213598867) (lf 725162012505718792) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832804037) (lf 8707601870102859120652) (lf 14832804037) (lf 14832804037)) (lf 2105599)) (node (node (lf 819742003801809042) (lf 8043492070646436053020) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 138001528610995) (lf 1157533965952270358) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389369933) (lf 7748515294555805351950) (lf 8389369933) (lf 8389369933)) (lf 3309863)) (node (node (lf 52228882882575) (lf 8043591150937750011934) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515697) (lf 97867340300338) (lf 1515697) (lf 1515697)) (node (lf 15906676901) (lf 7748380193164053757978) (lf 15906676901) (lf 15906676901)) (lf 3359067))) (node (node (node (lf 1812062219) (lf 7379508356586416799760) (lf 1812062219) (lf 1812062219)) (node (lf 15906349229) (lf 9298239976024551850036) (lf 15906349229) (lf 15906349229)) (node (lf 1695823) (lf 7231871349203642138632) (lf 1695823) (lf 1695823)) (node (lf 139654621708470) (lf 7748524331441874059332) (lf 139654621708470) (lf 139654621708470))) (node (node (lf 1466515) (lf 9150368770466037219352) (lf 1466515) (lf 1466515)) (node (lf 12685058213) (lf 725157614727577612) (lf 12685058213) (lf 12685058213)) (node (lf 14430134471) (lf 7305793435686459179020) (lf 14430134471) (lf 14430134471)) (lf 3482023)) (node (node (lf 32437673631771) (lf 8043564128240474112028) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107757) (lf 945844442769276954) (lf 8389107757) (lf 8389107757)) (node (lf 6376087583) (lf 7231817313704694988822) (lf 6376087583) (lf 6376087583)) (lf 3195187)) (node (node (lf 1351717) (lf 8043681222930297585694) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 1157554859894734918) (lf 112713432342661) (lf 112713432342661)) (node (lf 136355549610152) (lf 8707809043382299934746) (lf 136355549610152) (lf 136355549610152)) (lf 3342703)))) (node (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012546469894) (lf 8043618178033072422952) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 44535120453701) (lf 6124949611188743929864) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135039063399366828) (lf 7748524313849688014884) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 918820095555379332) (lf 7895909108658213191704) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288719377) (lf 9298239979323086733370) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 6051171644292049518604) (lf 14027448465) (lf 14027448465)) (lf 140204578660539)) (node (node (lf 14295474309) (lf 7600959361861928157208) (lf 14295474309) (lf 14295474309)) (node (lf 3825655849) (lf 725162012908371982) (lf 3825655849) (lf 3825655849)) (node (lf 16711885013) (lf 6567734522651896659982) (lf 16711885013) (lf 16711885013)) (lf 3162391)) (node (node (lf 837756402579759250) (lf 8043735265026314502172) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341871) (lf 90170758905892) (lf 8523341871) (lf 8523341871)) (node (lf 761945) (lf 7231925400095752077334) (lf 761945) (lf 761945)) (lf 3547567))) (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (node (lf 11879653543) (lf 9298239971626505338924) (lf 11879653543) (lf 11879653543)) (node (lf 13490495625) (lf 639585921259388936) (lf 13490495625) (lf 13490495625)) (node (lf 111225898279995991998988336) (lf 7305793449980110340134) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 81605370723237347941498886) (lf 9150296712871999160344) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16174686377) (lf 9372026973210245202010) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970954121427) (lf 6125012663782550487052) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1153060608667254972)) (node (node (lf 47832447049751) (lf 9150548914451132366872) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622825) (lf 141296774529038) (lf 16711622825) (lf 16711622825)) (node (lf 16846119123) (lf 7305658328797149446158) (lf 16846119123) (lf 16846119123)) (lf 3440925)) (node (node (lf 12684861581) (lf 8043537107742221467678) (lf 12684861581) (lf 12684861581)) (node (lf 1056829) (lf 141298385141798) (lf 1056829) (lf 1056829)) (node (lf 1777873) (lf 9224434968838395494422) (lf 1777873) (lf 1777873)) (lf 3359055))) (node (node (node (lf 110512261111941) (lf 6862900443329807499280) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403915789) (lf 7379517383576880857140) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513101) (lf 7305604282303086018568) (lf 15906513101) (lf 15906513101)) (node (lf 204517216518196) (lf 7748515314347014651954) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 82209907429036952849072140) (lf 9297915701458217795608) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089973376620322962) (lf 747686057956655112) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48934106587159) (lf 7231871351402665394188) (lf 48934106587159) (lf 48934106587159)) (lf 3162371)) (node (node (lf 963870386419851410) (lf 9371657643955939688476) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 138001260109979) (lf 88520753266710) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853197) (lf 7748524301755060109326) (lf 14832853197) (lf 14832853197)) (lf 3522857)) (node (node (lf 8191210140627843104918) (lf 8043600158137004769310) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105521) (lf 891820489163980868) (lf 2105521) (lf 2105521)) (node (lf 581671) (lf 7231925402294775332890) (lf 581671) (lf 581671)) (lf 3408225))) (node (node (node (lf 42332338626565) (lf 8043618164838932889616) (lf 42332338626565) (lf 42332338626565)) (node (lf 8707709976289488437388) (lf 8043618185729653817398) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 747672312316477448) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 8707809066472044118084) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 7379508360984463310872) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 693631317086257164) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038103) (lf 7748524300655548481548) (lf 14967038103) (lf 14967038103)) (lf 3211529)) (node (node (lf 32437673615371) (lf 7896026204447548293148) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107357) (lf 88521021702170) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 9224065673668950442006) (lf 8523604047) (lf 8523604047)) (lf 3391797)) (node (node (lf 1315079681179164676) (lf 8043699237328807100446) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1026932878649892996) (lf 1157562556476244038) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129722466349) (lf 7231871364596804927524) (lf 62129722466349) (lf 62129722466349)) (lf 3457393))))) (node (node (node (node (node (lf 1204357) (lf 3309941) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 9150566932148176764958) (lf 99517145063557) (lf 99517145063557)) (node (lf 5839069255) (lf 1126015366369067090) (lf 5839069255) (lf 5839069255)) (node (lf 1639378441399271468) (lf 9224119724561060380708) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 42333143932933) (lf 8043744265628499492880) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026049777679) (lf 8043744286519220420662) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966972559) (lf 8707664918298619166728) (lf 14966972559) (lf 14966972559)) (node (lf 69827377979483) (lf 945864780781600838) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12147957907) (lf 7600878297068635340824) (lf 12147957907) (lf 12147957907)) (node (lf 12416639155) (lf 1157516373094875148) (lf 12416639155) (lf 12416639155)) (node (lf 8120901719) (lf 6051207674188580175886) (lf 8120901719) (lf 8120901719)) (lf 3162383)) (node (node (lf 10404368998033204142090) (lf 7822257242551085383708) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12684992669) (lf 1157516374705487908) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 7748371183765775745046) (lf 14967070879) (lf 14967070879)) (lf 3506487))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (node (lf 12215238823) (lf 7822347321140702724136) (lf 12215238823) (lf 12215238823)) (node (lf 12101460473106039078920) (lf 630578722004631560) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7584210991) (lf 945846089083928612) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 6420178589958019465240) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 9371900864724097204300) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 7748272099076415275020) (lf 16174948497) (lf 16174948497)) (lf 1135045111048782010)) (node (node (lf 954862087519273106) (lf 9150485864056349065240) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 3825541145) (lf 747686058359308302) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 693632415322816526) (lf 1794139) (lf 1794139)) (lf 3424537)) (node (node (lf 1286173) (lf 9371927859933582409756) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 1157522971909570598) (lf 17114325179) (lf 17114325179)) (node (lf 1056849) (lf 9224173760060007530518) (lf 1056849) (lf 1056849)) (lf 3293509))) (node (node (node (lf 40133315338247) (lf 7895891089861657165840) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716168319113) (lf 7822320302841473335342) (lf 101716168319113) (lf 101716168319113)) (node (lf 1786060) (lf 6567716504954852261896) (lf 1786060) (lf 1786060)) (node (lf 1990867) (lf 7748524314949199642662) (lf 1990867) (lf 1990867))) (node (node (lf 113260302041231) (lf 6641584554839210524696) (lf 113260302041231) (lf 113260302041231)) (node (lf 168229171806259) (lf 9372081028500401651824) (lf 168229171806259) (lf 168229171806259)) (node (lf 1744981) (lf 8707556834106585333772) (lf 1744981) (lf 1744981)) (lf 17114816735)) (node (node (lf 10256777044239291965446) (lf 6420178592157042720796) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 67623924949019) (lf 1157515274254319638) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869909) (lf 7231925395697705566222) (lf 6241869909) (lf 6241869909)) (lf 3227941)) (node (node (lf 17044242358287) (lf 8043555122140730982430) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564849) (lf 1157532868319674418) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 7305649328194964455450) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3227987))) (node (node (node (lf 756688309946753156) (lf 8043492064049366286352) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879686309) (lf 7822338320538517733428) (lf 11879686309) (lf 11879686309)) (node (lf 15906611405) (lf 7231862342004387381256) (lf 15906611405) (lf 15906611405)) (node (lf 17114800343) (lf 8707755013380910923826) (lf 17114800343) (lf 17114800343))) (node (node (lf 6493974569610265067656) (lf 6715398552731947221016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825639461) (lf 945844441561317384) (lf 3825639461) (lf 3825639461)) (node (lf 12617996333166656798742) (lf 9224119711366920847372) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3260675)) (node (node (lf 10330573028833030774792) (lf 6862963500321660567580) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124077) (lf 1157515274522755098) (lf 4094124077) (lf 4094124077)) (node (lf 16980353229) (lf 945833994456023054) (lf 16980353229) (lf 16980353229)) (lf 3506477)) (node (node (lf 270365) (lf 8043618172535514284062) (lf 270365) (lf 270365)) (node (lf 42336097181701) (lf 1157540566109143108) (lf 42336097181701) (lf 42336097181701)) (node (lf 16712081577) (lf 7305793443383040573466) (lf 16712081577) (lf 16712081577)) (lf 3539297)))) (node (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 810742502202318980) (lf 9372080983420424912926) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12027664488512367419398) (lf 1157562559026380908) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 139104396091565) (lf 801730901007810596) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 81000834017453136196747268) (lf 5829873772398985314328) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879702695) (lf 8043681238323460374586) (lf 11879702695) (lf 11879702695)) (node (lf 7583965261) (lf 882780301137838088) (lf 7583965261) (lf 7583965261)) (node (lf 1702429936701104218) (lf 9224435001823744327762) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 14295670931) (lf 9150404799263056248856) (lf 14295670931) (lf 14295670931)) (node (lf 12282388647) (lf 891801246301208588) (lf 12282388647) (lf 12282388647)) (node (lf 5973286937) (lf 7305586271203111387150) (lf 5973286937) (lf 5973286937)) (lf 3326223)) (node (node (lf 87421711769747) (lf 9150422815860589019164) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341815) (lf 882795697723179044) (lf 4228341815) (lf 4228341815)) (node (lf 17114587343) (lf 6567788570245471715350) (lf 17114587343) (lf 17114587343)) (lf 3350935))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1543577607) (lf 1543577607)) (node (lf 10920724715757726105608) (lf 9372026945722454507560) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 110514274869385) (lf 6051171642093026263048) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735119) (lf 1125990074984284196) (lf 8523735119) (lf 8523735119))) (node (node (lf 17043571204103) (lf 7379409281792660979736) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879702697) (lf 9372081009808703979598) (lf 11879702697) (lf 11879702697)) (node (lf 185823237144659) (lf 6124994649384040972300) (lf 185823237144659) (lf 185823237144659)) (lf 8389615709)) (node (node (lf 1237015) (lf 7896134288639582126104) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 1157532865903755278) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357961242) (lf 7305649321597894688782) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162395)) (node (node (lf 10478020867438799962124) (lf 6420223629252828135454) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819226783) (lf 1157532867514368038) (lf 12819226783) (lf 12819226783)) (node (lf 1827025) (lf 8707754997987748134934) (lf 1827025) (lf 1827025)) (lf 3342663))) (node (node (node (lf 40133315338245) (lf 6862891436130552741904) (lf 40133315338245) (lf 40133315338245)) (node (lf 6789194545579406164104) (lf 9150566940944269787182) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928820162573) (lf 8707538817509052563464) (lf 59928820162573) (lf 59928820162573)) (node (lf 16309182643) (lf 8707809049979369701414) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 7527028270378879615000) (lf 1187857) (lf 1187857)) (node (lf 133602810945683) (lf 725156514947497992) (lf 133602810945683) (lf 133602810945683)) (node (lf 14832804051) (lf 7231862344203410636812) (lf 14832804051) (lf 14832804051)) (lf 1056893)) (node (node (lf 118208171548823) (lf 7526983236581629083676) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107379) (lf 1157522970835828758) (lf 12685107379) (lf 12685107379)) (node (lf 6241820749) (lf 801718806379905038) (lf 6241820749) (lf 6241820749)) (lf 3162407)) (node (node (lf 52228882915343) (lf 6862999530218191224862) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548465) (lf 1157540564901183538) (lf 1548465) (lf 1548465)) (node (lf 1876165) (lf 6567788572444494970906) (lf 1876165) (lf 1876165)) (lf 3391829))) (node (node (node (lf 900812294652559497) (lf 7600833256674315042832) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11611185293) (lf 8855392017465150701620) (lf 11611185293) (lf 11611185293)) (node (lf 121509793800333) (lf 738665113061720072) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309215415) (lf 945853785665323058) (lf 16309215415) (lf 16309215415))) (node (node (lf 7674638256168252833928) (lf 7822203197156533583896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058227) (lf 88519813742600) (lf 12685058227) (lf 12685058227)) (node (lf 14564384919) (lf 8707664920497642422284) (lf 14564384919) (lf 14564384919)) (lf 3350935)) (node (node (lf 14563877001) (lf 9371720694350722990108) (lf 14563877001) (lf 14563877001)) (node (lf 4094074909) (lf 882794047985975322) (lf 4094074909) (lf 4094074909)) (node (lf 6376087639) (lf 6051225692985136201750) (lf 6376087639) (lf 6376087639)) (lf 3211569)) (node (node (lf 1319069) (lf 9371783745845017919518) (lf 1319069) (lf 1319069)) (node (lf 1459212463588810756) (lf 1126007669787672644) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 136355549839528) (lf 7748524308352129875994) (lf 136355549839528) (lf 136355549839528)) (lf 3309933)))) (node (node (node (node (lf 4630814725) (lf 3162491) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 7896017203845363302440) (lf 1368103) (lf 1368103)) (node (lf 14362935495) (lf 5534653800828964536328) (lf 14362935495) (lf 14362935495)) (node (lf 130307497500845) (lf 8707745998485074772004) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 6862891440528599253016) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226767) (lf 9150566947541339553850) (lf 12819226767) (lf 12819226767)) (node (lf 14027448525) (lf 1062924286232985608) (lf 14027448525) (lf 14027448525)) (lf 140204713140467)) (node (node (lf 14295441541) (lf 7600896311467144855576) (lf 14295441541) (lf 14295441541)) (node (lf 7010591510958326464662) (lf 88520082178060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885015) (lf 9224047654872394416142) (lf 16711885015) (lf 16711885015)) (lf 3457297)) (node (node (lf 120407194820755) (lf 8043681221830785957916) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228309023) (lf 1157540563961659428) (lf 4228309023) (lf 4228309023)) (node (lf 778329) (lf 8707610882799672016918) (lf 778329) (lf 778329)) (lf 3473729))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335525) (lf 9371864818334892130348) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512009) (lf 7305550239107557474312) (lf 13490512009) (lf 13490512009)) (node (lf 62129856946257) (lf 8707664934791293583398) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 43433863553039) (lf 7895918115857467949080) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686289) (lf 9372026971011221946454) (lf 11879686289) (lf 11879686289)) (node (lf 120410819158163) (lf 8707538819708075819020) (lf 120410819158163) (lf 120410819158163)) (lf 1153060609606910140)) (node (node (lf 30238247673863) (lf 9371873814539030609944) (lf 30238247673863) (lf 30238247673863)) (node (lf 12416622745) (lf 1062938032275816462) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 9224110705267177717774) (lf 14967070931) (lf 14967070931)) (lf 3293467)) (node (node (lf 10537361549) (lf 7379454321087469649950) (lf 10537361549) (lf 10537361549)) (node (lf 516157) (lf 1157540564095877158) (lf 516157) (lf 516157)) (node (lf 1810641) (lf 945838392502534166) (lf 1810641) (lf 1810641)) (lf 3457357))) (node (node (node (lf 79791760605864921497911300) (lf 8043483056850111528976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1523884) (lf 9372026949020989390894) (lf 1523884) (lf 1523884)) (node (lf 12249124504285802504204) (lf 6125012661583527231496) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 8389304373) (lf 9224434977634488516646) (lf 8389304373) (lf 8389304373))) (node (node (lf 44531361882121) (lf 8043537104443686584344) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089973376620331187) (lf 1157507576733286408) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 990910679573217476) (lf 738667312084975628) (lf 990910679573217476) (lf 990910679573217476)) (lf 2105597)) (node (node (lf 963857191877664914) (lf 8855148809891132719132) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16845889723) (lf 945844442500841494) (lf 16845889723) (lf 16845889723)) (node (lf 6241755165) (lf 8707745986390446866446) (lf 6241755165) (lf 6241755165)) (lf 3424553)) (node (node (lf 122608365592719) (lf 6863008537417445982238) (lf 122608365592719) (lf 122608365592719)) (node (lf 1515681) (lf 141299190448178) (lf 1515681) (lf 1515681)) (node (lf 15369543845) (lf 8707610884998695272474) (lf 15369543845) (lf 15369543845)) (lf 3391835))) (node (node (node (lf 1155085) (lf 7379517363785671557136) (lf 1155085) (lf 1155085)) (node (lf 15906218125) (lf 9372026952319524274228) (lf 15906218125) (lf 15906218125)) (node (lf 61028197523471) (lf 7305658325498614562824) (lf 61028197523471) (lf 61028197523471)) (node (lf 136355683942582) (lf 8707755023276515573828) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 1728659) (lf 9297942723055982067736) (lf 1728659) (lf 1728659)) (node (lf 846777897163571364) (lf 1157503178955145228) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 118211661586583) (lf 7748515293456293724172) (lf 118211661586583) (lf 118211661586583)) (lf 3514795)) (node (node (lf 50029859676187) (lf 8043591149838238384156) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107741) (lf 1157540563290570778) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 7305604289999667413014) (lf 6376054863) (lf 6376054863)) (lf 3277107)) (node (node (lf 29140078370853) (lf 9150485867354883948574) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 108862456578118) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941613) (lf 945840591525789722) (lf 1941613) (lf 1941613)) (lf 3375473)))) (node (node (node (node (lf 13221568645) (lf 3244411) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 7822320299542938452008) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964805) (lf 7231754255613330292744) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080994217999302828) (lf 8707755005684329529380) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 918828891648401540) (lf 8043483061248158040088) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703087) (lf 9150539933640156676168) (lf 7583703087) (lf 7583703087)) (node (lf 14027432137) (lf 6124958620587021942796) (lf 14027432137) (lf 14027432137)) (lf 138005018534075)) (node (node (lf 14295670941) (lf 7822320290746845429784) (lf 14295670941) (lf 14295670941)) (node (lf 3825655833) (lf 1157507577135939598) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 7231817309306648477710) (lf 14564368537) (lf 14564368537)) (lf 3211543)) (node (node (lf 981871590655615122) (lf 8043744272225569259548) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341855) (lf 141298250924068) (lf 8523341855) (lf 8523341855)) (node (lf 761937) (lf 7305712376390724501526) (lf 761937) (lf 761937)) (lf 3178821))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335497) (lf 9372026947921477763116) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027399305) (lf 9224011622776840503304) (lf 14027399305) (lf 14027399305)) (node (lf 13577380161132323012656) (lf 7748515307749944885286) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 81605370723245044522893318) (lf 9297870665461944008728) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1466419) (lf 9298276025712291807322) (lf 1466419) (lf 1466419)) (node (lf 981902380739747986) (lf 6567734521552385032204) (lf 981902380739747986) (lf 981902380739747986)) (lf 2089087)) (node (node (lf 47832446984199) (lf 9372026936926361485336) (lf 47832446984199) (lf 47832446984199)) (node (lf 16711622809) (lf 1125988427059118094) (lf 16711622809) (lf 16711622809)) (node (lf 14698569883) (lf 7748380186566983991310) (lf 14698569883) (lf 14698569883)) (lf 3473693)) (node (node (lf 14832345229) (lf 9150341752166807830558) (lf 14832345229) (lf 14832345229)) (node (lf 466993) (lf 1125991177113255974) (lf 466993) (lf 466993)) (node (lf 2105561) (lf 1125982378402889750) (lf 2105561) (lf 2105561)) (lf 3408207))) (node (node (node (lf 92919001391241) (lf 7379409277394614468624) (lf 92919001391241) (lf 92919001391241)) (node (lf 11068316686594672459788) (lf 9371765743541136310324) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432077) (lf 7748326140072920563720) (lf 14027432077) (lf 14027432077)) (node (lf 204517484953652) (lf 8707746006181656166450) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 82209907429036952849072136) (lf 9371702677753190219800) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1482805) (lf 801729253485199368) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 7305658327697637818380) (lf 52232641470487) (lf 52232641470487)) (lf 3187075)) (node (node (lf 1253401) (lf 6862945485923151052828) (lf 1253401) (lf 1253401)) (node (lf 16845856923) (lf 141297311399958) (lf 16845856923) (lf 16845856923)) (node (lf 16980353243) (lf 8707754993589701623822) (lf 16980353243) (lf 16980353243)) (lf 3375405)) (node (node (lf 8191210140627843104910) (lf 7379535385880762466334) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105505) (lf 1157533969039278148) (lf 2105505) (lf 2105505)) (node (lf 16711983305) (lf 7305712378589747757082) (lf 16711983305) (lf 16711983305)) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 9297996761853464100880) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 7822320307239519846454) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 9224119709167897591816) (lf 14027448463) (lf 14027448463)) (node (lf 1693423836756377656) (lf 945863681269973060) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 12013756563) (lf 7600869289869380583448) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680279) (lf 1157509776025010188) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430036119) (lf 891789699415851020) (lf 14430036119) (lf 14430036119)) (lf 3326217)) (node (node (lf 50029859659787) (lf 8043600157037493141532) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091067) (lf 141297579835418) (lf 16980091067) (lf 16980091067)) (node (lf 8523603999) (lf 6125057705276382412822) (lf 8523603999) (lf 8523603999)) (lf 3424565)) (node (node (lf 1315079681447600132) (lf 7896134291938117009438) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1026937276696404100) (lf 1062964971585765458) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 68726792233005) (lf 7305658340891777351716) (lf 68726792233005) (lf 68726792233005)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p29645 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bc6160838f1dba0baa775c5cd0b953b9e0f887090b7e147c291812b136e3b7e1c082b507c1385e2e8821492630f2405381db075e16b42c385910e1223cc05b893099e707b40ec4b8b8792029c0ed83a5075e16b42c887091447245c05b88e8907726d419d88ac903f1d041e086f70f31206e46e872f1445205e40b81d907c2228c2df8708902f07b40f888a28fd3272c39788a68faf159c35e47c18a3e1c223dfc2f102451ef611a83e08e5f07c429181708e1307c40b845a183da0e940ec45998d5a1c720d6c59905fa06b402581c70b420034384471d8006063434987370fb2208a384c5db19e116861a385a08b330bf40d6804d009600342cc81c70e1219146794599835a0bf4026804b038e0044006800f0b321c2618085a10ea61b7e1a086c584fe09622d0c0010602050438f86e30eea0b1a2cccccd19d2175c2e5457d86ee3bc22bbc00b001115c6404870a85fb002c77241ad819e06b414382fc8a5b137c26e85a889c703dc004447b906e1e2a17ec1a70022003c005809b013a09bc17e430386b6096217ec4651c3106b617e8377077a003c00681eb01a6013402581c70ea62e2c06a80cf0022002c0018001035a02fc38386df0fd2176c0d384e30aed06b60d380cf0022003c0058577035a0bf41bb83bd0a9a05ec026804b038e1d4c18180d503d600042be87e90dbe1c7440b81430bb617742b8847b0f7a1efc3e086fb0de21bd43ed87d7107616a436284dd0d2214b22bec2fd06ee0ef40e3800f001a07ac069804d00961d4c5c580d50022176c27142fd835a1534007800d03d6034c026804b038e1d4c5c5830305fa069c77885a1036a1bec39d87bd0de21e4c77586d3038e033c008800f0016000c000857d017e1c1c36f87e90c0615da2bec59901aa206a0d6c00f001a07ac069804d0096071c3a98b8b034e035406780110016000c00081ad017e1c1c38486df0dc61fa4398818d06d2176c40f457781360274137827708ca385a0d6c475001e00340f580d3009a012c0e387531716069c06780110016000c00081ad06d20ddc0c6872f0e621b7c37187e90e3e050c26c85dd1dbe026c13782771c3e3b9c20941ad801a07ac069804d0096071c3a981ad01aa000c00085a10df61ef42be818d0e621b8c38f81430aee206e2ed8ef48afb00340f580d3009a012c3a985a10df620d43de878b05fa0c0c77882bf01aa0d242ed8753060600042be868f10361b8c38f81430aee3bd62ee847a8afb1b342be86c49de71b3436245a18e721e442d04ef18d9e15641e081b50f263bbe415873a9ddb1b4c31f8ee387821ff43ff879697170dcc12f87610eca1bc437a87930e7e16862d08eea835b069c0e3804b01a603540f580cf00220034007800b00023bb40d6828717160c040a0871d0e3e1b7c37187e90eea0b1c1a1881f903e026c13782771c55207e40f86cf0da6180a5c5c1a70016003c00880cf0136027413784651c11207e2718559036a1cec39f86f10dea1fe43db863f08aa1812271c6070c06155c22a863f0f6a20ac3fc440b8f8e09ee404881e835b071c77681a700960134067800f0016000c3a983011716138c1b48377035a09ec0c6840b013609bc13b8e0c8817002c067804d00961d4c18080d5000600042ed85dd081602fc38386df0fd23b7e303844b0139102e008800d001e002c00084750ae2102c26c81430e3a1b7c3f4860708aa11ec77187b28817026c1378e091c1610b4209427b809a012c3a98301019e003c005800300021cbc39886df0dc61fa4384871f017e050c23a840b09b2026c04e827b0896181a5c5cb8b103309bc04d44e3809a012c0e3875306023bb40d380d301aa07ac0678011001a002c77587910f261e5c37d86f10dea1f4c39d87fd036a16542ce854d0aa6155c2ac8edf0002138c30381430fd2206438e4eed834e033c005825b01353bae17e830307813ba632485ca9dcf10b470b4ee581ea0022771c8370f7909ee20c8e6704f6382a3e5c4b10dd71f2c32f86eb100d3b8632482dc9dbf0274232846b1cbd138e2ed85dd0c7e138c30084b10fd220643e14edd8efa1dfc37886f30f261cf41e085a18b4206d23a9c001043a05043a987218fe61c8276dc5b90b62040c07f85429db3170c2dc8009003e3b5e00c84729dab0f741e9802b004a09f2757c6471d5d1b9637280049da73aa439946e9800a1bac3744ed1838e063405f87311d6720743844ea5804e00223d6c7ad103a1f123a6c6d70daa1d3432286a08e9b1b5c36a8ea51d9e1724351835b1d651bbe377874c9d9f19142e54ecd8db61b5c75d4ecb804a11942004ec98f3e1f0a75fc6db0dae3afa74dc0051d3607fa763c6530ca23b161628eb509613b0e3ec87ca9d831fcc3e44ebf84e21872752c6451d493af607880089d77118c30d4ea59d4a149c36c86d70daa1a8c1a08ebb05f219d275dc6d90daa19cc26c8eb71d73176c6024eb789660b1c75ac7cb0fb21de2752c64b1d493ace2ed8bd69d6300940044eaf8db21b541ec83cb0ce619d427c83169d5b1dcc3a1c8190e853aae17282c48e03206438047778fe61dda754c8090dc93a9e00b81fa9d4b176c2ee8ea317f11e7e40c879e9d471b6436a84f50ce53a8607180c89d3f07f474ec0051d371d0c40c86dc9d3320743d64e978ce60c442804e958bba176c5fc4e93903a1d42748c4d90959) (q (ReplayFast.packedGroup 6 0x4406a80d3009a013c0b981ad06aa076445488af1146223c00589f706c60e1c1c581bd114a22fc22c88b10ece0fcc32b88b48ecf333c2f1821488b315542ff826584ca11643b387b98fca1ee24fbc1eb01a6012c0e381ad00820134027817306aa07644548f0d111e07bc45788a3025e0f8415a82bd055e229445d87e9016e22cc361875f038615942b588b51263195c45f475f83de06fc49846c38da60db4006800f000600042b685830b1e22e4460839d0c5627dc0a0871f0dc61cc40c2868d04be1b0c4d6875e93ef0c6c4e1c3c11de626be3c889ad906e20d2498c4991152171c290851b117a226e32a88b491271cc441dc81d0e3d0766020800f03d6034c025804f02e6071c0d68355025e029c0f681d903b60eac1d783b317160e342c883950ec61d9436682fd0efa0fda3e8c8eb016e24723dec227049d1df6085857685fb0d9418d82c107820bf4175476591f202dc49b476391ce02dc48343f791ca02dc47f4395912602dc44d4355825e029c0f887090b5a147c291852503b627c44fb894d022219544e842fd8efa20ac3c941ad838e05cc097804b009a034c0f580a7001a003c17e8685035a0c641e283cd19e60d544518335065e22a4455836f1de220ec1b082bf05d61dfc76e86f3072a1d8c453825f04a222921aac3cd078a0c6419b833b06623bd44da89b313620d841b782bf05d61dfc76e86f3072a1d8c4d7825f04a226b20d6c2fd035a071c097804f0096013406980d503d600440068041001624c41fb88a3138622bc34281a700220034007800b0f7a0f0c3e88765199e0d5409289f981ea0bda3b2c7d107960f0c34281a704020bc44528765024a0d546748cdd068e22b43ebc3a10746089a3e8c3cb07861a140d3812d0fae0d543e847bd8022003400789f90f7a0bbc1bc82f5115a0d1c66647bd9dce1ef24fcc1a700220034007800b0006048c09680f501ee131c4fc8ce3199a334c782c3471dff14ac77dc4b11c2f06343e3873390121cca671c26d1c2d27e678787bd8f7a22924e1c041009604bc49881c7009e002c0068011019e07ac06a804d05fa0fdc45788a3034e270c00480f51df50d561e583c309aa0d5435c8377117d270e0d3812301ee3c1404e481787e602721fbc685025e1c2477f85b50b7e147c2918525102e27c44fb83c30d7219444fc43858b9e0ffa185c20101350bf60d681a7038e05cc097804f0096013406980d503d6029c008800d001e002c17e830b078a0f341ec8cf3070a228c457833511520dbc3eb823707ee333a3ebc8a906de069c66e83f786aa04b21c2c33706760cc477a89b5070a083c1128cca870b0fdc1c28cca87ef084c2eb8cdd070b0944110430b85fa06b40d381c7025e013c025804d01a603540f58011001a003c020800b12620e141e183cb06163bfc45188af138622941fb876586e603d408788b50aa606d439f86f50eca099417b8209047617dc66e84010bd21f5c45d85fb117d270e4e1820119b2338c66549c3838e04bc77f89c3115d338e1ab829304b1270e454836f07960f0c0d3812d06aa3c2a3e8c23b199d0d5626a83f31162155c0da873f0dea1edc22c85f70d7a22fc2fc85e911750c2e0058041001e003400881eb01aa034c026804b009e06b417e812f12620e141e181a7038e1f4445188af06aa048c18581a70246049417b82090476229466e83f30bd222c445d85fd0c3e338a185c2f119b20c2c6654355809601040978931038e0134005800f001a00440f580d5009e0bf406981ad070a1f44451835504023364665830b1df10d56020804b025e24c40e3800b001e003400881eb01aa013402782fd01a606b41c287d1034e048a185c3550616193416e47d1834e04bc38485030a3e148c2928519025626dc4f989f113ee154c3688f0713860dcc3e84f07878e0f0c1008ccf04fa0ffc30b83fa870b069c0e3812f1e0e3bfc45188af1e2622941b987bd07ee0e1445f8559036a335639f86f50eca097a1fbc8a51c2e333c09683f707e617a466a47bd86e622bc12f87650dea1cfc0da85530aae156445a88b1117e0fcc36b8ccf16161ef466e4f139dfe22bc77388a91e1e0e2445f86531e2317ac45e4f0f9dce3c3c15a83e1160a08ec5804f0f91523c3636b86d9117e194c45e4f07834e205c4518f07114a0dcc45781a7024a097c3b286f50e7e06d42ab88b107e63c2e667823b19b9335645888bb0bfa187c66a4f098bae0852783c1231dcf0ad41c0820116072c0c58083e0902f069c09787091dce140c28f85230a4a14644e189f313e227dc1b985530da21f460da873b0e7a1bc437987dd0fa214b426542fd834e071c0b9812f009e012c02680d303d6033c053800d001e010400582fd0aee026c04e881706320f141e683d919e63c1c4518335065e22a44558ef11076094413b88a7072a15f43eb88be9de30dbc7784f07866e0cec19f89bf136204244dcc6551371205e06781a7013a026c0538931102e0f1c77f88a304de093c14982271e070e8412c4817834e05cc134827304de205c78088af0bc63c0c2e5864b1df23c16096851b0ac60fcc26b4f0397422e8c1f04f0183e21c242df83e09dff1c2408381090a46149477ec9d113e219544fb493182e6029c0f681d902e62e2c0bd89309df7026c77cc20107020bda77bc33502453bd61b48319066e0cec19889b11366) (ReplayFast.packedGroup 6 0x15dc3b2818f035a012c02680cf00220034007800b01ea03dc38f8751198232fc3718753076204bc2f5843b085a19e42c485008ea71f443ea471f8aee03d41c682df06161d940d6804b009a0044006800f00161d4c65d8cbf0dc61d8c13f871e8ec71d8c3e8c301044e32f23a9c0cf0ea3026c04e820108ca37121fbc8b3016623b21cac79307810e3618583cb07920e342bb8765035a012c02680d303d60044006800b01ea04b428d83f719822bf465f84d50bd60e5424c85c70ada160c2c785890cf20e8437182e105c60f043c887930df61bc441a873b035e228444f88970d1a1b021cac1ad001a0fdc3b2857701ea32fc57e800f19760c2c025804d01a60e5413f83a90e3f1c7c11d8cbc87ef002c3b2812d001e004406781ad07ed0c2e2bb8765031e06b402580cf001a003c005875106161f4404d8cbb15f604bc07a8cbf05ea1f8c1f0430b96ce0c2c57f4751801e003400881ad0016033c1a582b504f21d9409683f3013a2bec57f8cbb04da0f8213ccb711b8a33045b782788e3f0c043a980b5120d1b8e00082f905861dd4371871f0ea20504059821d062632f21fbc817103237121cac38d03d60e541fb836f035e1cec378879307820c944dc47e3855e08d465e831706021f5645580b311cd1f461008b651dbd09e613c83e08ecb06b40978011001a003c020800b0e12147c29187650f1703cc00447658a5a033c104834b040a0ffc40c8cc08ad703cc0ce420986160822296c3851b890d2e04d8cbb1e123302104ccbb198208241ff418f835a04bc025804d01aa029c006800b0ad60d2c1e28cf3031e14b2297c6c1135e0f02296c12f014e07b41e281e10b2616342c385ab0ada0f641e681eb0eca224446f88d711aa1b342a681b10e721cec37d86f10faa1f74296852f0d0a1a1c35c88dc8ecb04bc05383c519e603cc77b434b8ad607b4097804b009a029c00587e3075e0d2c3c588c5016e1d94468478b869607b409780a700161e2c3b2c5910ec91e2e3f183b3075e0eac2b5804f00961f443c5858d11c51e2e1a581ed025e029c0058765831e076a1a5c7e307660ebc1d583a507960e342b581ed035a013c025804d01a607ac0068765119a224446f88cb119223143668369016e06bc46887390e76164424c86fb0de21e2c3c983c106420bec46d834b0a421a3434485c711ae157c46e47658fc60ecc1d583a507960f0c1c6856b03da06b4097804f0096034c0f580a7001a24543b285911446076a3b2c3b3075e0eac1d2838d0ec9245644c892b122a24143668369035e1ce439d86fb0de21e2c3c983c105f60d2c342868d0d12248c494855f0d71288e51180f30a36002c0924a238932171c00580f30346156c092476583d61d8c3e8876514460e543668369035e1cec378879307820c844dcc5eb126602dc47a47cf8f9e24aa498c0f302451f8e09780a7001633cc3f1818f831e0022471c5eb0cf122c632482da8fc704bc05381ed03c2164c2c685870b6216ac2b6856b035a012c02680d503d600343f188b11122237c46b88d50d9a15340d887390e761bec37887d50fba14b429786850d1a1a1c46588dd06f21ae2458c00f001a034c025812f035a15ac3f188b1014e33cc0f681e10b0e03cc0d148b5935a1ce2458c0a703da07842c885b103d60de41f082b5055e0e54458837319aa06ba458c8e1016e238a3f1c12f014e33cc07987e2903f1be43f347e3801615ac09147cf8d9a1d9a3dac21f062d1d9e48288fd03b224522b5c12f014e01042b583c519e61d8607985768ebf06c4361c5a90e7620ac3ee456b83da04bc38485ad0a4a14640f083ab076619e22a7ca9f14c629fc36882fc86ab151c1aa4545903e06ba12fc3c104be1e4c282c82b0ec1132e2a285610aca22e445a83558ade132a0ecc38f05f906b6026804b038e06b40ec80a7025e05cc1e28cf306aa228c19e88bd066a22a4447800b077b3b7444d4355866e0cec19f894304cb26c44df8113137107660e3804b0082013c0b981ad06aa0764005888f171609921dac1ef0ad202640e142658082003c006801103d60354069804d0096013c0b981c7035a0d540ec88af025e1d9c45484550fd202dc45983cb0786223c0f788a3076a22941b685e911761b0c3af81c30aca15a445a826511610ed63b383c3038e012c020804f02e606b41aa81d9111e07bc77388b5076a070c2b58930876b071c02581d90082003c00881eb01aa034c0278173035a0d5477388b5115e04bc3b384550fd202dc45984990796223c0f78003000206fc04c88b10a9e0ef43da83410fc623041da86cd05f2050438f86e30e62061c2b984cb116e14542c485c68997141425585a909961f7441587ce8fc712641e5838d075a163c45585c705fa148436888bc8f6b0e340018001115a06141d083a70e6222ac46086e306361b3438f83c102861e6428285790def1bdc3f185a888ab0e8c67188ac877b153c3b381d90082003400881eb01aa012c0278173038e06b41aa800300020ef41b288ad030a0e9c39888c10dc61c7c0a185050af216a43ee86f10f6a1152773c1c7009601040278173035a0d540ec888f00163b76086800899c70e341d483b1115623043bec6cd05f91d9e0e3804b0082013c0b981ad06aa0764447877d0ecd2e2e085800884cb153c2fe826493ef178c2004767838e012c020800f001a))) (q (q (ReplayFast.packedGroup 6 0x2d413c8905123a23f4493813d0da224843b382650372195448f41b98b120f640f785650a2606e424b85c683730f340f781b9038509e619e832f066a3b7413c831b073a0c64480865512790c6e19e833511fe24cc32a892c84f3136409e831911f619544874265832600220dcc251013d06c61978113014e09e43ea83f7036202cc09e88eb073a23c20d8c113035b0cf419a88a9077a22f2089c33706760cfc0d680b50362284c51081130caa287a0d8c33f06620cec19b83d90a46044c0d881b90636285c5168655145506e609e8a111432195450d41b19452285432a8a26835b0cfc19d833704c904460d7818f035a013c025804d01a603540f58011001a003c020800b0362044445180b3016a23144688b8b03710d562e88210837304bc46381b90dae1b6440d865311b506e646388cd05d606e446983250a42195446d432591a612640ea831b11ae0d5446a41b9919a146c0dc431b893207bc2c484110b8e11042b481d38b9e10020dcc8cd093207bc09785650b8e162446a813d11920ea40dc83e1055a083c0e981b7199e1344669842d09c233420e9cdc509a23724270842d1b8d06e64668363070e0e2c10788c31036116446783f303723712088c12f0e121cbc08881130a4a284c50f8655144106c60d7818f009e012c06981eb014e003c020800b0362074c45780b311d62e2c15781ef11fa0e3418d83e10dae1b644948653124d0c6e1c682af06fa0e2c49486cf05fa1d9a0e9c00b035e2e2c0e94319921204f449c42098b5211543ef41d98b521b044d687da83ab07bc26541d38082003c00880d501a6012c027818f035e06c40f580a70412074c0ea80b50636076428a85210a360c9418c8365127a195449c4365827a243c32a890883b30abc1b683c5093217ac1ce831903de0d94485893d0da2076448c837d0746140c1f04365827a243c23783650a071b5433c436583de0f841d883a31226240c1b2890d09971584371446f8716194c48843c5855e07bc18c8907078a17ac49986d103b2245c1be83e10dae194c49a43c587620e8c49b877d122d0db647f839d064b240409e88fb06330ea418c431b816604bc18d88e5064a148428d88f50caa23ba192c499016607540e981eb014e17ac47a86d1073a23c409e87d506da0c9436b865311ed0c960f783250b8d0db62b0856511e60d5447743258a0e0c9436885830b1e23cc47c836511d20f1415a88e106da0f043ca84558de6203c33f4365864a1b441b2439d89321624208848a8413002c020800f00220354069804b009e063c0d781b103d6029c4548209055e115418c88ab1e2206bc0f7818f0096034c0f5800f0da20764456837d07c21b5c32988be86330abc17ec21f0535082609781eb06361fa445485eb117a082428d889a841307bc4548f0d0bd622f4368849905fa22dc10483190996171a18cc3250da215b42c1858f117223041ce8319078a22b41b2c3650d1a14ba1e2c1ef06fa0e841f04319873a0c9436882b5057a229445d836d0c56270a17ec49903de162420885c7088215942b489f6841322a478685eb117a226c24c81ef0aca171c2c78678836304bc0f587090e5e044408981050a4a14640d880b303a60824157846f05fa0ea445887b485fb0c641e282fd0da22a8c09e8a8288df0df41d18f0085fb0bf42a7865515050f1653d813d15190c6652e813d14c908265238a430caa29220d8c12f0e12149408981110e5e3bf20d7c18f035a013c025804d01a607ac00681b1063206bc10488cd136e258419b833f03a6284c1e28a2084130c6419a833b067a23f445788990a06249a0d7c1b10632063c0d6804b009a034c0f58011001a003c0058209035e228c44880b303a62314175854506d20dcc465825111850bae36886d311b6179446c41af863207ac0678523066e0cc419f81af03a602d4175878b08de32ec66086fb8bae084a237c3d907ae02742378dc50a3f1744109446f893211bc2e3858f0b1219e2175ca1514520f144b141af928626c44df89b306de1b440d7873b0e7a1bc437987930efe0f0417f82ea8a07074c1e2c36f0da2151213cc0b7016a229a104c1b106760cbc19a83d5078a063c0d6804b019e029c008800d001e002c4988123025a03d4104809d197632fc3a98237053508261f982491b8906c60c781ad025e013c025804d01aa07ac0068041041206c446689b712c21c240ea85030a3e149450f8a210aa61b443af41b18412063c0d6812f009601340f580cf00220034007804100161cbc45180b303a6075405a88c511a204bc3978891114609e43c58afb15fe32ec6608afd0bae084c108852d05ea0ab446b83e10a9a0ec41d181b111be232c39c868d0df620d43604279825e1cbc3a8878b04f11d4624c83c907960ea4464813d11aa14542c484110b8e11042e784d51d9509e604d809d055a119413c471f87e61102371c5830b8d0c6e18d83f68a5b12642c1830b0b8e110c28d840084131d84104434b8b6216cc1f0431b816e02d43f4430b8ab6157420042098eca063c0d6812f009e012c06981eb019e0044006800f001615dc18588af0166074c475831b021e0824296431b86960e3447e889901ea0c6c096438d87620e8c1d487ce86370dbc0d7873b0de21e4c15782790f6a1354482831b0afa0f0449486cb0da60e2435e860f12490c2e1c682df0616) (ReplayFast.packedGroup 6 0x1b6456286510ca6047a0a5c6210ad22c5206bc0d701e61d4436d86d501ae05cc36c8ac507ba0f2c1e983d9077a04bc780893f0656144436b8ac706ee15640f386cb03661cec378835c81b300a400440d7877a04bc06c86db0daa16c41ef83cb03ba28341b28abd02ee15d457f814b127e1b5436c86db158a0cac28886d7158e0ddc2ac81e701b21b2c2e183df07ba06cc39d86f10e4a1f740b385a90082035c38f43658daa1b6c1b2814b127d0d9636a86db079616c41de812f07be077450686d7158e1b6456285b9026a04cc55b83650a5e194455984b50a8619bc351452f8daa1b6c36c8ac50dae2b1c3be86d50db60f2c2d883bd025e0f7c0ee8a0d0dae2b1c36c8ac50b7e16e409a8133156e0d9425a866f0b96194c26b8a770bae0b2429743bd8ada1b5c36a86db158e1b64562865314ee19440dc83bd156515b63b0801d0b7e16e43e8856d0fb700243eac0f709ad15b63b0843d0ad91f4636b86d50db62b1c36c877d15891f3e2eb83fe8adb1d84125856c8f930ddc3c9c5590f4d1d862e886d50db6170c1ee83df01b203bc44587930de21cec36b8ac706ee156436c8ac50bde1e9c03f8a3f04021d823d3c1e703691e4e36a86db03ce1b645628725029624fc288832b02c5036636b86d50db62b1c36c8ac501b21d863298a768eb307a42ac876488df1b6436a830f08dd036601080d90a9e06e400446f38ffe1d621bac1e90ec10b3e4088726850b00843c542818f2a0f0206cc0d90293008475e40d980421b5436d8149127e036400486db0daa16c41ef83d9079603cc07a81dd062e2834099836483730f641e989f881b30f741e580d903720a6a12fc5cf0bd906e6379814903720064071843700d106e63798b4b0f26008c137800904ae17442e58215059e06e4242819b089103665a586d50db21b6c5628149127e0cac0f480770dae2b1c3658a5716be0a1c1428281163e03643c981f504de28fc1ba825e8de72d2c2ee8b5481b3029c36a86d90db62b140a4893f065614440f480770082038c0b2888b0e4e0a74379871501b11e4e56b8b4b0db61b541ee83d9049e2d1c1158a2e8f1307a40b380e10e4e204438a411f9566047c53b477f8ba217b20a4c77f02920df20a5c6d70daa1b6c56386d9158a19443298ab3023229da0a4c6d50db2052c0a486788df3205418286f90f111e0641b87808eff0f741ec83d307963c0400c80090dae1b5436d8ac70db22b14084877d8ca22aca3b3c7e50e551d961bb81b48ec703dc26047178b521bd639388110fbd1b8e37a87168a17041c37143e58b7e16c407b80f10a01044e36b86d50db22b2455a850b091e1b2c2e185bf17d20f9455284410226178c51882a70652190422a87fa82272fd4106811283a700a40e9476182ce14640da475f895e3ad416146c38db21b54361475381e21d4600d80088d8713fc33945698db61b5c36a85690d862b1a39cc3dd07a609f42b4862a8e5f008413e472d801203cc2a1471f81de222a38dc11700111b8e08a80088d8717f4520462b8dae1b5436d8ac70b860f7c1ee83d301de09f44468a41010617f458a45698db61b542b4456d8db61b642fa45698bf217fc51f45258db61b642e185bf088217b2088c36104b1029605286d90daa2aac36b8aad07b20f4c08882f70a4914be1ec83d305ed0d5621e83fc86370fc4129c31b03f9083636d86d9048617ba088c1111dc9046e14a82228223029408886d50dae2ab436d8aa907ba0f4c08d802104fa28dc2fd801b15d9064637c871a8237008402083d907ba029436a811b144a093c08886d7155a1b6c55485c30b720f7c1e9827d01de28dc44285fb162a01fc068899b1672070c14a82530322031208dc041014a044436a86d7155a1b6c55485c307be0f741e9802104fa03bc51b88850bf62e6c58a81f700fe29a408d899a814b0294011852f06aa15a429786d90db608322b4c52f014a008c28f452f814a008c36a86d915561b5c55686530ca229a45538201023e028a103c1030011029636c86d515561b5c556852f14d2081c052899b023e194455342078ba20cda052c6d50a5e29a408886d7155a1b6c55485c307be0f741008207049628dc07780a51109153e2e886db0db208ec2f7452f8daa1b5c55686d90ca62aaa292c65314d1083610685ee8a470fb4290c31b03f5146639d882b0e49141e37a87fc822317340884503803209f2052c1a704b617ec03f80a51629132e36c86d50ce911be324867488b317342f643f7803200221b2c6d506ca1b6454486d71516194c52f83c5821e0ef60908008873b1be43ae438d805210021c5c0f706fb0084004436d812e0022132c26500110d9636a86d915122a1436b865115150d76406867e867f0aa424a8640867b20ac41443378db21b6c2f743258f521bbc0ff431b8e960c663ec87a685d71be439642798132099202ec05d001109962dc83df07a603cc0e141b987a60f2c3a68360836319341ae80ff05b906be25981ad800a1f243f986e6831f0d740ce41138bba2ee2088c6db0dae186a06ac0d506d60d9c4b640d592ce0dd44c840d3893e1c7a027c6c303690136027804b009a034c06a81eb0022003c020800b031e06bc08883d9022606b445188cd016a23441758edd11a60c9428a852111aa236c09e88c9065a195446341ad822607ac06780a7066a0cbc19e81b1035a)) (q (ReplayFast.packedGroup 6 0x170c2df85b107b20f2c0108285001203d407880f702e207741948941141e07a41958511029a2a94220867f10261f943958163026604d45458ab9062e1044328414d8dae1b5436c8ac90a220cac0f4805b014e035c36583d90796015433f8a311016204c41b87e50ed61cac0b1813315161ed418b8a5b042e0a7c1cd828a82971b5436b8aad1482020c0a541118052002405b85cf0daa1b6c36c83d907a60f2c07a80f101e60f943a086790bde19143da811080cb0a5412c405b80b6019405bc6db0db210b412f406580b61b5c36a83df0b860f74032888d01da010421b84ca80cb053c07b80b70012131c032814d164a2cbc00b86d70daa006c0108117023a2b4c57b89411356014c028807f022b14841f740b7829a01940a780f700b61b5c36a86d915920f7c2d883dd07b20f4c1e58ab50caa29e417b864f098213dc0f08b1f141e099400d811515a62504029805102662a945188a8b0822093c10f80b684cb138c0a7c14d165e1b5c36a85bf0b720a9c59a414d80b61b5436c83df0b7e0f64132843709ca05c42bd814f029a19e22bdc05b04ca10dc1ef86d50dae170c1ee80ed111a0f2c50780b314b60a6c36b86d5141e099402d85c307ba0f7c21b80ed111a02d4557841100ca0f642df84e502e203c40ae83d3061a0bdc53c871b0daa1b5c2bd44e58daa1b5c2e183dd07be016c132843701da223421680650b7e16e41ec83d31282139419484d700a2188451882f708de093a272c6d70daa1b6456489410a220cac02d8265086e170c1ee83df01da22340f584030b620f2c25480f70c5604bc27b81631572055c39181df106e1f4c272856f0a7e2b02315c6d50dae170c1ee83df00b6099421b80ed111a16c41e581e1141e02d45578411091d188636a86d714f215ee36c8ac909cf195455a426584ca132e36c86db00b617b42e785c9082e17d427384f507b20f2c19484cb0036090c772831689cf1b6436d805b0bda173c20b80f109ee1d4419442658dae1b54552805b0db21b6c1ef85c30b7e16e41ee83d9008203b444680d100a625040b884170bda13dc2e784d7156a052458684c9162501960328091804e3af2032c0650daa1b5c2e183dd07be0244076888d03d6009c02d84030b7e16c41ec83cb02e207844a08a0f00a601445528a3104ca104455780b7016a2c7c0998a8b1dca1ed2132c6d70daa1b64564851106562ae409a857b02c61c8c41b87d309cd0196048805b0dae1b5436c8ac907be16fc1ec806502e22504288832b04c90196310842d00c9188619484f70652123e323874086532b8c36b86d50b7e16e457482a789ae132455a426581ae1b5436b85c307ba0f7c04880ed111a125415481eb02ce1e2439587e51002035c36a86d70b860f741ef809101da223424a82a9004e016c365864100ca10b408941b98baa3afa089c0770dae1b542e185b90bee099423989ab01022ab2049c3290465024602d843700cb1b6c36c877e80c3191c751405b8db61b5436b85c307ba0f7c02d80ed111a019403085cf0db2024c2f785b1091602dc10f809107ca19e2048c0910011024e03083dd00b6173c36d86d907b2093c2f740658daa1b5c2e183dd07be016c076888d0a9e18b2030c0610b86016c36d86d90b7e11043bf80648123018402d8029004e01962e186d70daa16e429285cd08e618ac556406180c2170c1ee83df00b603b42df85b907b20084031800901e203dc3e8817109ae04b42a781b880c7119404e406186fa018436c86db07ca1d042e485ec80c3016c2e185bf0882009400485c300b616fc22085cf021a3b2a02dc6d70daa1b6456487df0e3e1f7c153843d091e1b5436b805b111a07ac02080610fca1c6406f80e10122200c3ce875d0e561b645648063146201944a0851102cd024603b80d70dae1b5436585c30b7218fc32087e30bee1cec5ef4063845201dc36d86d90dae1b542e185b907ba0f4c11981f50bde1734239827d155a020c52040618daa1b5c02d888d0fbe0a9c02086d915921d6c3168217048628c4194823080b71f7c21e82a700821b5c36a86d915920f7c2e183dd00b603ac031806100ee28c44a0832903d2144404987d5156a044c5208091135600242d1816706de1cac53c87e503721d6c0fa823282271b5436b8aad01ae1b6c12d85fd0c42044a3eac5bf0b721f6a049c6d70daa1b64564851100ee16fc2dc80950126002452089ab06e6168c3ea8ab48b47154c1ba448f80821b5c36a86d91592035c1ef85c307ba168c2cf8495091e223455680eb00c6018404a809300ee28c44a08a4113560ca41b98374854f035c36b86d5054e0aa4518806311191f8e36b86d50b8616c423b87e28c5b170c2d883dd079618b23efc7530fbd1f8e2458aae8fbf1b6c36c801b0bea090c00487d18db21b541ec83cb01ea0f9418b86788c5b122c14d80b78dae1b5455780d714b618b436b86d5155e296c05b8b3c8efb1f9438c47618552125406e47418db21b54339473b88a611cc556471f86520cac518806512811bc607983608ca30a54066414b8db61b5c0a580a4885f007c21783fc8adb03cc75245698fca1d021b2c365134e264c0c0895c86cb0d944f78177153514be1f98472877b3b8c320436582f605d4505435d868e3ada0d9c1b310b2022443841b38102020c4b7411f885e01a206bc6d50db6035c4d486d7158e) (ReplayFast.packedGroup 6 0x136420b48378476088a41ac10305b91fee21e87fa9057004401786e4902700cc4094829858e20863bb86ca903f087c2fa481d8a8e0fc2218c4310829206e08182da8fbf1f7c1f848198c96131240bc7df07d9204e0168d2e90231284321480f8936190a406c777058d202e01681ac901308f411141bb833e07bc0dd85c6900b178c11247ff898e12c2214c42908291ff621684148f3708ac3cd47fb803e0e123cbc00f0f2d1fce26c87e68fd71f143f4c83b028d1f9e21684168fcb173c2e547e3802e003c63a47e185ca0b0a3efc79f00091f76071806a8fb708a411247d98472083a3eac02d0dd91f4e0a287210d951f4601686e88f9f1ba43bc82c28f6f128c07647b585ea08523d8c6970b9508d611a82228f3b0344046479b801e07ea3ccc4d908ea10623cbc02f0dd11e5601680d1001a1b94381808c8f230b943c7c2c30f1b3ab40ff47838f461cac303477f802607ea3bdc5d708011dc62eb802b08011dbe07f82da8edb00ac10a476b895e3b241f8472d8a0e1c9a0f3c55d0e59013e0f3804e8a8b079c2a242a789260a9a088c1e90221168e28685a28afb079c2be417183d205c20dac6cf03691d960f387648d830cbc3da467f8da219fa0f5c6cd0d81036e0f580da81c307ac07040dd83d6037231dc6d30c751906369864082cf07a40b3416383d2058a0b0c1e902c105960f481648d671b3c359463d8da618f23b4c79d0ed11d863f287b08dbb1e3c36e46ed8f1e1bb23aec78f0ef51bfe3c786fe8e6f1f6439b47058fb21c123abc7ff0f6d1d363ff876c8e8320443c1473b90561e3239cc7f310091cd63f987348e5720243f5470390121c0a155c81d05551bf640e86fc8b531f9c2d447278fc216a2391c7dd0b510f063cc83c08e3f1e5c1e042ab8ede0aaa36ec7710555001636e80048ddb1bb400246e18dc2001206fc1eb01bd0a7e0f9829e84bf07cc12f4063804a018a38dc02b0f9d0cfe369833e81a7146c069471980462062387c3351df103be0f980ee81d307cc07440e783e6039a076c1f301d903ae0f980ea838707bc0e141e183da07820eec1ed03b9190e36d86428d7b1b5c35e41db83da076a0efc1ed03bd1b2636a86c88d771b5c35d46b98dae1ae235bc6d70d6d0ed61c383b48deb08c41e087950c5320443ab4621878216a440f879a8a4b1e441e0448f87821e743cd405d8dae1b5402e8647091e14f4350448f80ba191c36d86d70b8616c41ec83d3091e2fe45fe85cb0ba217342928b9300b6176c5d9846f17960bdc31082e5091618a225dc25b0c05123e02e8647091e170c2dc85b107a60f2c2e585d10b9a173c37a846f0c42122c290844508920d8423984bb06da095a310c3dd07a60f2c14a806504aa0d84142827c865301d419445258b9a1ab45fa4151906e1daa02ec6d90daa16fc2d8805d099619143a686730cea140418a815087eb087c2f7419b88ca09f202ec6db0dae170c2d883d907a601745fc8bfd0c422f2c292854f1726066c245844507ea0bdc5fa82e50d5a016c314ca750c5229aa0cdc19b0a4b01745fc85db1765017636d86d90daa170c2dc85b10dea066c24584450892150c292831501f219d411280090b9201742f6452587ea153c31086db0db21b542df85b107ba0f641e983cb0a0219cc33c85c90bde083429287b508ca09f412a419b8a9e188436c86d50b7e16c41ee83d307960a5431580650446095418a83610486140433985c90a4a3b3413e84651d62066c223470b85f20b1a1fac6db0db2170c2df85cd08c617b4106844080bb170c2df805d07e91bd674a86f48c431b6436a85bf0b62188237ac5d917791b9e13b82568d971b9c002462b852a089a2bdc0d101790fd61fa844082a33abc5db8ba70db21b542df85b907b20f4c1e585cb0cea19cc2e885cd0b9e0c5c0a88b8705ee2ee43158baf09ae00242bd82e5099200645338453160d07e617281f88c7f01d400b83288c5b1e3c387462b8db61b642e185bf07ba0f6412784410be915ee1ee83d90af63b6412746218c923a5c33a457b8db61b642e185bf0bea17bc2e685cf1db21102265c6d70daa193426543df87be170c1ee80ed003203aa290c53f0891147e2e185b9037209bc23944f78fe62082273c3df0b620f2c0ef80f903c113962a086a089970d6c351449f8a562a6a22acbbd17ae0c045af43e58d2a102c259439b8d1a1a2c02d435594661a2451d4329838e00d405f80051d521c2a153c053054601fc3c4429f856e03aa145c49f0aba171a132c6d30c7d097e25280ea836b0ddc359412d803e173c1aa4127825a001c09341718a1204d40b1414f804e147a0a6c1eb0102155c0da414b83ce0dcc03f81b482270014769818482230cac28885a90dea058a02dc6d50dae04444a0805b0db22b2400d850b001229e408484e68223016c02086d70daa1b6456486cb03d20cac28881670e561f94409867e80b71b5c36a86d915920f7c2e183dd029a03bc44681eb022204bc08989410656144402d88110e4e058a089c1110daa1b5c36c8ac90a1603c453c8009022e139a088c6d50dae0f7c1ec85bf02e2250436c8ac90d961444195845500b71b5436b85c307ba0f7c0a680ef111a044406b8495055207ac02d80a70d9616e438a87fb01be1d8419f80510bee28c42398aad02961ce41018112829b016c08886d70daa1b6456486cb07be)))) (q (q (q (ReplayFast.packedGroup 6 0x111c23a851e8d4301742e486d50db219cc36186750736132c48b86db0b7216c41ec83cb062e1a842a18449082217d2350c1b907a60f7432a827d00ba1b1407f84850012025c222439b8caa06e41ee83d3040a09f4142805d01ae19541028b9f03720f4c1ee827d04520e6c2658c1304b6245c2dc85b10a862dfc223852b089611945f68ea70a461d2c20d8ec310b212ca32ac0d7122e06e42dc85b11816017412b85cf17da132c32a86a10896114c2228447163212142a183df032a0282350c6550b9e035c02e81b91816170c2dc83dd0042009c00d8b1908e62e7c57880ef04ba1114436848501a22cf232ac4cb04ae0f4c1e5800901ea1bc2265c5c90dae1b5426586a089731d0c0ff439b81ae245c60240d7923a12e4356805b0c4a12e432a891711be035c12d891d0c02112c47f839b104923fe12b84470682149c3494655897224743568654903f008477246558b7216fc48b85cf09ae174436d86d700b6176c3128ab10dae1b6436d8ac307b20f4c32a84c914ea2ebc23782f681af12e448e80d70d5a016a1aec52b06b9035e25c891d01ae237c40f41b7804206dc079812a91bf245c3f8839b8eba1b6436a85c90cea0be42ed88ff0ba20b0c1728b9681af237c25c891d0db61b5c491839b0d0e189451e8a9d04a2035c52a49238b921b5436c867309b212cc3e389218e561ab430348df8972172436a86d90ce6136448e844b088e149c25987c70e56207e35686250c051b161ee83cb08de0a6c47a44e589920fc225cc5d109ca111c224847500ba121436a86d70b921a840dc83dd07a62e8c361881f04fa119404b8bf10012005c1e983cb01e603d425c83610d89207e36a85c909ca017436c8675089219cc20884850db60f741e58255103e0a6a272c527122e172436c86d50ce619d426c82f9099630242728bdb09661f343ae82c311de0b945d144e588de237a265c6d90daa172433a867309b2149c48b86d70b7e16c435184e50682248428084cb0b620f2c0ee82f907ba0f641e98317124624944938eb7166a224c45d492796da224c5954925890a1942449c1c7006a01d40c68893028d248e5ac8eb7169d24862e486c300b913962e486d70daa139248ec1b90b92245c60086d90daa19d417c892117a624741a085cf0ba2095c5f48b9b04b6005c3c849218372248248ec5c9123a06e416387791d86173c25784c917d12486237891f8bb62ee248ec6d90daa1364339491980ea00d4768491780c2017248ac53f088d244e4f289d7027222b231fc68713dd147e0dc83dd07a6096428f827f04fa2e7c232863f17d9147e2eb851e922301d440b490f88ca1112486c0670bc601a2485c0611809242613780230421241e01483fc91db007411c806c8c3b007430e48e995760e6c54e48e18d0e23a23dec01707e1187611c82108a47005c291461b9d9212ba19bc6d90dae2afc3448a96841b1e7c1f741b980ba23840dc8bed0f7a1b6c36b85c30b7e16e42d885db175e173419b820d0c36187410f8ae3089611ac12d862b161a1e5446844b996c62e0c1948b40864b0c941f64459883212e422441b98db61b640dc841b08b106e636d86d7037223b2481c48511c506e62e68ecf04b61b5c36d861b0f7a06e44838485082a0f741ec8337086e240c12749078db61b641ee83cb053617b4481c44b0db21b542d883370452087c030867909b21044224852712060fb400581e692071ea43d286ef1d823a9c2568b969203096c75348ff979e11bc5db48fd80ea1ba2438cec3063221c2256c4c9095921c626483ef10e212b23dec7bd1dd523ee13b825491ef040c26248ef8bb6153c5e048ed8b9a18723dec8ef0f7a035e318862701ad1ef602e80b700ba23dc11387bd0db61b5c2e4861b11f61b5c2df85b900c21914324866f17ce135c5f88bc70832110c4768687149a12ac52548fb91ee088c11386db0dae172430e86d90daa016c52c8653148a0b2c38748f986be096247bc7bd11de23dc2ed8bae91ef172476648df8bb62f023dec8f70b921b5c36d861b08d6187412d844b00ba0f741ec83d30796237c114827104b21ef41a082f90cde105c20d88fb00c22f3c45e88f9172d1e76038879c91f713241f587a90dde1d7475382c7171923e600a87908f2b01c43ca48f78b921b5c36d861d00ba09c412c82d311be1ef636d86d907ba0f643de84370bd923d61ac825891df01742e486d70db6186c4708bed08d62c6400a88ef0c922f5c22580610c8a301460984c911e70fc43d487a50eba3b04163839b096123c6172831a91df017417c82270c92115617c86d90daa115427f867891db1b6436b86d514a6293c52888e98d123b1a473c6d9082217b2472c2390445238e235844491c3174c76648df8b9a0cda46ec2a9092a236e40086408187030c46948d99d7a077246bc02b07f92356120822485670acc32148d3875e077a209c51b0a26104a468cb2d165e171a467c41b0be1232e06680c711930ac407748c78836105a445c2f904490ae62e8824b086e222c10884150572203a462c0311925230e2e885ca91831b2c39a8186917f0e0415683e0917b2c4c58883e091772ddc5ba83e09167132432f48ab8572190a454c6b10a961882453c4d9083122960798dd29147131c450c5270961226e251829e912303cc6ec488b8ba2092c21b85f0910b12bc438c41b10b3) (ReplayFast.packedGroup 6 0x14ac2594847886e105214fc06700da129414f45a190ca04cc42344f38552125413241538206193c0a982dd0b420e940ef84f313dd054e32781030756054c0ef89ef8b0e13124e3c52b096125a628d8513082d1586223847d0906080c2b0854281d303a44b488e4938312bc4dfcec907dd26e621584169367121422249b189c212ba4d7c4c70249128625082b2935308e400e85d1106e084c30e89a7844a0ea4196805a91db007412f83310449097e033825f11d9266e2af86ba93270eb4364496f84ae0964136826705260172484c26f12110ae62e8801d0496084413882b892db1744767490984aa095c145890892d30ac406080ea92c7132436d495d84de09c4239494987620e9c12c493f87523c0a49ec6bd0d4924e601585d7124d235e1bf82568ef7111401585d70ef6111c46b851b0b06156c24c8060926f111449ac449082a106406bc58101ad24ae13885d50c45247e2c688d29213008c1378909123e24ac10a492d84fe0952493c25704aa084410a892706f224b2499c01d057124ae1bc892a925f0d7c0d1492d874624ae157805c924f085419a8210923f09bc0118909066a085248bc6ad0d2123d600e823911e91bfe37f80569217158c03048f584220e0410947d9803a1f622c7c58f0d911bfe37f87a891e713d433d419b88c6066a474c42107d90dee12c837b04a91456121822281af145406b48e786be03cc0d248e186a2095a45fc2770042027a45bc259044609541d0832f0569054e1d581530b1a0782436c27f017d0ad615a837b00b91f465a28ad50f3307cc0f88798861b2c141868af88f3300743cc430d83da07c418647bf83da07bc1ac819c8f3308e4033472f83e607b436b46f1804e07bc0f880f50f7d1b6e36c83f08daf0a5406245fd8bfa1b5c59446d99d9212c236bc07516d603cc038837d16111b562ee8bc88bfb171c14a8ba50bb62f522e3c1f303da03122e1cbc90bba2e922dfc029024916e60f781f101ea04922d8c1f303da07c44978847016a22da2a7c64f098114b62c681da8a33144c273c58900c1127e29e844688df193416d4455874a161c0cc81dc822b005c08a43f581de0ac412a43e18cca3baa1efc0fd09f20f7632384c087b3141413043d388c611121e5c3890c321aea1cdc39b01020224435439b92d2020c42843378bc6172a16ac4ff08310b4e28c8162851709541d1825684f315742b184c28407028c04e82b701d9075601a8eb3107602fc3cc814683770904184822480b7016c45f41b980b606ea06bc05b051502de02d852c814b016c0ea406180b6171a02ec3e100b721b449583dd0796029402e829b04aa16e402d864f0b6223d42a18447125a096416a800880bb24ac02d864f00ba16e42d884850892111476d854300120d64496825680b702940dc891f04060b4c25480a500ba018406b86db0db216fc2dc83dd07b2016c22a86ad0bde17b421b80b7049e2bc426b8bed09920044479845304f209bc58c405b8406018435684a9014a017436d86d70b7e16e402d80b709ae176c312839b175d0c6e293844885a72f5c05285db174d080e02e82d3090a24ac22c820285a702941ee83d307960a6c12a825906c20b4c1018915125a0022101c0a504050b4e08082039d722eda052c0a5044e24ac12c82d3040600241e583d30de1080e05283d304aa088c0dc83dd04061cba052c0a50012008402e80b700ba035c0dc86db0db21b542e185b908e6111447383f50cf109e636d86d7147217f455841b38d422822052c0a500c21ab402d846f036612a414a84e700c21b5c2dc85b107a60f2c07980f106c2150c18d8625167a2d7c13c8b7e86371b6c36b88e884f3071c2958a088367029402e892b08de191c48580f300c22f3c1ee83d907a60f2c1b088bb068e249a0cac1771321029614a892b0372029400484e7032a191c6004195925619241e983cb0de206e45e98257032a03cc254806103721b5c2dc85b116f6150c24f8347066e238454c419580c206e4293852b088e2dec13c81a0814b06e414a8b3912560184052846f0c8e2f4c60081950366095c76a892d17d2111c26485270f961a2476241b383722f4c0ca83d307960d041b082c50ef2002c0dc828500362c5457680710fa106560dc82e5004e2e6a052c29507be017418d8251004202dc0dc8b150daa170c2dc85b108e6111c05289170a8606540d9431b8b7216c412b8917125a111c18d81b907ba0f4c2a7827c925b06e476a85c30b72025c239449f80c206e45bd8347093d24ae06b85ca893f06e45bd80610daa16e42d88c010a86127a48fc91f181524a61f88319100d249e356805b0db61b5c3128a9c91df005c129c25307dd0c6e142854280c3017460980d70b9606e460786db0db21b5c2df85b907b20f4c4778ba30bde02dc1148bf100c2192400b8c0909ae0bdc5ed84c905ca29bc53885f9063524962bf839f03b1248e264876a91cf035c36d88e6913b254c099889c912b252409a8894923b192c2e548ff933227f40ba8a9091bf25144e3817b138121b606b8ece90b30d7c12b478b80361e2a362c27b0d251b0e18082c28d432a640ba89a4861b0c340aa46558e8607f228fc01707d9132e3bb82c28737132455840d78ba2017406b85c90d862d7c1cd84cb0caa245c0dc85b90b620f741e9827d0d42088c1288295167a0a142a18b7f0892)) (q (ReplayFast.packedGroup 6 0x7bc2ed8b3b00e20b4c58b475583da07c43a2c4ff02ad12b6256807100ea2bea256caf500e62c82129c4c9137e12b2056c445089607cc0f680ad0fca172c2e880c70b760f4405584a90b82135c2d983d703de17140f8852704a6234403a8b6f0f7e15aa056c527015619242dd85b3095219142a180ad095217042dd81f303de018c26b83d107ae07c438c856b85ee049a129c00312c502b632480ad00060edc16a87550ad62be412980030ffa2c2c438877910e9094e1eb83d107b60f2417c8301160a10543fe822508362c2c114823b0992094c581456b8b8216cc2e285bb000601c458e856b05f20c0459384150ffa089420d88d1045208ec2648b2304a70b94129456b914e07b40f7856b1d6d02b632484a90b8216cc0f681ef10a219443aa886901f214040568071163a138425987cd0eba21ac0f981ed03de07c43a240ad90d22bd40568af881f307b40f880f90b630c540aa40ad895217042d981f303da07c409784e10a0212cc2d887cd0eba21d42d08133015a27fa43ac1ed03de21ae163856b868215aa434cb0f00e22cc2428c8510fb5217e2ed8bf690a307cc0f685dd160a01c40638b26908b13841808eb68eab2c240388b288e8b227403c85a083ef17142dd87e50b96173423940ab81560edc0fb40ab815601cc0388206815702ac57a80750e9d15160f981ed018d07de05581f303da151403a807303ee2bd22a2c0ab03e607b43a7854500e2081c36b87450a7e1d523a2c0ab0e9e01c410381f303da1b5c2fec5dd176915162a28bf283ef1b5c0fb43b783e607b424280c6840f2ccc29f8b2081571d1400c8851040e214429e81ef03e61d1400c809b04b602ac38c81f10bfa211403a8b23167e0d1c1db82df01ee048a422c8510a7e07bc0f987450032026c12d871903e2000c5b2884503f608a40334845908a07cc0f787450032027422581f100061d2c18c83ed083601a23dfc0ff0f7d1d163a2885181562ccc03a828516e91d164228745064a110c27a8418908b02ac0f981ef00c617042d985c50b7623445f180750a7e2dba3a2c0ab108a17040f981ef00c6171422080b10e3201dc3a28b33172a2ffc573807508422dd40228541013a026c4288c068e8b02ac42285c103e607bc03185c5088202c438c80770a7a1d1403a8b23166e2b4459f842110bd1d1629f853d0b8207cc0f780630b8a110403b8b6516f22e043a2885f808a027404d88518896096c28f89210f4521165988bf300ea151629f8b72815707cc0f685c7052a15140f981ef00c601dc2e085c5013a26cc00c8441008a02ac5ee880d8bb22faa055c0ab08421f6e5fb85db176102ae0558adc8fa72fcc21087ab8456148a3aac5dd16d11d3e1eb83d107b60f2445e853f15f51d1637f853f17e6108457346ff96e6108456c45458886031a1dbc00306190c960f981ef05a50c363c682c485a7008404e42c98842011210fc64f061e23ca0fbc973160904de00b8324808b00840224131859e0a0208ac3b707720b4c3d340b183e611ac45f40ab8bb62bba024c25b03fd01160f981ed0092217c0f7894d0e9e04544ec8045026e26dc10f89cb018a2bd405880ab00522c2c00583d707a20f6c1e48027160607bc0f886ed000a1ea450b4049808a001c0f981ed03e207dc0988af902aa0b243a7801b159e00b40248af510d2087c06242c9800e07c40f6804503ee04c457c815503e602bc0218af5159e0314037821f160a176c58b41f7808a00a458580070016006c56788510e9e04543a2821703ee04dc164830d1612151441442c987920f6c1eb83d1004e2c0c00d8acf001607bc0f885450f2e1bb43a587a9142907de00d8acf10a2045401381f310ee21ec0fb88750dfe0b2458446ff83e621d41eb83d1057e0bda0fbc01b159e1d3c0148b0b004e002c0f781f105be049c26381f70dfe0fba0fbc3c907b60f5c1e88b0303e608a411181f704a221aa09bc1f303e208a4028806f159d01160148b0b000e07cc0f681ef03e2211444c88af026e1d3c08a897b16122414475821f00de233456780450e8a0c5457c875509b2105c58784e11622191c26084c70fa5083610687aa8fa7203400587a507dd1d5600585450fa51d1600381ed03de0d040ba819d15f504de3a7811503e20c3c48241158e9e001c0f681f105f2055457c8137044e09fc3ed8114826f07b40f8813b026e22ba08ac027022a006c567454581521cbc57a411580522c2c1e483db07ae0f44581800703e207b417c815515f21d3c00581ef0e8a1bf402c805702660c7c08a81fd13a21d2c3cb872f15ea02b41948afb033a0d6417b41158016001c0f881ed05f2055457c8acb03de0b7c1b78127098e04541f782a30f521bb43978af5015a0ca457d8545033a0d6417f8b088e8b07bc0f887450f4228523a7c0291616001c00583d703e607b41e883db079207c4582896100de2b3c0188027160608ac43489b7119a25ec3a7821d05f204cc0aa8af88e9f07bc0f887550e9e0c6450bc743142b0fbc0fe8a13898e284616f812692f707cc0f6827f0166031457a49738bba2c3a4b0c3d707b6009c00d824e90a301041eb81f303de0f6c0f88851113201444b0897312f6087c013824e92f707c40f7889903da2534003815512f604cc57c497383de07b44a681f310a203144b980b315e927e619a832d044927de178814e93df) (ReplayFast.packedGroup 6 0x18d415486bd032a06d42fc85fb13c2237c14089e3073e273c1918759143e01dc29789de873f07b40f7894b06ee0e7c03b8792873f0f442e285bb07b609f423985d104020fcc2f8428183da07cc42e81ef12960f441ed86570eca273c03b827d03ea08044da8051064e08ca0e8c3d10b761af40f981ef012605dc4278a19131a125415481ed05020d9436681d10aea225c13281e3032a1a942a58c0d0bf617e44b38983073e285419585110d6218821cfc1f303de213c2818af300a601444c085eb12bd0a060f7809302ee17141ed82810c862632140c1d1012605dc1cf8a150502024c44b81f303de05dc42784950aea078c104439f83e607bc0bb884f092a0aa43698575112e07b40f183d10b7607c4334866712f2056c4c48133063e2d6c28486bd11520652140c1ef07a216ec2a586bd132107460f781ed073e2882049c0930b8a0f6c0e88643152907460f8809312360a0454b86ab03de262c0f9887d03da279c0f183d10b76289c088c2a90a220cac1bb811103a2072c1e0876702c504461bb8559092a0aa4288832b0c42072408842818d56024c0f8891b03de262c0f9887d03da279c13281e307a216ec1408327063e287453e85e70cd22a541b284950d7a17ac3508a8f0ab2143c49246ab812607b44f381ef07a216ec3678a268503024c5158a290d5607c448d81ef131607cc43e81ed13ce09940f183d10b760f6c1e0839505021df4503833d0c522a3c5128a1d00a21af435085e50ab206d41198a9503ea12542fd80e1146601dc13e4a25812628ac51486ab144928ae0f689e703de0e7c1cb83650cd229f2514c1ef0126262c0f689e707a216ec1bb8a278d7a1a82512c1f1123607cc43e81e30782281c2f58a8e940f1d9c2878a1e8d5707cc43e82a5055228742f38a94812709940f981ed03c607bc1aa86ab02ea0da443380930b2e1694284850f0a22280c4fa8a07107a199c1b28a1b1446123c15282a9137a17a45024a2383da0c9c2f589bc943720fc0f5483d83da07bc1c7839313ba0d263348364812707b4355817503e6219c1b4835503c607bc1a489bd00a20a94193883d06ca286450286d3092a04c41c789dd0cd2281c3c48327054a01440f681ef07a20f6c03b807f11be059c13e872903ea1bcc0494131864e04c241ec355064e07cc0f6817510ce0da40f186cd072604c21a4c1ed0d5605d40f9886706aa09940f181ef07a216ec50d834907720c7c19589dd140e179c50284950cd20d943358a030af207ac41e86f70d7a22e21a4c1ed03de0d241c98a2186ca205640a89d58b660f244d2c6c908f7191435343498d5605d40f981ed10ce17141ed8349055226921a4c6ab02ea286c0f981ed10ce0da41aa81e305020b3c50f89f5069217ac50343498d5605d40f6835503e6219c0f18a1b06d20a041678a1f13ea17a4502852508f6123c41983d10b761af4355836902ea09940f681ef117228240da86530bf6275446f870f057e0d2250fc05302cd286e0f686d30da228142f38a06934b190c50249a383de07c4263812682630144152813102cd1aae0f786ab134a20562dd83d10d791aae0f681ef12aa0e441aa836b0d56268c1958511102928662e283db0c85205636781ef03e6215c0f185c50cfe205424782a3055225ac45589a08d571aac1aa8a190d4a099460681ef03e6215c0f68a1b134217e42fd88ff12d6140c579805300a2265c2f589648a0707cc2e285bb03e2140c2f5843d1dae019a281c1f307a20f6c0f8806f00d2092c2814a1b83de07cc42b81f10bce17944b2806f00a22bca50cc6ab03da07bc4aa835504ca07c433086690cce25fc0ad81330d4e2d82132c5b307921a143648264942f07cc0f6885d055227a250ac1ed03de27ac0bb898e832b07b40f78194912f07b40f781f1112e05dc45649c3934605d450348b982ea1564504435583da07bc0f888b902ea227a104c6d10656144410442658b760f4434286bb03e607b40f785c506ca27fc4e8887d142a099415182a906aa22ac54a426583de262c2dd83d10d0a1aec54c855906ee07b44f3857f073e1b340f189c303da279c2bf81f1123607cc43e86cd03c60c9c1958a1d152e179c54a84950bd6099454788010a1e1bda50ac1ed03de0d942dd83d10d0a1aec4ff89d10b8a0f6c3218625152927fe0f681ef0d1a1a240d949d183da07bc3438195832a27b24e5c465004a243c22380b707f912f629e849f097a158c4dfc96900c126de156827c92f7105420c841b09b227024b9cdcb038e34ca0f4c1e903ca13840a140ef856e03ba4b1c0750dd9258623184469243105c24c8418920b00040e3814091e71914354420d841a103a475c9ef0a56385a474c44711a3125c22448cd802223a2457c29705220172453c1ff11330b1412d85198682095a13cc4970c9609e432588190a32130a205c4b108161a4a43dc3d30b06111a43bc29701c6017443ac16d00cd0d5e1e18357129224f20c7c0ff031d02b612e877e815702ac05648698bb22c5a055c0ab10a307cc0f682d38bba176436b8bba815b17142d980ad0156100c24540ab85a6214439784ad0ada02ac16988510e5e12b425485c103de16ec0f880f3001200a4434886b89ae049a434c4ad0f7e0f5c1e882f690a302b4221832485a702b422181f303de1f6c4d98851164e01c41698b0490a302b422189b303e6))) (q (q (ReplayFast.packedGroup 6 0x684088817510ce0da41aa80930bee078c0f7871f072a0f043ab8507140e058c09880dd0296188445c855711fe18341de86a882970684088817503da26f44fa80930bee052c31e85e90d51052e2ca80a703da0684088817503e6219c04985f70b6607bc2e283c908f228042458411140615e41b286c90c8a1a9c27289fd0102115a06ec1e302220da41ca8163091e20cc38f86e303e607b40d0817510ce024c2fb85b303de0f240a580dd0b2a01fc04088df11fe18640d986b30d0a09920b1c1f303da0684088817510ce0da404985f703de124424a88ff0d52184446f807f07b1052e38f86210dc606ac06e41158cb21b22088c1f11236024c088831f0656196c1f0866c822307cc43e837714660a8c1b781f1123606840f181110b4a1674288814b0cda15a451583c082230f442dd811115321ae40f9887d06ee28cc03f82a303e2246c0d085c103da07bc1538a8f022a167c2ab85530f1223fc549805107e6287426b864b066d04560f9887d03e2246c1bb8a33054e2a3c03f82a306de07b44f381a103c6052c1ba873d0ad201441678a1d02c617ac0e4866d0da20f02088c1f310fa0ddc519807f054607c448d81ed13ce06842ac81110cda1444195857d03920452088c1f310fa0ddc51982a302222a54367836f03e2246c0d081e31456179c2f28a1d151e0c9c50383c086ef0dbc0f9887d03e2246c0f689e70342024c35d81b30d9e15641bb83bf054a0aa450e8a950bce18443368a910a22124404087a7009e1cf40e582cf02c50dde35d81b30ab207cc43e80930bee044454a861115221244040837703e621f404986bb0366044454a861115220dbc39f814c82231564367836f03e621f40f8891b03da279c0d080930bee078c0f78111092a19b4515833f1002200c283877d091e1a8418f8a1d0cb617ac3348a8f06ca143c2bf87268d770dbc0f9887d0126183c30c8a95152202042ab86bb0e7e1e9a35dc1f310fa125404985f706ef1d5c22b436f834207cc43e81f11236024c1e885bb07760dcc0d4836f06ee28cc5308a990c1e2a5435d805100a62874547870f0d72193419b46bb83e621f424a80930bee03843be88da877b0aa424a83bc8d6307bc0f988571316068404982a3055225ac30786a88d571254396833e8d5307b40f789a102ea2812350c051064e03840d4848e8cdb06843368a96836706840f681ef03651a461c981ea8cdb07b40f789c28cb706840f681ef14fa275c0bb89788cb31914775463785ca1bac257461383da07c400381568343111c0d0864501261a9c35484e58c261ec20d0c09309ca095c138844712c2185c0f681ef03422dbc5b285c107ae0f442dd83db0792172c32386491176135c5b582f709920b9453644e583da07bc0d084e5164207b40f781a116fa0194314c5db16d113960f681ef03422e042d983c90d92096404986e715f60f5c0f983d10b760f6c053829b0c6e2dac35c862901a22b643cc8b6500260b9412b844712c2096c225861716de07fc2e5874b0c8e0c6427288ba8c7f191c27a84c48c6f192418780f505b918d623584468c5318a43458687110118a643f868d111917ee0f981f10b47092c033450d83e607c421e8068808b2dbc2e085c50dfe1104022432384960842104c5b307921b220e8c25b04ad024e0e881ed03de06840498b7907a217142dd83db0792112412c8257088e096c225864316fa1af428686451702163c35686070bb61fbc3f68b690e7213dc14a8b210412189454e868d1575082635681f303c607bc0f889ab158e2b044a08691111a153431b857506d202a405782090dd2196c32c804b00f60c8c2d1450d83da07bc0d0809316f21a9c5c086ad0c0e1fc437787ef063207bc0f885cb0ba21f945b28b6f002e0fc450981fe8a071bfc3d541d18b760f4435e847b012607b40f781a10b660f245c081d104cb1b24119c2330d161a2450542338c7e279a0e8c1ed03de06840498b810b760f4435d85b3079228244f6868d0d92283a049c23303de024c0e8818103e607b40bd88491432255c24a86d303e2223c13283d10b761af44ad854b102a0d941c981d90a12143c2888953129a25642ef86630b9507660f181d889e726b40f5428183de07b40f8888f0a1214444a9866712b108ce04981d1030207bc0f6817b0b660f442dd83c90ade15cc4a9828106c907460f981ed0b8a0f6c0e8885d0466125432189e8846717141ed86430126225c1198a150a22078c0f681ef03a2252c2a6850d0a060d942b986f7100207cc42e89e90c4a13ca281c093112e08cc50a81ed03de07444a5854d03c6140c104452f85d6059a281c09303da07442b789e50b660f442dd83c905031b2433686bd0d4d08ce28681ed03a2024c0f7850304660a042b7857313ca199c1b2450d83da07441e885bb0d9e1af44f6423383da0744049889704ca1434284850f13c627944ef852f0bca285c0f686670a0607cc42e83d10b760f6c0f885eb136a014419380e10e2a18a411981f504ae24f4223827d15e6025c033452f83da07cc42e81ef129617142dd8077010214bc4f0450383da07cc42e839f892a124c4f485e513bd0a0604981ed03de07444a5854d03e6217444b81e30dee1c8c2d488310eb63bbc175828113d2179c2f289b513be0c9c50f4281812607b40f781d1129615340f9885d112e09941e885c50b76) (ReplayFast.packedGroup 6 0x1b442d981ed03c60f2408a8491130618340ca80d50d0a1a1c08840d582ee07bc0f9884f03c6225c2ba8131022a12444c1860d032a184406a8051054a17dc06e86b3039220b41678164826307bc2a58549032a18344c1411580a20a940f585a90322037a06ec1f303de213c2fb81e30b3e12444c186110c1a03540ca848f10661aca05ac0af034202cc44b832b0a22024c0f981ed03de21744a5854d01ba26d402880b50262124424a89e113d2184446f837300fe0dd206ec0b303da07bc4a5854d03e6217405781a1112e0cac28886d1012617dc0f180b506ca15cc08a80dd13bd04c60d080b303da07bc1b2814b0ae6252c2a680af112e144436880930bee078c1e885bb0dee20c40da81310329052e1e885bb0d0a1ae44e840dd83da07cc42e81e30bd2037208ac053092614bc2d440b5816a024a06ec6ab13d102d62d983c9022902be05981a1012617dc0f981ed03c607bc0f880af02ee15340bd885d115a27ac05a85eb0bce277c1cf89e90a1e1b4c19f8801140e1bdc18f85730692196a05ac0b3034202bc0bb81ed02f626d40d080b3015e05ec0f881ed02ee22b40f9885d00a20a944f580930bee07bc1cf80b501c201dc03f808111be278430c81f7032a198433286630c8a08cc489815b16c102d60f681f310ba0e7c0f888ad00a20a9419387150efa0b3c400864113d217940a689de815f02cc0d080930bee07cc0f7814b015e037444b884f016a058424a8493131a17944c0416183e607bc427895f00a20a940d580de816b07cc0f7884f12be014419381ed129617dc05381c7016a2614118898d067e20043b38160846316cc0f985c503e21794037848b15aa06ce27f8416835707cc0f7884f12be014415283270e2a1df416788010c8226342f28981029b143c0b340dd816606840f981ed03de07c40c08849111e05344a18327054a014406e89570bca01bc4a68aef0a1e124c0d5875b046206cc06f8715059e059a0d9c21703da07bc1ed83c9014e0a1c14d8946835707bc0f981ed1092124c0f8888f0a1e16cc2e2877d0ec2037c21280a7080611dc245895081bb07b40f881ef034202cc0c0888f03e6212402880930bee0cfc3fb8801135a037414083650d1a1a4206ec767064e059a057c1a10166052c04985f701ba17ac0d581f303da078c0f78897109e252c4c6898102fe15d436982a9092a0cfc287805310021df43b086f701be038421385490a8e02bc00a87de835702cc0d080930bee07cc0f681e303de07c40c181811092223c4ab894d0da60aa424a833f0a1e014c40085070efa1d8406f80e1084a109c01c80150dda1ea40a687270a9220720a6c0b3034207b40f785730ade0d943338952829707b40f78a150302256206ec1ef01ba179c4c740dd816606840f681ef0302179c4ac40b3834207cc0f780dd1316215c05982a50552259435481ab0126037405981a103de262c0f9885705521aa40a586b103660a8c4b5860b054a259414e8975077e07b44aa81f1113e0f24288814d02ca04bc099897f0d82194c4bb82cb0b95053606e80b30d6206cc0f781f310ae0a8c4b580930342262c15486a90c2226642aa83bb0bee1c9419e814d0d6507ae0e381cf0e2e05920a5c1ef03e6215c152896503e2227c02985e9132d02ce04980b30296058e2d983c90d92139422340b382c607bc06e898b034207b44aa817d072207cc42b81b304c216542aa855111fe26740a689d506ca1a9405981eb01be13cc38841eb83e207bc44f81f310ae014c0258043132e205c1f98bee816707bc06e81ed12aa07cc42b80b312ea029c0d089d506ca09840a68595131606cc1b586cf072207c444f81e307b60f240f5883f091e0c9c18f896505fa25fa130c1b304c2053634285b3079207b40f781a1036603740a6898a84c307bc06e898b06d61b3c0f68955072207c444f81a1012617dc0f186b3104e20cc4d6848f063e0cac4bf866d0cd20d942bf81ea82c707bc06e898b03da25541c881f1113e07cc42b81a1012617dc0f185a70b3e124424a88ff0d52184430681b301aa058c3598833091e0c9c19589650357179c3364163834216cc0f681ef07921a140a6c68902231b241b240dd8342024c2fb81ed02220d540ba814d02c603741dc8345107a19b428881ab036622e40da882d059e059c0d0811102ea07b40f9886706aa05340b180dd0772024c2fb8345035622e40d981b51062281c4fa882f0a0e01444de85e9067e1aa20d5c1a1022205d40a6816301ba07b40f7839306ca07cc4338369012617dc0d586a9092a098446f861913fa02042ab826510021ee422b426583e607b443384950c81098624a807f04c214143fc8640835716cc1e486091d9e1b220b1c1f303da0684088817510ce024c0f786d30d9e1aa4504860d0c1e27f40508081159505360f981ed034204440ba8867012616cc0f783c905460aa446f86a90c1e26940f981ed034204440ba886705521aa404981ef0546237c30889fd0c1e22e40d983690bee08cc0da88310ad2053206ec1ed034204440ba836906aa078c0f783d10b7603742cb85090a22143c501866d13ea199c5118365091e286c34286b913fd03760f681a1022205d41aa80930bee07bc06e831f06562774336866906ca052c0d988b913fe06d441389ad03d615e43358a0282970f442dd813191e61ae206ec1f303da)) (q (ReplayFast.packedGroup 6 0x98402e828f101112466a483e18bb2353a1b5c3b10d910c762c188bf093a122a0dbc10307c1017e0a581b700be0ef40108b33002e002407a8d4b05ca17341e5831d050a008400b87bd07de112c20d8447088a158420b85830a6611f4275806086971bbc3ae836a80bf017c1de42a385ca0daa02fc0170042002407a81490b9a0f2c15187c30f3e124402f82e51a150a8e010800907c612c4257852709b2111c20b834b08d210cc26b82a280bf005c010800912f611f407a87bd0922112c1728203165230cc086802f00bd12462e680170f7a0fbc225841b088e1114293847d10e21d2c40381fd0cba08a433e8223056617d223cc6d907dd06de0db8d5d084f17646b341b7836e052a212c74b08271de41b5c41303f90a863d28ec1136106de1de85cd036e357c150881f1a910a8600b82e505421ef418ec7a9054f1bbc3ae88a68543112c223852709621f2c3e185ff09710a061728017095e18dc3e187430f3e07fc2ff87bc836f1764010801707c617240db835509ae144c28e8ee51a9e0b940f287790501079618c8ec3054d06de2ec80211d7a06dc2708d14836f008475e81b7002e085c25787c30f9a1d0c3cf875d0f7a0fbc2258421088e11142c181db1dca353c172863705860b140fe81ff13a61b3c1c7836b063a0a840f286f4882708a444582c287eb173469943f381ea0f8618782d887831ab41a3840a877b2c8c1de8d3107c617341e08d07004200241e58c2f002200bc1a5805f0a260f661aa84d687970cac21b8847048611f41118225056619ac2fa405f804200244bd834b090611f426c84eb00c212bc23481bf0f8a049c04e82031076057c02f888b02890f060d9831510090efe121806c877b34bc2ec8d3487771ab420543b98bbe19da153c4af080e0fba0a5c14b07720d2426385c9054d0da61b48d4287730e4426485db1a7d0e7e2648d30872313246b343498692176c1b4c5d91a790d261b48d4282970d241b9839f06de176c59d801709ea0e44195844b08be11a461e814b045623c46a7439f9a86176469e8b270b9213d42e68d410722112c22f84690f7a1e9439c814b1a720b9432e865f0cfa1ab43398d450d8e12f20a5c14b02c214dc221841300c10e4627a85c9088e111424f85310a6e11f403086810ce6264c33b437386ce34a21b4c5dd1ac10d261b483490bb60dca1bbc43309da105a1b9c1491a290da61a4836906de0dcc1bac5db1acd0dce00b85c90bb62cec1b98447089223a4225846909061ef403087a909d61a043ae834b0ce619dc17e83ad1a9e1b241ad88b086e7149c25887cd0eba0bf440f8d4e86df17742ed8d6086d30d241b3c5db1a690d266948d431a7e176469e83e306920d961aa896909ad0d562ad8563088d0d266a185cd1a82176469e8017164e0d241be834b8656001c4bd84171242120c219806108d2111c052820286932c9c26c84eb09f612bc3e387c304f61e7c3de844b088e1114293847d004206dc03080091a3614cc07a8d451a721ab41a38692868b10cc030405982be016219fc25b12590cf629e849f04f21122193c7a9064d0a0614082c2865710dc20b4327918e0fba10dc21b05850bf617286c285d706b44e342cf86b21dba165c2c3045619543b942a789ea1d8a151c1f103de049a140c2f90ced099623a831a84c309cc470425f88d2018211ac25704e601741a585bb0467150c021423185ca08261a3852b1d8907ae35686c50f4507a609187c102550766293844b088d072611c825e836b00742fd41ab847223b2074c49d01d1068601e81e8832b118c43d417b801a1e720b3c0ef07e9059645b822682c70a3c11a41618c9e23da0adc3a90d8102d607d80b481270e9c049414d8f3226a20a5c1030a9d04c62b383ca822b193c41a41118c9e206a075c49d01d5037e1e383d5062d03761a788ae81ab0c5411340b58c920c4416c40b38abe1ae2057c37f0d321ae2049c69d0b0a1b22025ceeb0d79010e2d981ed03de0f240d0804306ca26940f681ef0342010c1b2809304121a5c2e5861504ad010e05781a10166010c0bd81ed03e207bc0c0888f065614440f988490da2024c2fb81e30d1a15cc1c9804b12b6152c1b586b3106220cc37b848f09221254151894f12ae184446f404b80860e4c05980af034205ec0f681f103de0604447832b03e6212436880930bee078c0258549129e183430c895711be0d9c1de404b81260684059804302f6060402583930ae61a3405781ed03e207bc44785110da20762025c1ef03e607b44248491092a253c3068956808707cc0f780b3034202d40bb884f02fe225c1e885bb01ba152c2a485470a5206544c386b900960144021895e8097024c0d080b301ba152c0ca80b502ee07bc0f9884f01aa263424a82a9015e225c19585110bee07b406f81c702ca1ca40b1850706ca189431e404383de260c0f9884f00a6012c0218981102e0cdc1f9864b17c5037e0f981ef109e125415480df0efa237206ec1f303de02cc0d080b502ee213c06a898d0aea02bc44b85110da2024c2fb81e30d5503560f780b3034202d40bb8575015e225c28886d10126078c09880d512be04442d482eb03e607bc4278897065614440b3805301b9044605981a1016a05dc0f780d512be07cc427849301bb17a44c040d5812606840598177026207cc0f7884f0aea02bc44b832b0a22) (ReplayFast.packedGroup 6 0x42e08581bd0535042e137800705620abc38c810b041d06f6003826f0af2058c123809b021606f4107823700b9091e12387d905ea01720dfc1bf053a16720dfc0f501e607d414e84030d3206fc1c883af0b3e112c34680170cfa0c6446685dd18f11a6600b829d0d2e190400b867d0d191a5e2ec8df68cfb0b9433e46918bba3752346c5d91cdd1a262a084488c7b1774702403f807e18f2343c229019e01aa33ec74b0ef2229a336c6df058d19a62b880ba8ccf001c23485508c8300e447e429d81e20a72287c0f51b010a762e8850f08060e4423281bf053a1902306c7e90ee9143e14e85d901e6173c6d5829d0bb203d428781c709c201d42e78beb0c6e39842f281bb09263a0a2f2c34711d5143e2e78dec880b00e44b14247848e0bcc107429d8ba2143c14e8404883f03c46c0429d8a1e0a742228475088e100c2f284e10a4e00e403b84b30bb21f143e68e991d6620ec207841f08421074142860d00060f9c33681c7028e050c05d8669017d183637680751b99143e07a85d90a1e005c26481e50e961de4306450f81ea138400b829d088e149c20185e50072176425987cd0dda01d42e682851bca0a046fc429d88061794333829d080b176430a431f8486041214ec4e108061794333844b007201dc3368075038e132425787c50f861f34759883b0f3e1bb40a1814707d60044287831f083a101405f829d017519b62ee84e1000e13242578ec10f8a1e9441d83eb083610841428dc118aa090c11283bf05f2057c0a246678cda176400b844b0072199c203881700ea0a140788d7a8cdb13843334669863e0a7614e87888ccf112c264861b8c361ef2330c92d0179197e0788d8e8cb703c46cb465381e2368a2f2c653072206fc07a83af002e19542438475002e11ac22585dd0bb2196c2f2851f0f52182e3ae86ef002e182a2f2c5c917aa322471c825f09920a840198681041a369426c85e48cb717642108407192e0a0464446558992165a329c1bf0bba17642cf8e048c7b00f46ca4391872218f40df46418b3e18da31ec5d90bba03dc2cf8e508c6f17742ec8e428c2b03c46c54391837e03d41d783908c1b03c46d2860b85ca229a2f2c3150ced0e461c885dd0bb2173c297c59f1c85148e2e78e188723176429180f10a5e10841c885cd1b7514be2e68c968a47111c2938523002e14bc2ec85dd0bca03c41c8859f1b311796203828189920a02297c5d91912108423cc4c908f1148e2ec8c6f0992108400884788a1701a4033841b0452148a0dfc1bf0c290d263e28eb7107605f60be8146837f03dc0df85cf0bf506fe1a483af01ea142c2f28285037e173c61a8b2d05ca003c2ee852f1a7506fe0df846508d6356c68f8d57068e14ac75585e708d906fe07b8007088e11142c185430b6e06fa2f2c5cf1a8d041618a822481cb001c072860d020a02721d7c0070c16038c31b80e301e20a141d785df089207c40b785e48c6f027408285de8c17182c30ac3490b9e354a305c60b08ca0d24307c5d91ab1183600380e5093201a2305c0f1088e03dc29385cf01ea17ec1a48d2d1a8e343417284e109661f342ee875d1a760b0c121888a8c1338842ed8dfe832f110c0cb80c6875f110c1d745fb80be35522f3c75d10491796243825e8bbf001c48642a18842132415083ee8b530d6c12b45a78b9a3a122d2c5d91cfd0ebe07183af0b0e031a2cfc72f0acd16762ec8e26875f038c75080c7075e07722cbc449088a149c22586da8acf0a540b241ad807a06b44d8450b8b9e34b21c0c5ab0b6a140209bc26904ad017e02f8349026e0df400385670a160e0412185528b2b22141f745858aae159a09bc05f0692173409b457f84be018423e84448abb13641954137826e0df20dfc1bf0405104622484450b0215742a14335899234fa09bc10b01ea001c16f8335082e2484195841b04060e0422582f707aa026c12d813706e50ce6241825e866b03d419a409b81361edc05143358aae0bdc1ea83d7066a0ce420889368aa7001c21b806c86eb0dd469f438385ee0e0c092434980be154c1a4431d88d60c74471457983de07cc04d4529834e062a1c0c383070214a42bc45538716154a2bcc3cf07060e04076809a8aeb00f437445738b06150a2b7c32d06f20bda11ec23d00b9154e010855304c200242b3c0f513f20bda2a9c55306f9155e1c0837904ad154e4fc80f501e60bdc1e183cf06f208d2249c1650526124a236c6ad0d250cc60ff86070e561d1a10dc75d0435052e1d4805a80bf052c02f85cd0661027e23680e5013d11c601084710aa306fc051454990420b121c8c4e1007a1522198c38b06610d162ec8d26866706ec38443318722131c4d183cb02ca24dc147829308fa120c076880f0a9e0174120822506620ccc09385f5037e0d122a7c021037a09cc04d454d8842205a2a4c447088a149c23a84b30f5a103a1c8c5490bb20e422a5c4c91ac915262648d5c8a8f13246a5443f8032090c072843f00d514be0dd84930516096c13982690f1e017417c8293044d14a605184a30135097e22f825e8a3b090c112451184b609cc3c7805d05f22352283c435082d14162c7867489cf112447484e686130174184823f044913ce2c381da89cb0ebc0f044cb83e207bc09144bd856203b2208c411101e17d2110c2f90441017e1c5805e897307f426587488927))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c41e881ef07ae15aa3fcc7930ff2173407286d3173203d449b8e0d08ea1d8c19488031c051fe63c984c90b9a03d4072878f0cfa1fe2401c27f02c91fe65e880f3126e378c23a8e71065209fc14381651c6d1fde2648efa8f2703943fb80f50992039401f87930b9a399a3c9c5cd01ca00fc3c98e1e8fef00fc00b85cd1c3d0c2614983088fdb1f343d487df07de112c20d8447082e149c74847e988a601c43ef40e58ba203921f5c4d90a4e105c223841b08960faa3e0c0f301ea377a291c3390a7214cc2bf4493926e0a740b243e9920209521f3c5db1bc90396072812f0f82148c07a80f30926005c00883e707d2370c5c48c65126e11f424184850e7e10dc0ed8d2b038e27c2249c0f501e603943e0852308a6112c264859512f6124c3b7848500be3282249c5f70952001c5b58cbf090a37942ed8dcf03760f2c24985608a4717dc07287c101ea148c00b801118ca0f2c70785db1bf5148e07a80e50f8213241f8876b12f61e9426c8ec10656105c258841b0866149c3f487d9090a2ca46198339005e148c65047e981ea03cc6e18c5916d6121419c8d1d0eae32fa3ecc03512211f06072803f01e613243f4844b01ea382c6ef87c1002e111c29384b10f9a1f6437647eb8bb639a23f4c03f01ca03cc07a8e0b1bbe005c26487c10fbe1f6603a8d490b3e39a43e5c5db1c651f0601f8035007635242cf8e328f6f1cd40c647ab84fe075239ec0f31b8d03962e880e48673112419c84468d63071c77d4247852625bc128824683b307641f840e581ca1ac2212c78f084903963d380e4821709bc145810b04a91bfe24283b7126d19562dd85c503de07cc38c84728b2b1f343d48594846b0cac42384d908ea12bc3e28eb3107602ec0a180cf0dfd039626482350f561954072852d8ece176c39e40e5802200040b9812f014e071c07283010bb631bc19584d90fd612ba072c011002a2e146658c63126e0cac21b80e5090614b439f89f107ce27ec3ac83388cab1eac26486550b3212143b385db1a511eae01f8608877b176c71042358bee13242cf8585046a0f2c1de80150022306c56d893702ca11f4149828f01da1eaa1dec4a90b320ef46178c9d005e1ec603986aa8b3300d403a86aa846b167c264803f172234bc0b2803500ea071c149828f0d56005466881bb172205cc2548493046a388c1a0852b0b311ac626487a70d6203cc6e087ad8bb63732358c5f7007e085c2cf80f31b8e2d943588165126e00d4149828f079611f462a80ed00221aac0388cbb0f57153c0dd805c8f4f13243cec0170f2719f43c7c3191d861e263de81d983b212c23b7c03512c51cf65c2873d1a511d9e69a8b9d0e791d966a18bbb0e791d8e180803b00ea071c336c6e90dc21de433681d48ec3070409343ad8cee0eb42c7475b88a61d5a3acc43309d6105a3abc25d0f291cfe1aa89be8a0f13ac283473d9366121449a46538b9a194a396c0f301e235ca394c3a503b91c9e07a80f11b391b4607b86d08e4b1384491469181ee1a42391c0f101ee365238fc0f101e635c238ac0f31a4d183630682c68e2303dc0798dd48dff057c2ef46f78ba21baa371c5cd0dc506f607b81bc8dd703dc0788d868dc703dc0788db48db703c46c446d981ee03cc6fa46d381e6372a2cec173020206f22bac7050e950bd6374867c807f03dc01f4113838e1b2c08987350682061c12c852705e90796700859f1a6100fe2e8803f03ca167201fc0f703ca15d401f86d181e203d46d041bd81e603c46bc403f837a004c2ba81e50cfa03cc0788d7900e619043748d110b3e00fa0dec57503ca06f407b80f119691b1e2ec8d008d8b393c2cf8d648d8716440ee457581ee15d42ec81e50b9e39fa343c5cf19ed15d601e86c30aea03dc0f286c50e961a1a362c0170dd201cc348c0f501e63782343c0f30b9a1a4403980f5002e00143cf86e50e06001c736845304ba205c466808d0efe106c3438c848d2303d46f0457581ee1b0c00b81e50cfa005c2ba807300e203cc691859f0d211b0e36180f7037a079407a8cec8d8703cc00b81e5037a19f4361864101ee07940de8ca70b3e177467046c381ee3312204c0f701e6348c2cf8dd483cb03d42e7840903ca1b062ec8e608d7701c468c440983ca1022359c4c913611a7622980730fbd103603986ec881306f42ec80f501e603c467885cd0992369400a84e1007a26c43b587cd08a61bb40398de28393103420489c08357175c0038cb115f21a746578011014e058c60b81ab039223944b7810704a21f62358cdc10b3e3462350cd7f0b3e341a291c45300e6205a0f2c1e5037a176435086b1002a174429146b18bb207942e885cf1c3207942ec81bd0d621744350845309921dac27086148d6317342e88e2a8d571f7c376844b0f9a1aa645084468d4b01c437646a18ba2335a102c255040a088a0f2c1e5002e004c0de85cf0b4b176467c43ed845207e20f2c5a50b9e03c433e86411d860c642ee81e500e61ba42ba840d081212cc293844708960fb46c8859f1a1907962ec81bd03ca33e234ecc9b0b3e32ba34cc0730dd1169607985cf0bb219f46f681e5899207920dec5cf0379117e75980ba872303dc07a8e5c81cb117c072844485eb112414ec27f08ea0ca211bc5d91bd906f607b81bc841f0a1c19441bf8c821d2a0dec1bd053a16920dec5d1037d) (ReplayFast.packedGroup 6 0x20f62ed86ff01e2042c68a8cb9006e20f2427c527088d20fe41f83a9094e176c01d86ff0e2a03cc0858cc9109e217626487e8907f0ea425380f5107d215e0398075195520fe2ed803b0dfe042c41f8075038e213c42b883d19e1215e01d83010cd9213e00a8011020e309a41fccab107b132434e483781e63102388c0f31af50f0629583c08d3b005434e44a7894e176c30a460181e23632253c4a70bb61872253c5db0c02176c01d8301075219f425346e388221062253ce2f0a560d1c1638eb70ef2136420c84a7090a004447e8d348cfb02a4767461d81e63732300c0f51c1d129e1958c6e840b03c410243a981ee02a4003867d107a129c1d4861c894f001c25343a9907a19f407b80a9000e041c1d480110e221804054800707c620dc11d872d04fe08442dd85c5076e2ccc194895d08ea1112300c00701522ed409781070752004437f893702163b3c371837508ea338472987f10652114c35686270c0120f633e80f70bee02a400386eb1c02199c1598c6b0022206e5ca86ff02ca24dc14e8d308c3b03cc30e44a78e461cb40788b56856710dc12182230be201ac25382b28cfb03dc33e80f71052206c41ac5db01e236da40dc1070bb600ec64a80110dfe042c6b38d0100ea071c08984530f2a20ac2b8882e8cfb176c33e41078496053c08385528e23389c601872d1ca118765ba872d1ba90ea6573872d18f10ab632685ca8473176c388421391ea239411c861d044a084c15683a913f201723f6c485108d1cb641b823b0426269c108413b831a04ec16346f781e6317a371c0a9176a1bfc48486a1002a3382350c6a11a7d1b6e01a8d3e8d431dbc6ca465b805a258a329c9b31a89143e7678e06815303c405440e988ea107a054c03f015203a41f580f51b3e17443d38d84883f112c22243eb81e203dc6d6423f8bb63a1a074c0a901d208fc123c0f50e5908fe07a80e90152194c0038ebd01d202a436884c90dfe17dc6858075047e00dc01682470cbd0d9e12d8858847f08fc00b86ed0fd9091e1e58c46847f03a405485d103cb143c07d841e81d3001c75e823f015203a40f281bc847f02a407485d1040b03cc6b741ab8762163a0b1c4f5082d03a62e683eb035602a407481e50db503a60038ebd07d613241b386ff035602a40038d1316b601d449b810b196e005435580e5005a196c6278163040a03a411f82468ad707c42dd83d103de0f5c2e084d70ad50fae0d580a90dc50d9e3e687a909620fac25741ab8bee02a400383670d42005c00881ab1d7a35fc1e58c428357005437f80a9021603c40d546a186ce1bfc2fb86f70ba2001c75e85f7015213240f285951afe1a841e58963005a310a37bc0a9000e206c37b872300ea0bd41e5802d1d7a03dc626436781520d9c00b85db0ba218521b3c6ff015220d426481e50b2a03942e88366906b206c03a80370ba20bd4375483381ca20b60788d14903703dc0788d1083cb005c40d417582ea0b12072c03712c502a607b80e5015217440f288298bb6389a362c0f51cc91a4618088288bf703d46a541e58bf602a407281e5002a00443488e0119c21bfc0854691815203942e885a718d5079605480e503ca174470041e58bf602a407286910ba20792348c5d1015203945ca893702ca11d413f83290ccf03cc6e445fb81ca00fc05485d11c3902a607a80f70151169e2e683ca8153039401f80a91cca169c37f8d4a8b4f17ec2d380e501522f3401f8e65002e24dc23a820f1cdd17ee05480e51c6a169c07280a9179a00fc73280170b3e05946a5827f065211d449b45a78152039434844098dde1d7415140a9802e07d407283e30812169c33380a900760bd403985fa815303dc07280a9002e169c33386c48b4f02a42d346c58b9a1b122d3c0e50b9a1b62204c0a9007e10242d385db0b9a3a222d3c0170cce173441644098152039401f8409020217346f84409807e169a1d7c0f31a4502a61d781f507c6005c072840906021e4412e80a90bf703dc2fd483181ee19f60798df68153005c20483010f22096c12a8257074600ec17a8217075e0b940fa812f014e0a6c1e783d507b60ac406f82f7126e21cc24180a903c22732204c0170cfa0ebc204866701ee07d407283e3106201cc2fdc6ff0bf6329a418c5f701ca1e5c41886ff1a7d20c62cf83cb1871199e01a851180ea0bd2204c0e50812039438880e5075e005c01a82f500e203cc17280f716ea331449b8165090611f4149828f0a22199c3ac8060875f20c4172801703ea039401f883306020bf43c8877304ba1d0c0fe822b0bb6324c1d78cfe906720d42cf8832906b00fc07b8e46906700fc07b8d5c906300d400b80e505ea01d401f80f301ee37ba417c25b00fe095413f80b88f57089411182f90f5520b601f8e490b3e357a240c48909020182413c5410c6920760798dc08ff339c42ed8e368f271bb41fac4c90b2903962e880e48613150422340e58f2603941fa4235851e0c22072c6ff002a005c072805f1939039600880170006000407284c90b9a08d20c3c0030002001c31a88e308d6149c23a84b10f8a1f1c75987330176061c06781a7013908d63698c6d038e08d21fac7930ff20fd240dc4c9102b16542a5c2e5054d0fd607286ff07ea03d42e686ff01ca12a46a68d690a960b942ed84251a8108fe003823f10e920260798d24900b)) (q (ReplayFast.packedGroup 6 0x5400b80110152172c32283e901520814264839701e2091a1cbc3470a5608244e38efb05c21f1c3e687330eba062c1638397060a1e1c2b487c9081508160038205106e084c38f43e98022005c2ed8615020e21f2123c0070c02366c1098c52837b176c72740e581e2039412380a91d9e36e42e582e5037a0d1c75587730eee1d0c0fe82290dfe344403a86cb006e00b46ca8c4d044a19bc19541bd837a039607883e9048e08c425383e90152172c32284c912f611f424180e48bf70a9c3e644a787d202a42e58645048e08c46cd842589920b9421244798f9a1ea43c443e98152172c322824701e20fa4079871f1afa1324172878f06961de440387cd058a22cc34584b0848f03c41238479094d17de0038271124d129e2ed8db688f3091c33e847902e61bfc371847d0906039426489c70bb620cc3e640e58dfe044c6de8b611a2e1d6426480e500c21f3423386a888f3091c1f4c5db0e21091e0788246875300b463f42b38a5611e2123c2470cfa044c05480071b2e35fc6ca8d9b0e3e132410482df0751091e33e80f1056602a408980f1048e0afc0b986e308fa120c3ac81bb04ea08ce1e485bb07a20d84119427580c20594233828f0526111c02e855f04ea188a159c0a905650ea6138821485670acc0798b428567001c3968204848f001c6c48b5b0e59086e71c80e51a9d08662c586c8822703dc07a80a90b96086c12382b3094e044c00b85f70432176c37f812f02e62e9469c8937038e11d423e84830652076c13f86270c6209641bd82550c8a0d8445589491419086637f821b048e0acc2538113002e0ea45ea8d4f007624dc03a8475000a0ca43a1827f04320fa2253c2b304360f042ed83ba8567091c10d81130b3e0acc36882650bf50ace07a82b284cb005c03a8035038e1b9437080050f561ccc3a182291d4e096c12a825704fe0d0413242b3894e04bc12381730152086c2cf85cb0226005c32286e308ea12ec159876f0f9a18b44e342b38152167c2fb800707c62ca415944bb9aa22f644018328894f03d410d82470776086c05485cb0226005c07886451b4e132429586ad10e2102c3f7882306821a3c12b862509750f661a0846c848f086c12382810436176c0f2428181ea20fa123c21b048e02a42e5812f0bee001c1f1864901e62dac159421b81ee0f6405485cb094e086c089801705020d942ed86ff025e2ed469f86a1126e209423a832904fe18c432282591ca60d0448b43659ca21bfc3b18d66850304bc089801706ca01d414043658b3e02a42fb800707c62ccc159c36505650f6605485cb0c8e086c41882390436129c054812f0bee0f8c003875901e62dd41ec82b28cbf1c2c31546559a7e1fb463c459d890a1062253c21b094e1c8c05485cb0c8e20d2253c21b0152172c2ce85f7094e1a142e580070c8e03c43ac86e316ae120c23e82b306aa0182253c64701e23b3c6dc432781e236fa160c4690ac10a0601a81c70d961b84002866d0f561cd43a182f90452089c0fe827f0582099619482650319086e08980170436129c05485cb0c8a044c00b84c905ca0a044bd83270412136420b848501e2106c6a28d9b07de1dbc3d4462d898e044c0fa85f70152001c078862c894f044c00b84a704371324172828109b2105c20d83ef11de086c3d444a78152172c3228113094e132417286ad0f1e201c459462d900a0ace49b8165090611f4147829303761d64159870900ba01842ab8760894f132419384a68463132411843278226005c17282810696136419346058a560d1c287c075006a071c3db86ca875b0eb433944a781e6376a1e0c0f50cbd0eee07880f51b490ea607a8e38866b005434c41e581ea03cc6f24113866a129c0f28113075203c407a8d7f1bf61bfc6948075038e02a4287852b068e1fda19ac4a703ca044c40e41e583ca0cd437f80a90b96044c1d48ecf0c920eec6958b891c2201d401a81c702ca24dc264827f08ea271c05f862d0f990eee19a83a90152172c3248ecf0dfe044c1dd8075006a071c1e0852b068e179477d818d09b2131c3988419100a3acc23a886d02c90f0619a80a9022617dc0038ba102ca24dc13f8475065200441598c70877712a41cf83c11a6d07961d48113066a07940548ecf0c0214ac1a384c9077515f61a38918866b02a408980f10bee001c0798b6502ca24dc147829308fa120c15981bb0eb2017438480610383155c0e08355024d0a260798cba85072c9c4848c9e82270ea425380f505720f8c2fb865508ea1bfc42e8875095219a407887e902160cd403a8035038e0a0c60e801508a61dbc372832902261fc42b88627105e1812141c1c7006a01d4008882b0d960ca408985710e561ddc13f862705120a0c05d825904aa03441a0825b19b60b1c30182fb0af90cd66188c9f005e0cd434e47e9988a342400884c90fd1195649b8655088919a637f8bbb0eca31f4078810b126e01d401680111b32339423a86e5038e034433445ef8bde08923dac26d0f6921f60788c5090f72b744848c1c8fd302a45a48c45121200b43f48cae90bb21d438f86ff01e6042c68d8cbd006a005442e48758bee02a4003872d04760f6c2e282250ccb190c2e585ef8cca17ba41bc0f1106d20fe0798dce907b0d8402142138f32084a253c3a9094e20fc41e487381e203d46d3483d8bb620f4388c0f10e21) (ReplayFast.packedGroup 6 0x6841ae82ff05f621141598725035e1014150841d00e6115c3d987bb0f7205441ce81910ed2123c400828d045e036c131863b0db902be0c386e70c6a157c057420f84620d1c032852b0152132420585dd0bb21ab411c8e04830f09dc19d406581ea027c03281871c1639a404f8bc90152091c3e5418781e20d1c0c38065013e03d405484c902e614ac003821b041e01d477d81c716a61cb46c2420f9a5e2cc41234187830e027c26483470a56102c356820f1d11019604f818701ea08c47338e69002e027c0788d9f0a56132435689c70816176c3e683411c661dbc0328d4884370a541bd821a846b0c7431a41878992061a10dc0650c560e841b04187815203d40b98187138e1f0c3cf821b0c6a08d4223421b81ea02a40b98187049a12a410d8572849b271c3e1879f088a238c11ac44b0f7a08d210dc0a901ea05cc0c3809f0b5616dc233855f088a188c245825b04ee08d407a821a846b271c3e6875d0f8e1ccc295809f1c1633441a380f1016201cc09d8d848437271c3e18743013e08c47538ceb045203c4058811b1b3e00ec719420f8bb639220c3c5f704e2061a0f2c5d903c9041e2a18446813f12a404f40b1802a1ec204fc0f5041e004400b8015014a001c08380b117123194666850704ee11c404f806109f60caa058c0a90bee02c4584420f84ea05cc05482650b96192476780a507c608d4140824d0ad61bfc49b8475041e13244e387cd0ede086c2ed8d38841f38ec739820f1aa10a060548ecf10e60f0426489c70dfe1f342ed821a846b05cc05485cb0c923b3c05283e30b3e1024140824d0ad612ec3e6876f0dda01cc49b8235094e328225dc16504fe167c052893708ea12ec1948547138d09362fb85b3049910262cf80f1015221cc1d784c91a1608d44e380751016311a13ac265014a09d2140c59f006a00bc5948235186509d605485cb0c9213244bd847d090607942ed82810eb206ec13a80f316d5099607a8113814a044c3fc80a5022602a45e880f11b4610241238e0d0dfe09946a64107802e00440834409822603cc6f143af81e22d32083c1131c1a041c64343658452233a19dc46b0c450a2603a8347040909ae00b84c90812165211ccbbb0bee39520eac011005a258c2ca41bd838e07520c3c3c907a20d8412b40eb845203960af8552814b029407282bf01520f8c0038ecf037a1bfc11c81730dc611f424183af0ad2061c19d85070c4e018423384470a4e157c311825b04ee09ac0758437065601ac26c82290c02005c753828906ca1d2c31685db00ea1952316c2050db61ba2300ce291a6238041a383011125061e07280a91d9e05cc3718483075e15a437f80410022129c1448365030e01cc03a85db193d061e0088205030e38022b4c2bf015209321d7c0e5057e1bfc0548ecf07c60ebc2b486010a0e08d4313c5bb09ae2012300cc6b04ca30e22b4c0a91d9e0ebc0b986e30dfe0104253856900e601d4653456981ca00440c3881a875f05cc3718483057e09362fb824d0b76150a11cc0a9037a02942b08831075e1bdc11c82358a0e24dc241847d04690ebe0528561126e06f437f83af01523b3c020856900e203cc2538cc48ad3029405481bd0ac217dc333801701ca061e17281868ac303cc5ba41bd81523b3c05280e502261b6474783471d1a1bfc6b28075037a389400b8265040a393a0decbff048e06f21f4c8291c010cee63c85db19290b060e3818c85130d041a38e291ca6095c180825b0f21091e003872c830f00bc3cb810b9d361de444c40a581ca02940b980a90b96191408586ff0dc611f424182890006005400b80110992091c16081c7030e041c7828cd885831bfc05482c0848f05cc2538247068e30a2144c0a90b96191405281730dc6120c23e80e50dfe042c14484c90b2a1dbc2a582c18582041c1b942c18a0e001c1098b23046b059413a83cd04690a2605485cb0c8a05cc37180e50dfe042c25384c90b2a1dbc2a5817301520a2401786ed00e612b42fb8c9c85132b442fb8c2e849b17dc1e480070bee1ed441e424782e6129c60a8c29038e132477f410b8152172c322817301ca044c1238003002a005c37f824d068e14ac2648efb12e6071c0858ca8849b303471689091a05091e05485cb0c8a091c0728113000e1bfc1448793058200d4109824d1ad50b0601d80351a81091e08980a9048e02a42e5864501ca044c37f82890f2600d40178c3a851301cc03a8d6b1952042c126c2311a65091e00a8017002230946368aeb1211081601d8690814b02940088017002a02a42e58645040a03cc37f86e3090609341448635048e150a144c0a9000e332414485db042632f2126c4a71831029607980a90b961914072812f057e1b8c24183e90992165437780a5020e10dc19584d90cc61dac2f685f3089608a4121824d088e203c2a1855f0c46096c0fd8dcd0bb62072052c1130152172c07986ff0c8a1b8c23e84830eb2132416084a7095a01842338355088e149c052855f0962188c3e1879f07de106c20b86630be61c3c093833b0e110b06241847d000e20245bc807100c20b0466344a7800e11ac2b043e98dfe02a42e584a709921654376803b006a346c1f48c2c894f00bc3c943e98656090c3378224848f09dc238420582261b4c079810718c103960728205002e1bac00880f1020e3132102c0e50006))) (q (q (ReplayFast.packedGroup 6 0x72626481c8847b0ffc1fe8513121508e623283fc846314ac287422f8ae215ea09bc137053506060c080da8277132409d40db80ca002401385dd0bb6036c027803b1c4237345ce87590ece07440c1807119ad086e01387b4842717542fb41b78c8e06da08fc01f023d082600c87dc83ab006443b41d189921aaa0c1c1830a760ce20d0c5db1879060e19c85350afd04fe013813e829b149c287411b886e17ca027c0650aee013a058c11b0e5e0684120823c809f02c402784e10306053411d896d02361324150859903aa30fa0c1c0b1009e07942cf84c905421e9c2cc8c2e816302c40c0c00b00ca00220bfc34103a23a6a0a8c03d09c20c040c08151030605fc3064181860200f427086cb035e060410240b183ca013c01e85dd09920a84058879d18c6174443d417d82fa0b1a0f2c0650ea107662e8872c81bf3a743cd40db89920bf43ae8478809f013c06d80df1d9d04ee3e687a903b1037e2e685d1057e019425483e30dfe1e9c06f83cb0eb20024005813b073e15ac249413b8b322c8c6178523005e04ea06fc5cd0c8a04bc15f80df0f4e174437f80650012002c26485991a522c8c01d8523027702c464e40df8b7a13ac21986810cee037c49f83170c860cbc2fa40db9d9e1744264813b01b504fe00d8c68827701943ce8b910ace34bc2bb859881b713243ce8608813f092c0a7404f82e60194254804f013e3a2c132813f099216646b6409f809e027c2e8813b00ca002400584c901b504fe24284110b3904ee104813f0f9a1ea426484b1095e149c26c84470656112c1f887bd002231c2027c09f009e17441178239048e1324109404f813e17342e8824d04361bfc26489c70f8e013c13d81e50275086e0b982bf0436132411882131a5d09362ed824d0dfe176c26483470a56084c20586ad1a8109361188dfe813f027c1268e8b0dfe098c01a8d6c84cb005c7528e2e84c7304437f8d6d00ea132435580b1002e34144848e2e849b027c117823909920d1c4e382130f9a1d7416382f9044a08ec123c2310ecd08e62648347138e084c3e68d610eba197a117c4c9068e271c3e6875d058e0c04725876504270d1c29580750d61027e264809e815f179c349409f813e02bc02780650aee036e15f8173043601942cc8d631d4a165430580da815f02bc04f42098bb6393209fc60b0bb6381a057c5db09b2013c7268bbf065631fc01780b119ce02bc4848e06815f005c40a404f89be13742958347138e082420587c70f861f3436783710e661e7c3ae82c7027e04f40588efb0312000c2ac83f107de1234027409f813e12bc3e6875d015e08ec11282f905860b7c0a741d591160d72057c4af0f8e09ec0b982bf0b9602bc10d81e50276388c06d83cb03aa31c209dc52b068e1a543178631123211b469940af895e05cc15f80af0436079409d8075006a071c05885e519b104ee3e6875d0f8e1ccc0b982bf01b63274295834700e604ec05841e5895e182c3e6409f83ca176c10981f5045e0054008809f126621ea117c4af0f9a1d743e387330ed61dbc22584470a4e08bc03984530162395c1a3813a845f07d414189b3013d084e0b984af0f9a1d7415f827104ae09541a083a3058a0d8416f837f042a188c005844b0ed5079625787c704f6084c2ed81e48427176c70386090a560d1c34a862f0c62246429641e5895e1f3400b861b0ede112c11886531c99072e16f8e9a8393005c4e0419181e236120c0c7210302051a0a8c03d09c20d24259409f9bfe2ec44848cde80cb19f40a88011002e019404f80a9039602a4003873d0392084c0c888a48397001c2ee85d911221874396821315dd06861898299044d05460328151045e06820a8c1e502a2072c0d080650bb202a4003861d04261cb41508aee83cb01940f281a082a306840328151045f1764388415182a206820e5c1a100ca072c107c5d91121072e2ee81a0839303cc62e41ad8be60af432141a1813e01943e081ad0e7a027c03281a1114a02a40798b73048d06b604f80650342109445241a1813e01940c8c5db01e637ca06dc21b1a6d01960c880db00ca176419341918322036c03280a9000e068400b80110bb238bc1098c988343036c0c880f502e601940d080750bb2086c6b641a1899206b20c8c0db00ca062c2ee80da8317176472c41518d660b942fd40db80ca027c5fd80a9000e054471180db0e5a39320a8c065013e05440788db282a3005c032809f01b63934032809f01ea05cc10d8d630992166206dc065013e176c7454065832206840a880db00ca03d404f80a9000e062c00885d91c1e084c64441a1802e054406d806501ea027c0c5819181b601942ec83ba831705cc27089ef0f9a101410d849082a3036c03280f50bba176471c40db82a2083c10b80db00060054264839681b70544118820f042e0d1c032852b09920acc4e382090392101c3e287c30f9a0b84171835d07ca1e7c0c3840501b5054611880650bb2054206dc399068e14ac20586cf07de0fc418285d9084210742aa87870f0a1e043a0877d0f721bcc3a6883901b6115c117828d1de617fc2fc859b055614920c3c0150819054629584e109661f1c13d873306ba0bfc1a383e50d26054400180150bca062c0e587c9116a3bca0a8c52b09c212cc3e3827b068e1a4c357846d0f9a1d74162837107ca1b3401e87c51076) (ReplayFast.packedGroup 6 0x4c2dc801b15aa00b40ba86e50ae219820bac0f9168a0216009807104b63a6a02bc0a700ee05c407c81ef03e2015c12d82010416049407b829f16ae2b54032879516a2112c3b84057866e021403880f903e607bc0f886f1004e2d3409280f7014a2d4423c811f0e36175c56a841b042200341148056810b029c07c85b30b8a2d4c2458039066e01c40b882df01f207cc0f681ef03e221bc4298863010a1bc40138b4d024a03cc3748b430ef205d219bc17101f20f5c0f983d103e2034456a801b066e16e42d182f6866f05c408780f901a21d4456a430380263a6a0f1c527080d073e0f681ef08e105c622b8171004e07362e081ef0b7607c4181812682e3115c24980f916a20cdc57c845316b6112c2e081ef07a216ec0f8812709ae05c424f86b903531734311417181f2115c249844b16a20cdc57c85c10b7607c40f78b45024e135c48a8b43089a11442488b1d13462b340f981e304b6111c2228475096a12dc265801b15aa03440e681cf0352212c420885505ce142438b8170835300b4038801503c63a6c17381a8839b03440168071002a07cc0f681f10176210c38387430f3e1dfc02a83ee835306a40168071002a07340e78187000a1ea43a183ef0efe108c1168620866f115c19b449381f2124458e89a308ae2d442e081ef0b7607c4093833709ae2be407b801500e2132c1f8801b0f521f5456a449181f212441db8b52892303e42ec8b5c891f0274246c0470af111e607c81f303e200b401c8ad5023e2d4a238c53f033d06fe3e881be88b300341b8cad50fa2047c1b88b4888af00a426580f503e207bc09384d11262173c20443378b8207bc2dd81f1024e0084181c4d701ee132a0b1c6450ced012e181864d00960d9419b8163061e08920b1c3db07920a6a025c41700963b3c0b185cf0ba215aa1a6c34d0a1e1ba45b48ad916ca1d2c3cd42d781f22dbc596850f16a1012e2dd83d11d9e172402585d106ca0f6c1e4835b06061a8c338829b05ba161416b439f86be15040214365876e21440f981ed0dae1f6a07cc0f901f607b40f8836480af0e7c02b43bb80ca2f321d7c1f303de006404e40f981f204bc1d781f103da03e41dd85b117490eee07c83ba884b007c28643bb8eaa1b52164c5c10b8a100c22082c8873707cc0f7839b132a220c03f8a3481f303e41dd80f908ae03f40f681ef03e210940924457857e0f441e4804308ae0d8407c80fd09f2206222bc1ed03de03e407e819e884b12d40ab440783da07bc0cf43e583de07c426885be877713e430940f987ca0afc1dd85fd01f2101c119441d801e08ac74f44119d56003c410440d83de07c416f89af1d8910267678232880f07b40f8831502aa00fc76743f3815606ba1ddc3bb07cb0afc0f781f101e20f0401481250996131c16f81ed03e205540ab82f909b21d7a1ddc3bb17e50f062e085bb09ae07bc0f88125004e15aa119c5b304650eee0f681f101e21d1209ac3ab150204d44ec43ab827204cc4f9439f8dfa1b821b8c5dd16a50d961888154861b0c345d5431d849e17c218cc24300cd0c362ee8bdc83370f441ed819a808f112c2e285bb07c6257402380f104b60c6418e80f5061a03dc0328ae700ca2ed45e680a50fa50c7607a8065061a0c7407b8b56863b07cc0f686d700ca0c7407b8bcc863b019418e80f716650c7600b806501ee15840528ae717e610843ec430d80ca0c3218cc065000e0c74186c0f7172906fe01b80351691011e004801b008d037e01880de808f096c1f185c50b7625741b885270156110c1b683d107b609f430b861108960c340f981ed008e2b6c0638ad1002e2b3c22581f7063217c420a822915ca06fc3bf431987c617042e2841b0882147c20c87a508b2136476084b315cd011e1f1844b0b82171400883650a8a0c64023874b1d4e08a42f881f70836110440b802d08b22cca1b2c3d707a20f6c1e48b030f2a2c8c1db885117210c3612d83d703e607b40f783d107b60f24186836516062d940ce825101961e54591436584b60c341b28afb073e1e54590439f83e607b41db86d7073d0d96055825b03e607b40f78521033a0944065831907ae0f441ed83c9117a081c0bd87030e8e1e8c75383650a3d0c6600881ef03e2165c26380470e9628440ff404780221c1418c86e90a3e00b4023808d15e90c360f681ef03e22b6c56c80170a4206743df8ae706822b7c2cb84c7024e0b7c186439f96d22b642818b64873b13840d7437186da0dc21ccc5db16b90e5e4288bb086ff177442f437187c617142dd895d07a20f6c13e861703da07bc0cf804307c60f441e4837106c2172c166c5c103de16ec0f882cd0c9e21aa1b8c04306b6172c325856a86bb05cc08082070e9e1e54573434d805a00dc56e43498b8207bc2dd81f109ae049219dc5270682010a193c0330a990c8e5c285dd17210c760f981f10a150c4e26984d500c10c2e37c867e85b3192416c4305861e0bb611282af044d0b8e32483f285c301d41a642c18ba20c8a0edc3ab02b2076a15ec57900c2097c2a8414b865a16a40a5830283870c1c17682d88247048c094856503850ace03a82c0855726fc245429991a22572146c02b0df50a0e32781030985098e1aa82628503040c27c831102b909d6185854284cb031436180c884c7144c273424d8ab6144c2c08060848f0ffc20080d70985)) (q (ReplayFast.packedGroup 6 0x341008b8e820f2cb4083807d808a01f40c2c1ed03de0386079819e8097011402b81ed03de002c0038185033e02ac22180e100962cb20c2c00b009a2dbc03980e1020f146416b40e18016015c1db818517b90206010857880d312a41a4404d96160134570801900122c2c0268ae100320204022846b03e607b40f783d10b7607c403480670bd2041c4338955140a125415480e10e263bbc3e486bd1411041e0838b2d00ae071c0798b6e809b041c04085c10b6607b42e2804d01e606e2026cb2d00860d0402b81f303da2dbc16b81c7009a219a083c08100860d04254805701f217042d981f303da17140f883b717ba140427088871276280c0998a871d6e2f1416883f715c211040298aa0810302040058579008a0db425481f303de1c6407a856a8103011422180810a8a2cb2040c04500fb110c0558057009700d40d784d909c210645ee4045809601141928b0a808b213c02b804b008a0c245b781a9165a071c07c83d703da0f240408bc5020e004c0068b8f15c21e645d58317060201f44ed4107809606a4596804506122dbc02b844508ea041a040c057009606a45968035008a0c245b780750102096c19182d7068203d4378846f03962e3a0d4c04b041502261b28b2c810f015c01a86cb0e6a0222040c04b064a2c2c040804b008a015c1b28859165a071c5b7404b808a127c025801500160f5c1e883db07920c940438348830b1384090c03d035d012e022830900ae16cc2e28447088a0d9429380ab0a7a11d40908b331642013c594804b0915048602b83d707a20f6c1e48035020e22ec090839d16e504861e483d107ae0f6c45d806500960f02083c50f0dbe0ca2050c69b0351020e16f85488103020c0404089838e061419d829e810707cc0f681ef0106253c03f8860810707cc0f681ef0112020c424401d803a0b02046c1f106310126017803515a10116024837f039e02340228017066d01160468049008a015c22385270466143c57a83b710d22c3a046c1cf06fe0124022817300ae111c29381070c9e040c11981f303de028438c8121011a002c28782c9040e00f40178ae5076e2b42103c00b04b602ac74d800505be1d0c16d81fb04a208a42e38ad10f36088c5934045839e1efc024837f0466073c02b85b303e607bc1e4810715f612a4050871902420234223825b0016011429380ab076e081c364821f069901260e787bf0091041e2d985bb020d01261b281cf0b6616ec1e48049088e150c10886c916fa087c31442118b660844222404980ae01dc256837f002a08cc0e785b30b76111c29385430a1e040c1518b31007a1ba43a586f1164617745938751036e0dc416f80488547015c00a850f020616cc1e486c9043e2c9c151803b04aa1ba412d874b0de21d44591879b15a10dfe11981cf072e2c2c22385270f7e0c8c1bf4397839e1efc11981f303de027400584470a4e0dfe10582d6810307cc0f681ef138a2514040885a8647004c1914371966217042e2844115a210841cd42c996462b6c1db82c917210cde3788b0086471bc45c742338682073c3788043040a0c9408882df0156095c12c825b066e0a8c1b8823316160c0c5c7423384660dc4374874b03fe0c8a1b8c057007600f45d84337840a0c3c08a42a387b60f241db829a853f00d40e388c0840b010c2d981ed03de16ec2a180ff0339073e10281bf039e0f02119c015002e2c020e7c205046616cc2e28101039e029422283650915021e03288bc80fb07cc0f7808700fa213211dc28717d508ce5f582330bb62eaa117c22f0dc908ce22382050a7e0f442dd86b90ad617141ed892b1186174411d86430bdd08462e2848a841707cc0f6820a840b015c0f981ed07a20f241b080430a4e111412c847504fe08145e28b6f17de0d1c48c8b2d04171b5c1db830c840b0f241e8836104b209fc222847500ae07cc0f6820516d6082c00a832916521b5c1db85c284170c94584420587920f441b08445040a082c1928b1a8417096413f844508ea010c2938365064a015c57d857d15e9081600a805707920f441b0804304b209fc23a80ab046608141b28b21006a1ba4372874b0ef215c405e80d115b2082c5b4879905462d92105c3db0792085c14d4205802a015c13f847503e607b419480f7040a0d1c59f86d7076e0dfc5df420580ae081410580570ea22b4401784111d4a2c8a105c1f303da1b5c1db839684030b0457041cf87762f120dfc101039d05c60138210824307cc0f7848e811b006424683ae80af03e40f981ef00ae2be4010809d0af2011c0318b5080af03e40f981ed00ae2c7436b83991691015e090808d00ae11d4038817105be03e41008b51053e082c07c802d037d0a7e03880f903e607c4105802d15aa006c03380690452106c477420b883e1f7a100c121011a015c23a807101f211e40ba8b570dda1f3418d84b0824303e40f981f1002a0034009812082eb03dc1f2408d866e01c40b882df01f20f5c0f983d103e2131c0ba8b5709922d4423c80290b722d3417b81f50ee2112c22c80050dd21c043bc8899011905d6263805708ea05c41eb81ef07a207c407b8125004e0bdc327807703ee1112090c37116a1043e0ce819f0682149c20640578242015c0b8810f1d4904860b8805707ae0f4417b817102423b9202bc33700e205c416f80f907ae0f4402b8b4505ee) (ReplayFast.packedGroup 6 0xa020a5c64d0362052c16741dd876607720f6c361074609520f1c6b70712235a043c3a1010d078621d838483bf0e940f041dd8b260772022c4a30089076e32384f1098907661bc83a300ad07563bb8ec109ee0b1425886570d25073e2a0835f08f5073603986ba8397004400a8c1a837f31ac0328c6683730b9471c41b583b6077a0d5ce310353176c730419d886e06ca01ec0f70052134401e4199850213e4023819902c1066e01f85ca82c70c5427f8419082e089c11285eb02c606ac33c4121824200220cbc49708720ff20c7c58907fa125c0c7406b886e01aa01ec4c1007a091a0c7c03d0479061601e8312830700f4131414b807a052a0bbc03d049905d601e82aa82cb00f40c14125807a0762090c03d0425047e01e8908821f00f42404109807a1cfa083c03d0a4503e601e833881df00f419e40e1807a097a06ec03d1395035e01e80dc816f00f445740ab807a075204bc03d01ad022601e8278810f00f415a4081807a24e203fc03d0ef501e601e893680c700f40b2405b807a016a030c03d016d017601e806080af00f402e405180220a82025c4630ba60202024c109077d011e1888ee0808b0254077403d808a07bc0f980630079010e2ba817a807b015c024803d012e112c03c804503e607b40f781bf008e0d04021819d0a4e065c043825704b6066c1ae85dd0f322ed2023c045012e118c024844b00f20e7c3df81bf008e015c01e80890dd21fbc3bc81ed03de012c03f8086809701145e68bff180e1ab475582c50c0e2e5416f825b00961db2024c04900a201e204bc079012e0144024409783e607b41698096810f015c2708089010d025e03c81ed03de025c03f8048812f100c108408d8dda1ebc207404b8bae0112024c0890096011c3768049011a1f3403c804503de07c4014817501e62fcc3ff8124811b1fcc022404b8092136402287e7009501260248089008e06bc03c81bf02e601140f781f10ac200a449883c50249022603c80ab0309012602281f303e2012408f804a810f011c0d74081885a0fe203ec89d12f9012e0228425009501ee00f800880f301e477485cf008901e602285cf008a05d4204404b80ae00f40178ae4808f011c02281ef03e6018a023c045008e012c009800d084a2b6a025c047008a2c040078425159d011e02285cf00160f5c0f681ef07a20f6c1e481f102ea1bc40238b09117a1024079810f1261011e0da86f1008a05d42e7800b00ae03e42e085b3001a2b9c0258409085a01f45728501008e138403c807a8097011438d84c70de205d40da85cf03da07bc0f8840901e624c416f819f033a149c1a0804a80fb002c0f881ef01e60494263893105be1bc4022817501f20f5c1e482f9062e1e645738adf05861de476181e3096101ee0f981ef12fa01ec43c407980ae07cc0f681ef03e204f444e807b0b41012e5738ec515bd011e02b80f90b8216cc20184e10a0207cc0f681ef10ca01ec4a94045808a012c02385c10b66171402681ed03de01e403e81bf031e081402282cd03ed01f603e80f300f101f603c81bf078101e6022804b008e17042d985c50b7601e4026847280f3011423585cd03ee3ba4323840880cf1734774404d80420af2024c05703e607b401d802f00921b5c56e40498092015a025c07900ce01340058ee500fa0c3403e8bab00960edc11d8b2c80fb01e4033804d03e607bc03e8719171e003c570800b0119012e03c8067009a07cc0f7807d0e322e3c0078ae1001607c418c8bc500f2019c02681f303de01f438c8b8f001e2b8402585270086002c2bc825100ae03e41eb81ed07922eac18b830112e227240bb878b16dd01f603c8067009a002c02285c50b762c2c009800d171e2b844ae82c080cf01f40338b6e80ff149c070407d80ea022203cc05703e607b401d803517561b5c596404d809a11d418d804a809b012c29381ed03de0134070808916de011402b85c50b760ca413f895d04a90136033820b0099019e02580518a4e0612026cb2d171e01343728571000a1d0c585805716de021c0e380bb00fe0344570801b03fe0b7c0e6404d8096149c0f681ef041601340708b6e809b1b8441d86e50ae200143a1804500ae07cc0f781f1165a0ca40e3827f0176020412d80970e322e3c0fd8229009a019c570404d8452015c3cd8051175608840a0404b8112013458581f303de1c645c7804d161601f42bc825b00962f8c0df8b6f00ea015c01a80a700f20b5c74d834105be010c088853d178a0d1c5f7407d809a00845854079809601a45f1404d80962f8c02680698016138a026c04b17c620345ee804500ae06fc5b783b7165a071c01a807308961b840438eb3105e1e5407b875115c1012e02b804d00fa0edc5ee803d09c201a45b78073035e0134090804a80d301e4005806880f3015c022804d00fa0edc5ee84e1007a03e42d984a90b82140403c83f3089101a6079806880fb06a403e800b00d101f6083807d165906a60798107808a16ec2e2804d00ee041c02584730c2e12a42d9854303520ab42b541a9808a17142dd895c824301142e285bb002625745c741078096013402285bb020e004c14c8b8e820f010c1a0818505ad012e0258045009a12a407c85c10b6607cc0f68107076e2f7428081a9018e01e602b84e103e607bc2218121133e01e444341078096013408381a98026)))) (q (q (q (ReplayFast.packedGroup 6 0x316c61a81cb0fc101ae15f812f015602a42cf80b901760a5c09785c9000e211c19580c109b2177c035815f02de05b411485e102b6043c05b86750b1e23841a886b504b61a9c29384b30f8a1f0c41d8743028a00040fd40b98b3e17342e880a904aa09641bd80bb108e02e4244827d0e520adc06240bb98ea176c64740b981c609941d280c481571734054803f1cee379c64587e10eea3acc41d80ab0002004c67a80b91aa6038c2ef854f02be05b40a080b7038a031205cc0030002071c482815f0bbe033c05d80b908ea09fc12a8095088902ae054803f05ca1e4425c825b04ba08a412a8cf50156354c01a80750f9d02ae05580e30a9d01360a180a9007e00bc007804d1bce0b943c887cf0972096c03a822b04aa354c14a8e3c809b050c007802f0b9a02a40268deb05ca1e443e7825b00ea09546ab829503bd013600780a9009a079c6e882e50595079e017804d05ca077e00780a90f9e12e403a822b03b31bfc69d404d801e00bc054859f00c609fc0ef81d900f211f4241879104b609740268cc083bf02a403c847d09061e4412d825d194601363ac804c83b301d40ec41438ba202a401f8e1303ce319c0798dc500f21bfc23a8d2d03be071c6fe814300c60a4c667828f040a153c0dd805683cf02a42e8803f1c2617341e58dfd03bf02a40eec5db1c3107660de86e0839706f43ba41c392921b22094c129024e03cc1da418987aa0f3413e81ed04ad04ce298805c810f0c540ae406d804e174407a82f1026627dc16c80870429007e00f806c82fb01d414f40ab852202aa0bcc013055105de008832682a300540ef4143801a091a09cc26d046504ce07a8250821b03d40ec40ed802e072a066c5d31d75031e00b83ee816303d40e14025804a08e2043c32f010d027608081ee80ef19dc2c5867480a7001c0c7402b8f8a3a643e6803309c200ac0298475081e176420d80f500661bb401f8065000e01dc0a882390402121c42b4077883603cc01f8007013a01c403b409d883603cc6f68201090e1c5203bcded04723322029c077013a1f3401584050f8a20ec01984e100ee014c0a181c50082019405886370ca2183a058c1c5007e243c02a85d9195501de2ee80330f9a00ac37680711d8206c403b80f3025e010403280c7016200fc02a80cd1a3501560038054819b19442ec8714818f03cc6e88d1f01621942029c0530139028e2ec8de4813b03cc03e890f012f1764664407d80ca08da029c5dd00a5015606680c7013a04e446440538f9a00ac20280a301ea010401f8065021a172c2248527088a028c0af80f501e600cc3e6802b0dda1384097875d0f8e1ccc020803f080612a4003817d05f204cc03e8189058a069c16f812701a6025c48983ab00aa1a7c02989bb03ce168415d85af01da0114328821503da0f341274097855a05da03ec13305f2057c020834102f2095c02283b5109201f40298097129905f63e6875d0f8a20ec0be410d888a0774487845b0219077671886511a8d04360b380c7194102c607980070892161c279845511b20a5c12c40a3806613843e2883b038a051c17c812f01e6077420184a90162191425480a2816319ec33a8381055a163428b805c8147001c22484450b0e079a04ec2a1119500ae2ec800f0516003401585dd04dd00ae007800d051600ac020809c805700ac66b409d88ca00fc00383fd0802043404e80a3094a080c13980b084df00fc0038ce51c0a1194200810d04de028a145c065000e386409285dd1c850546730840502a214bc6ac41b785620a2c14d41ad835a17b209ec497091613ac02e413989460ff209acdd90bb2374a02ac055026901f603e8895027a04e4447409f8b0614cc23e805c81270b9412e8eab00261e32037c43d0ff6027c125806e808f040c188804709f2024c1644115836e0c3c08a42c98c9e19ea161c5d308c60f4c0ca8118837b01d40de41758c8e131208cc38d120e12640c2404b8dfe0aac4b0819507a6012c2ad817480df046403742c19b260af62ec8d98856b03fc3248359044109960718264840300a41418200831f10b40c7402b80560492156c5af0b7a1402151c45b00b9045e0038315022e056208ac2a302290aae23e8428843319dc33a83a704310a8e1bc87d705da0a8a154c45304ba1e0c1f842a393f2015a150c499094a031a14cc47f0889063e2e78417031e1052146c5cf043d0a0e01f80088503158c02e4279890a1ff2102c49d0409094617888b0837f005c128801100160f8c00480f7037d098e2ec8c8884bf30e46158c33009e30b2128c00b024909362c388d2848f01c401680d108be1b82111c64d044508f60e284d902b9076632481c305c60c3c18282dd03b2089a11dc4f5098a130420c89210b06156c4b4805c8467099c4a48056832f173c00f832b0ff610bc42385130ac616240cb805c809310f400f87fb00920022111c35b04430b6c02d82dc843f1f9c3fe842d0b120802109c6470986130429884e900b9084603a81c709c223aa105c5910a41081e22988cc840b030425e405b865a096412b893f00b501b6146806d02321c6a100c02907fa0ffc24b818483ff0e0c09441df88a6097419841a3833e077c0d141f7879e0f5417b41f38a8224ba0f8c2e51c4d07be2e4853f098a172429f8183098506c6039800d0d9506660b081830505054e07d819902a6) (ReplayFast.packedGroup 6 0x3e610b8209044e055c07c8031006e01ac61a84ed137103e60ab82090402089c07c8013001e176c61340f981f2086407dc0f906ee01d42ed86e90ef205aa07cc5bd0b6a012c07c80fa82d7398417e8daa81f303e43f34157842e0824100822703fa07bc0b98065030e01ac276816b02ad061e00b8377045208cc0c3813a846732840278c9a8453005c03a81d0844f082437f820903fa07bc10081e5044e027c06780e5045200dc10c422983ca07ee2ed8cf91cc207ec74042278a0e0822112c03b006e343210ec5db191e119421584d307f506860188037034108662ed8d58842b0b940ec40a18c6a11ac37382770141084e2ed8e78841307bc2ed82010c8a1f94101ce690f4e39e2100c0f5044507f62418539089107be2ed81ee83f70b9402641f98a7a18fa0f7c1e71d0e1bfc6b38075006e3b3c00085cd04463a3473782e5083a013464a81431a01079e48e800101dd077e20d844b120d050e00083f68187035418a80f105aa050c2c880c2810b0b94007808480070b94001411b8486046a0ecc0310839074e2e78ece839703c406c41c58c92086416e403d8b9e00f20d9c649062213fc0d983b91dd106f63238eea816b0b7c05a404789f2011a0dac5db1bed06ae2ee85db1be5064e2ed8dec82b3112c0e9415582aa247c0ac405982b208a402c416185ca05ba023c04702c1031e21080c68307145c0d6417f804e04920b7c00f04560c0425c416d892e0a02095c38d00520004095415f9c92176472a415d8d020eb20adc5d918f9032614c847f094603220abc1b502ad051e32384c3030605d20a2c3891336111a0a1c4ff02b905061e7829a8267191c10985370985033624d83d28167174c06689610c3e0e240594061888a018422341298c9e040c110410f9d161ab4744410981523ac2011c023001103ee21685cf035903e6155851700ba16243fe40eb8a5204aa072c4610545027e222809f088d00f6323803c81bf003c06f40dd8a6e04ca067c46708ba0172062c0c50026003463340c5999e003c60f40c181f6088a02dc56f00b502fe32e838f06420c2a05ec3410441025604a889a81570e2430c89b6804b243c23f80248087114c12e80430159011602280ca8153000406e409b91d2111c233805c804b00047658025121e0d5428d848700b901de26c859c8003173c000406b80ee00ec035407780ee34240188c2a80ef00dc01a8076810b00b40014077805a3112035c035005e30c2026c0730135000604280f1000100fe0788daa800302a40008daa8007001437487430825000600180a901e203d4079804d000235d2001c03f000601dc03580a900ea17442e680f101ea0f2c02680011b06312401680aa807f00fc2ed80bc80ef01dc01f40bd815200040788d908177176c73f40b98bb636aa042c001007d000e001803f81ea0132001c03f025e000a03bc0f10dfe00fe054803f000236a2035c0f50152013400080f11a1901360548391015201346a3806b04fe018c71882871cc101ae054872701e63774035804d1a8e00d40e3807500ee11d401f8e5b065202fc009800f0e1a33a46408ec1010a157425940858a4e141c07c4077815200fc03c8e5a80d702a42e88e08809b02a42cf81aa800702a401f80f11b51000607b80a90002174402682f9060237f4113803f1c2608942f185c90bc219d40dd82ed0762015c03b836b0eb217341e5812f0e1202a401f85d11c261054003858511c2027c23e81090252111a000c06b009a0c0417f82fb05f21734054803f010a010428e8e3d1c822eb45d48847086e0cac172875908ea136405c87c50f861f3475987430eba0a9c16280010006004c1a08cdd01e6096412b8dd104fe096c1a181f904521bd410482a5017a34ea05cc0a9007e38f4259852701e6374437f80f91a76337401a807501370974181408580d6013418082f9015200fc2e48085191638f401781bb044a089c176859f015617841498d5300e219d403b805719ea09841b5408585ca02a42e4809b18ea089411382ed0b3e06ec2f08293186a19d403b8057006a0dac13088e1010a307a04dc2e5015200bc04d80f31ba202ac03a81d88157003c172817f0821026e00782a70f9a1724112822705da08a42f085e304820a4c0fe8415082e015c3a484d90eee12cc16285270682095c1c486a70a0901ae026830105fe0bec17c85cd0ba202a401f85c91cea39f45f08be51c2a38fc17283cb044a089c17681bb191a08a42f085e304fe003c33a8077082a07f41a586bf076211d43a587490fea39fc1b580570eee18cc3428363058a18e41ca87970e760b842cf8d54809b1734054803f000e050c0268e751cfa0b943f087750ee61d0c0358c8d001e1e440fe825b04ba08ac3438e3f04aa095c2cf828f04fe355404d81bd032637a2035c0a90fc21dcc3a187751d2620ec2e6803f1cea0f2c1958e3f09b200ec0a2815f0aa608a40fc833f043901360798143009a02ac054806b017209fc031825504b2096c1a082c70eea1dcc41d87430182033c06284d9065602ea062c147018a071c61a40cf80021e42062c14502be0fb42a940c198b637440fc832b007608a426c80e5028902e62e680a901720f2c19584d9018237443f0803b0eea20ec74980c481830cac26c85cd079602a4060883b1d2606f469d803b018b0874075814481831dd43f040b98152)) (q (ReplayFast.packedGroup 6 0x1e416340638236018a03cc1fb0319018e03c848300c60a3c14981a502c61d640dd833300ba070402b41d384fe07e2061c017002633d204fc0fb0186027c06c81d301de39920e9ce5b1a9202646ef80751c16005c09d86ed005a002400d8c82824f01d43c9409f8236018c147829300f207f40b181bb0eb2015c04f83330aae23841c38126833f35740328d52825f005c0078c8a81f300b428840c381f604bc0618d2f01b203e209fc0871b0903e670980ef013215dc70e8dc7001204fc32d813a8187074c07c81571a62026406140f983a6055c04c806300f200243a8827f08ea008407c819f18d60734669419f8ea2002404c824118aa067c10c424180120084005807908ea018c13f802d039a1bb409d8cce825f0364077812f04821d441be824704d6328c0b18cb1013200240cf8cc0848f0df40628cf7194e018c03c809904fe11d4662832900ea091a120c2410f4e0df467a424186fa33f2097c01301de09043a8824d025e0264004824f186a347c017807305e9093e03c847500c609fc0cf81cd18b504be09787510132093c12f802f002609ac17a80731a45093e009807102c10936126824f02c63432127c071010a058c624424d849a09ac0b18d10849b01c4123c26b010a058c6264241802609046a980710ea205ac645424184821e9c6ae423f8f4e08fc17a424180e2004c3a880030f4e08fe0168c90847b00d40178c368477005c0098cb08473005c0098cfa82db004c0078c20824f05b4093423784f611b2119c5d91ce108be2ec8e828453176467841ad8b9e16f4340843b0359030e0618d18844f17240d6416d92d205b2061cd2d009e030c68342198186310a0e6c02d03f1041630480698bb218f40348115020901a608280a1020a01a408280f70bb218f42ec8e0f1c5e04142cf8d35039a37341a382191b1608762878527028d08660438104839b050408240cd843203320a0c1010a7e051a082c5d90c7a17642cf8d350072389c0a080650012002c09d86ed00e2041207cc0f9039a32ea0dbc27708d623ec0db88be8283050400085d91c32389c10e8d8b09c217747028ecf1c5e0124637802b13de187210ec1410bb204bc30a41958b9e01820a0c5d901b23862066c141136e09f412c83c706c102ce1e9819501660334245421987860f3c14d837a83f301c40fc4099813202aa109cd2900e2332a072c445089214ec0724175868e0aca043c4f901aa05d41268086822f13e408b83de84131bf426c8058820b008466b4059862a0164082417589f205d20fdc2f9047907e6006822e83ef131c76541f399a20fdc63441ef899a04ca0f6c0f301b1046e195851d0cd6046a0eec157014a1d420e7c017002a332a0dac0f71d49046e2d3811a8283095412b83a3028207b205cc0b91b2106a60068288834b11f4218419f8016067c03c41a385ca1ab40a841a18c8e172a0cfc29d00c5066e70c801118dd064e6fe801319b9061e0c38c75001a33720c3c011002a06fc60e414f85e6053a0a2cd45006a366a09ec027024104c6098814480c301841fe40b388c602ca02ac00100a903b62c4813c818b03b406240b18c9202c20c1c1f500d505ae01682f482c300d417a41578c8e03dc11d411d897e04740cf414d81ee1d420a5c5dd0fd504de00b801319ed048e01b82f4820f309c0cb8cfe81ff176c2ee8e7881f7000476740eb86820532047c3cf03ee048a044c5d31d9d01ae2ee8089011e01ac1de408f8c96172c00081f88113023c414806b81d615043448309011201ac242808f0183177411f406b83ce023c03580fb042e03040da40fb815603aa044c101011103ae035808f03ce06d2060c30908d21504413835f11f20d5c09b408f811e0a140604099861207cc04c88588183023c08480eb011e176c0838dec811f02ac07587ad015603ac04786ff0355023e2ee808f018203ac055828d19863484009803701b701c417a40c1815603ac10083e6811f030407f86890a82023c109848301e60582047c0ff01f6030400b80db011e1a242a0806502d5023e00b8d0f196600dc04740ff81d6064c07d80c101d6005c06d85db1af503ee06080fb02ae1504344814b0906058407f81a88297052c72d415780ca005c344854102ae05ae241816186be23e427281a482af055c01d8161011e052c675408f80e2023a0b0c14b1a91055e0a58d9e811f0194184844b0d121504372870302ae068c0d38367011d055e2c888e681f703ac07d82011bb903ee03280eb01f6088c65f40fb81d603ec1008d1c81f701c401b816a818303ac06080ab032503063d380eb018202ae18488f901562162060c0c107cd02ae05581ce81d7177407580fa8287384c0278d8481f7074c03581dd01f6041e032837c81f703ec03581dc81f701942bb806b01f2176c0358d35006e074207cc07300ea3272075c06b0dfe0ef2067c4c7095603aa050c64b033603ba035c5dd04121bfc05080cf0412041c10b810906ee080403580f9028603ec6868d4702c230d20a1c00b001e087207cc21701420824067810706ee01ac0f7822900be3b3a050c0cf014208240838143086a16f40c1832a819f082437f8227041207f407c809f01ca055c0678173806200dc61a40cf81f208240fe809f01ca055c067820103f5055e11381a1040207bc0ab816b00e61e9c650416b802e07420abc22903dd) (ReplayFast.packedGroup 6 0x12430485db006e383c7178e1903660ad4033864900ca13246c58dcd1c5608840e3852b02361ab41a0871c8093176c0068e0e8037006c2ed803700923864028806503020fdc6c5819b06ee049c0b28dcc809300dc0348e13030236140a4804880370a3400d40519c32335c038801503a101267098cd10092045a027c003039e084c0e84049818a01243a98cac809300543a98d82807f00a422d8461030a078402e403982ae006e00181048033066407581288027054c6d9400d8c921f92002c0bd0461000e086800300d2001400c80030036005c30740058032005c002801b0111002e27089ee800b00140a6800500060064005801b001a0fdc0008017080608d42e581e3045e1764740803f1cfe147427082e50d5a016c3378a72801b004c00b8239026e1e2c66083470422003411d400b8032002c00182831d9d006601c80190006001402481e5084d0126001801b0c1e006600c8039829a001200cc01900061a3400d8019000600140f286c0803300143c5801b000a000c00c80390092042c2ec81f0809301d434b401980720bd403a801900fa002200cc07100ea006404b401b80920012006c16901e2033a002c0030036001400b800f00f10016001804f07c200140a0808700c2013c001800d011200e421085d91cde019403180510f42369437e805909b213bc27e82530a4e026a044c6c10005021e030804f000a000c026808704c6022423a85208113040401c85d91cc2191c29f84210986131426384d90419021e3468263010e11dc7308e711ce6132402886ad02f236940a48cf0810f098c01c85d91cc201942108063099201443d0820d04123692030c03d0006100c030808901650186001804f0d1a000c0278233000600140278263007204242ec8cf10b9e06b4072847500c236940e980d480c301c401c84e1011a077c3ab404f800a050400d8003009e152c307813b084d013e001800500360a140278061042e021c01c82f500e21b1a043c42105ca018c264805103921ea43d284db0eba1ce475580bf0fc1018601c87a701b6308a027c03905ea01c42d2404d809a209c055404d81560c24234854104c20d7c35e847a803707b4002c01b000a003c006c2630005001600d80050146000a002c00500360f840014005800a006c001803d04c601d401c84050f52013407b800d037a397a026c03900ea101441287f10f5219040f380f7009a00341c58ce8809b1d2c01c875b04ba1d5c02680ad1786398c225844f05ce0ba411686ad088e176430185271dda11b41c9868e801b013c06384d9098e0f72002c00300360014346840502761b02002c2c30006006c13180050052042467785cf00c2112c3ca825b04aa39c413f800c800b000c00d8263005201d401c80050e0204240438ced04ba030c0bd4087880a1f3401c822900ea001438080d104ba05ec026808b08960b7c0d38447114604aa03cc5d9191d018e26480c6809f10840bb80e9011900ce0278d148037000c00d800f0026005c00580090bb2323c0548c268037000c019801b068a01c42ec8cc906fa02a46f680651061006e00d8344806700cc03a806310ae0df41c580a9105a013e6b3804f1ab1018e2ec80028067000c03185d9187a00cc17a40638006006e01c82f4801b11dc0e6400380061e2c00640038006018c6e3800d1c16006c0a68e1d029201240a1401b8006018c006801b19a200540248e128037000c0318e0b013e388c6e3800d1a5e006c004814d0322181470e400d80c6000c0068e1d00f214fc474852102020024245820b0b12047203cc00300c634bc6e38e0b013e388c0068e1d01ee0df401e80c5027e0d1c10e400d8006018c63488131c16027c697800d1b8e0a140f68cd1018a045c709400d9a5e01d463488131c4600347098143037e019432d86e900f100366978e23021203646688191001a1812001c08700c6000c6a4814d190603f472d814d190606f4733875b071633aa043c0630006399404980870ea1024e03180031a92320c0498ddf01fa396c097828519d504be016800f022f01c40e840fd9a920b0c08480291cce33ac3ab80c388960652049c06300063524641802d001e027c735811b098e024c2648e5a8127352416181091cce33ac0ac8756810f01940248e5a806b0d1c049400381860534061814100c600d406180f701b2354c001864700be172a001c0f7194a34840398c37001e021c687823d0005033e06a831502a9030e04f8063006a35740618d2103da1e9c6a940c39aba358c1a380cf01863292067c1090042067c00440c38f4e024c6a982c31abd021603a86e50e6614ac08d80cf035d01e637287cd0ef21ccc03c4035806a0e2c04240af815e3aaa042c063006a042411a808500c604241be80c301e637ba061c06501e6379a042c0850486147428a83f7087e0a3c0008664810b01d409781a4806b02140318049006a06340a68cfc806b01c4042851d05f2018c02480c301fa0c7c17a8791006a09746d681bd1b5d03f6024831f03ca05846d4408580c603f46108063010a01d46618117028233f208bc0630f4e07b467a40fd82c6018c038808502da324417a8035189603f408b800882c7018c0b6816300e212a40d2c085047e322a0b1c07102da02140b182f482171ba4085418d83ca33d20b1c0350396312a08dc07505d501e61a3852b13de))) (q (q (ReplayFast.packedGroup 6 0x6c420581f719bd014e0268007000a063c024803300d1013e0198007000a063c02480a2800b00cc01a80650c6e0124019803500ca001471e404d80c20126024801d001200d403285db01e6013c0268e18809f007402d8034809b060c7618737008200d403280031bda3a0c4f7852b02ea13642ce8d58809300743bc85db01e600d40328ded006a01040018301058e002403283470092060c7414049806a019407d8e1a808300d403280f50082176c730804101ea001c0c7814a808301040198035095203d400380ab1bf6063c0264041806600d425480f5000e0024055818f009500d607b8041006a0302020c035006601f201ac0410092013c02980330069014e004801d1c29013e020804901ea00b400e80ba808303d40198e35003a39742ee86c50bb6025a001c0f1009e018c0018041000e014c09282c08007000c6bf4063809e018607a802c809f17742ed8db100a6010607a804100c20194027804907d5018601980b8809f36840ab8d9e8083177401982bc806b014c71f4033813e000a011c08f000b055c01180351c7e018401986490366364415a86ff0b9608046e8805f000200147224033804600cc6fe4035804637f440f8033808238c2011c5d11d9e391415c8c751c86008c37f809500c601bc01a81311c8200cc02780e70d5a04e44448625111902ae71a80651c6102a60bf8002814b132449488b28147062c72640938bb2394202ec0930162017405b80c88103056c0cc852702520d0408180ef0c9e062c2ec8ce51dd639540f5820680af015c1348080810b1d5c02f4083868e01d4041808481370134034c0691bfd017e04d8d3b00be028a04dc28d06d1017e04d8d3f00ce350432484c900ca0f8c77488c300be006c64f81790d5a088c6a240a3813634fc0328d3901463a9400d40a381361e9c69f40a1822a026c0ab836e813f001c092409b82ae0da204cc0090306006a04bc065009239ba04acd3b01a23372049c34f05de0442046cce7002a3912045ccf900e23562044cd0100e2359a043c2bf0081020612a80d704ad01ae004806a8023005c008407d9ca21764723405f80be34ea02ec0f7026607bc267805d01ba076a016c1f5000601040168e31051a0132016c041009a01f4639800f02ae38d437f8d39005a020408b8cda81030104026807d18e61bfc69c802d02ae38d4032800f03ea0204264813b0b2e1bb423e848300ea373c04c8165038613ac2198681044e19ca03ec07d032e38c203ec15703ca38d2026c041009738e42ec8e328083013432c804d0126012c0fa808700c21bfc0ab804101121e9c0fa8061011601f2044cd3f18f2338401680da8083055c020875101121d4c04680491c7e34ec3028e44809b01341468092809b024c37f815703ea025407d804d0ea21f8c04b87a71a76374403a807c812f34fc6ea80f918f1025604986ff012a1e9c7208e451a761ab404d8dd1011203cc3f1807d00e20df466e409582ae394c71f8e4f00920b94356815106fa3382049c093012a025c1618e42812f025404981bd012d024e04a80930c8a1f947258e430142025e3d38e508127025472a8e59012e390c3f286471ca21ab404d8092812f02540dc86ad0f4e0544728838b19c9025604a86450bb21f947678e3d00021e9c0778e46812b02542ec81bd1c8e1e9c1618e3c812b17647248e4d012a38f404b8e470d5a026c0f68dd281370d1c29580ae812f39247268095007a38f204ac7a70d5a391c32381410b96374c0008347028e149c057409383da3762048c347015d023e31b8e3c811b36440ee8c44811733740388d3a81131d443c580491ba1021e47d846b11c622fc0db80e30409020648181b680ff0ea46a2407d9a7605ac63a407b866a114c12e87ef0c0d0046008801503e501e60ab8e7e8047047c000802280df175413886ff00c7095412b83a305360abc0b8405b80ca03fa02ac0671d0101160ab80fe8067203c4088444804f055c7344009836a01b42e880330dfe009401381210bba176c00480451d0d00ce01985db003a39fc01985db1cde01540248ea480ab0304019c0330572011401240338bb6007404880451cc215b42ed896d003a37b408f8033191e36ac67c81a91d05002602d8008808b019475240318992046a014c037006230f2012c0ff003b0094014801d0306085c0c78104807f05246d84025807a009400ec1f5003900d6133824502e100960378035004a3ac201ac06f001a085c01a85cf008a015401f8119088901562d6848701c901162e780291d7a09e41618189008a116c01f81670b5a121c38484490b0e015406581ff011e1284069831c806b01bc13c800d0586018c020807b01e617742ed81ab1cd2041c74580351d1101be00682c3042e04240f680cc808b111c222848704e9007600e80630bae013c03f8081043600fc133805700de02dc24381d7003e0112037c5d70bba176c10f8d60803f092c21e801e80c70a3410b8104803b0a34053801b003a17742ed8c9300fe0204225846504b61e5467f401d825a007404a806e80c3073c0c9405b82ae044a02cc0691c4101460018e00809f09240a7404982ae0292001c59f000500e60cc81290a4e0f6200dc01b00060dca00dc01b0072000c1f4401b8036000c0248dfd00ca1d44631802d06fa013a024c01b000601a41468dfe803701ac03480030036) (ReplayFast.packedGroup 5 0x8c6f980ff19fe043c03d401b82ae02846a440198026000c2ed85dd0c9e009a009c0030bb600240ab805905ca06842e785cd0006060c2ed85dd02ae3a2c07f8e89003e068c6498cff02de00fa006c02f0006002400d801d0032029c04c80370bba055c0a081bd002600d46bb8daf1b3e01d40068038806b029c01781530079004e0ab80131cd500be00180a70132176c2ee81571d16191c2e5809d1dd6000c05380990012006c2ed85dd02ae00bc2938df3021e024200cc0410006029c04c8009003617740ab801d003200b40228049006a39aa024c0030012006c00e80750245011605380991cf60a2472d401d8006007400b8044808306840018157013a06aa01ec0030bb6177401340358006002400d80170bb617741448019004d00ce6788d4f1cde00dc08b4023869e0d4c02b400b860e1a0c0194003800605040548003001600f400f818702ae00d40cc81290a4e0d040118047026a017402f850f0102364a01ac00302ae02a40da809a801b1ba4411400b8716000e00580a90006001c6704003801602a40068e4f0006114c0168e3e8007002c054800d1c9e000c02880931c8e007c37f808518f10006000808280230004008403380020712017c001028d00b600080d8805700041104015800207a2006c5cd001602a40de800d1dd238d2006c00b015206f409e808700a1002e054800b001a00b4017802b002a00cc37f805f06b2005c09d81b300ce365c3b78dd680170004006802d0446002c017802b002a00cc37f83590682005c26486ad0b2e05e420584830a4e14ac2238cbd08d203b4070864902b900ce000802d0446002c0178359068200ac00a800d002e00cc3568ee90b9a057a019c4c90816149c29584471ba6112c39280a5016a35c2017c02d00021924110400d805a0034011402d805a00ae036802f0056012a017c0011d4a0afc016c02d002b0014034400b831600540058e44803f00043a8400b9c9a055c003800a8037029c00d400b87c639347298ce7011a007c1fa83e3011a339c0058c7f108e121402f81450d49002e005802b83ea001200fc2d509fe121402f8071065601fc3c94015851a028a005ce0719ce00540ab8e530016395c229875b124601dc02f400b80ce00b2003c00106f9001637f801b00073a94000c0fb000e00140c780490066013400080031bfe007c63b400381e600cc024804d000e00140c782c30006007c0344003800200cc024804f008200d40018c5718f6002c1a3852b046e1f1a000c0330092013c01a8003000200ac005820e8003014c001802f006601240278007000a063c0208035000203cc6e9813d068e14ac72481d50d5a)) (q (ReplayFast.packedGroup 3 0x2c0068009000a000c2ed8011003e3252008c00b0006176c680822b0dfe02241ba80431d1a019c10a8e6e801b002c0048005002e000c2ed86ff0f4e007c01980290f26215c0068071056a3322006c0030bb60ad46934009800600240828003002217742ed800d005a080a008c00b0182000a006c0030016007c06085dd0bb60ad46f9864900560ad42ee80250bb602c4008800d004633fa008c5dd0012009400885db00e623140e8400d8bba176c6b080370bba0024008806b0bba176c0d580311d15002e00185dd001a004c00d80190bb6002410b81570296041410080471dd6002c6d88e8900763ba404e802d0252) (ReplayFast.packedGroup 2 0x152002401680030bb6001c03c80050006176c01686ff003e323c0008cf90116085406f8e6104ba0152000c0050006176c016801f191e003c0c18e830dfe002c6ac8021050a05246f68dab0a5601d4000817d03b239840d382df01620052005c00302e606741124007800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29645 : (runProg 6 (evenMask 217) (s29645,get4 s29645 0) p29645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h58 h67 h69 h74 h85 h101 h116 h119 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u113 (R u101 (R u85 Z2726 85) 101) 113)
  have u122 := (R u58 Z2946 58)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s29645 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,Z5287,Z920,Z920⟩,⟨(R Z1763 u97 97),Z6636,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7494,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z262,Z4858,Z262,Z262⟩,⟨Z1155,Z5666,Z1155,Z1155⟩,⟨Z2010,Z6829,Z2010,Z2010⟩,⟨(R u123 (R u116 Z3086 116) 123),(R Z7759 u119 119),(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨(R u65 Z450 65),Z4985,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1374,Z6046,Z1374,Z1374⟩,⟨Z2237,(R Z7018 u119 119),Z2237,Z2237⟩,Z3372⟩,⟨⟨Z634,Z5138,Z634,Z634⟩,⟨(R u96 Z1556 96),Z6346,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2428 112),Z7309,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3572⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3870,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z984 u81 81) u115 115),Z5379,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1822,Z6722,Z1822,Z1822⟩,⟨(R Z2784 u117 117),(R Z7535 u119 119),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R Z297 u69 69),Z4920,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1212 32),Z5774,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2070 112),Z6890,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3152 u117 117)⟩,⟨⟨(R u74 Z505 74),Z5015,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1420 32),Z6110,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2285 112),Z7073,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3427⟩,⟨⟨(R Z668 u69 69),Z5183,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1599 96),Z6398,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2463 48),Z7346,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z4733,Z141,Z141⟩,⟨(R u116 Z1024 116),Z5508,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1866,Z6764,Z1866,Z1866⟩,⟨(R Z2866 u52 52),Z7592,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z336,Z4936,Z336,Z336⟩,⟨Z1255,Z5868,Z1255,Z1255⟩,⟨(R Z2133 u97 97),Z6936,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z533 u9 9),Z5056,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1466,Z6168,Z1466,Z1466⟩,⟨(R u101 Z2341 101),Z7102,(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3456⟩,⟨⟨(R u74 Z716 74),Z5211,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1642 32),Z6448,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),Z7398,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3684⟩⟩,⟨⟨⟨Z185,Z4775,Z185,Z185⟩,⟨(R Z1119 u21 21),Z5603,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u101 Z1955 101),Z6788,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R u123 Z3026 123),(R Z7693 u119 119),(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z379,Z4952,Z379,Z379⟩,⟨(R u58 Z1311 58),Z5990,(R u58 Z1311 58),(R u58 Z1311 58)⟩,⟨Z2204,Z6964,Z2204,Z2204⟩,Z3319⟩,⟨⟨(R Z586 u10 10),Z5078,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1515,Z6290,Z1515,Z1515⟩,⟨(R u112 Z2378 112),(R Z7141 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3528⟩,⟨⟨Z775,Z5259,Z775,Z775⟩,⟨(R u96 Z1658 96),Z6541,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2669 116),Z7437,(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3854,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z924,Z5305,Z924,Z924⟩,⟨(R u51 Z1775 51),Z6652,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨Z2771,Z7512,Z2771,Z2771⟩⟩,⟨⟨Z267,Z4899,Z267,Z267⟩,⟨Z1168,Z5706,Z1168,Z1168⟩,⟨Z2021,(R Z6835 u119 119),Z2021,Z2021⟩,⟨Z3109,(R Z7787 u119 119),Z3109,Z3109⟩⟩,⟨⟨(R u74 Z489 74),Z4995,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u123 Z1395 123),Z6058,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u48 Z2249 48),Z7055,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3384⟩,⟨⟨(R Z641 u9 9),Z5142,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1560 96),Z6358,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2432 112),Z7315,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3579⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3874,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z989,Z5394,Z989,Z989⟩,⟨Z1845,Z6730,Z1845,Z1845⟩,⟨Z2795,Z7551,Z2795,Z2795⟩⟩,⟨⟨Z302,Z4924,Z302,Z302⟩,⟨(R u32 Z1221 32),Z5813,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,Z6896,Z2083,Z2083⟩,(R Z3157 u117 117)⟩,⟨⟨(R u74 Z509 74),Z5019,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u32 Z1431 32),Z6126,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2302,Z7082,Z2302,Z2302⟩,Z3436⟩,⟨⟨Z679,Z5189,Z679,Z679⟩,⟨(R u96 Z1603 96),Z6409,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2471 48),Z7353,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3641⟩⟩,⟨⟨⟨Z149,Z4751,Z149,Z149⟩,⟨(R u116 Z1030 116),Z5548,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6769,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u123 (R u113 Z2934 113) 123),Z7600,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4940,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1281,Z5872,Z1281,Z1281⟩,⟨(R u58 Z2144 58),(R Z6942 u119 119),(R u58 Z2144 58),(R u58 Z2144 58)⟩,(R Z3261 u119 119)⟩,⟨⟨Z541,Z5061,Z541,Z541⟩,⟨(R Z1488 u21 21),Z6242,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2350 48),Z7119,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3493⟩,⟨⟨Z736,Z5223,Z736,Z736⟩,⟨(R u96 Z1646 96),Z6498,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2508 113),Z7404,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3703⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4789,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u85 Z1124 85),Z5624,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1959 101),Z6797,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u123 Z3032 123),(R Z7701 u119 119),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z401,Z4968,Z401,Z401⟩,⟨(R u58 Z1325 58),Z6004,(R u58 Z1325 58),(R u58 Z1325 58)⟩,⟨(R u123 Z2218 123),Z6982,(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3325⟩,⟨⟨(R u74 Z593 74),Z5092,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1522 32),Z6298,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2389 112),(R Z7163 u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3534⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5264,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1730,Z6552,Z1730,Z1730⟩,⟨(R u116 Z2673 116),Z7446,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z932 u81 81),Z5340,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1796,(R Z6698 u119 119),Z1796,Z1796⟩,⟨Z2776,Z7521,Z2776,Z2776⟩⟩,⟨⟨Z287,Z4905,Z287,Z287⟩,⟨(R u85 Z1177 85),Z5720,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2045 48),Z6849,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨(R u74 Z497 74),Z5000,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u123 Z1402 123),Z6074,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R u48 Z2261 48),Z7061,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3392⟩,⟨⟨Z647,Z5146,Z647,Z647⟩,⟨(R u32 Z1575 32),Z6366,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),Z7322,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1014 u52 52),Z5417,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1850 116),Z6735,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u51 Z2805 51),Z7578,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z306,Z4928,Z306,Z306⟩,⟨(R u96 Z1235 96),Z5848,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6922,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u58 Z3176 58)⟩,⟨⟨Z517,Z5031,Z517,Z517⟩,⟨(R u96 Z1445 96),Z6134,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u101 Z2326 101),Z7088,(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3443⟩,⟨⟨(R Z693 u10 10),Z5195,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1607 96),Z6414,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2475 112),(R Z7366 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3658⟩⟩,⟨⟨⟨Z158,Z4758,Z158,Z158⟩,⟨(R u85 Z1070 85),Z5579,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1942,(R Z6775 u119 119),Z1942,Z1942⟩,⟨(R u58 Z2958 58),(R Z7614 u119 119),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨Z354,Z4944,Z354,Z354⟩,⟨Z1292,Z5958,Z1292,Z1292⟩,⟨(R u74 Z2171 74),Z6950,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z554,Z5065,Z554,Z554⟩,⟨(R u85 Z1501 85),Z6254,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2360 48),Z7127,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3500⟩,⟨⟨Z740,Z5237,Z740,Z740⟩,⟨(R u96 Z1650 96),Z6514,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7413,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4812,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1128 85),Z5636,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1970,Z6805,Z1970,Z1970⟩,⟨(R u123 Z3044 123),(R Z7723 u119 119),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4973,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1341 74),(R Z6016 u119 119),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u123 Z2227 123),(R Z6988 u119 119),(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3331⟩,⟨⟨Z616,Z5103,Z616,Z616⟩,⟨(R u32 Z1532 32),Z6312,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2403 48),Z7294,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3551⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5270,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6568,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7456,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u51 Z943 51),Z5356,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6716,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2780,(R Z7527 u119 119),Z2780,Z2780⟩⟩,⟨⟨Z293,Z4911,Z293,Z293⟩,⟨Z1191,Z5745,Z1191,Z1191⟩,⟨(R u112 Z2061 112),(R Z6880 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3138⟩,⟨⟨(R u74 Z501 74),Z5006,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1413,(R Z6088 u119 119),Z1413,Z1413⟩,⟨(R u112 Z2275 112),Z7068,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3397⟩,⟨⟨Z660,Z5160,Z660,Z660⟩,⟨(R u32 Z1579 32),Z6382,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2459 48),(R Z7328 u119 119),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1018,Z5492,Z1018,Z1018⟩,⟨(R u116 Z1856 116),Z6741,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2844,(R Z7584 u119 119),Z2844,Z2844⟩⟩,⟨⟨Z321,Z4932,Z321,Z321⟩,⟨(R u96 Z1242 96),Z5862,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2121,(R Z6928 u119 119),Z2121,Z2121⟩,(R Z3207 u122 122)⟩,⟨⟨Z522,Z5036,Z522,Z522⟩,⟨(R u96 Z1452 96),Z6152,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u101 Z2335 101),Z7096,(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3451⟩,⟨⟨(R u74 Z703 74),Z5201,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1628 32),Z6432,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2479 112),Z7382,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3677⟩⟩,⟨⟨⟨Z165,Z4767,Z165,Z165⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5585,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1950,Z6782,Z1950,Z1950⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),(R Z7629 u119 119),(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨Z374,Z4948,Z374,Z374⟩,⟨(R Z1304 u81 81),Z5970,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2189,Z6958,Z2189,Z2189⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z562 u67 67),Z5070,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u85 Z1509 85),Z6268,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2364 48),(R Z7133 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3512⟩,⟨⟨Z771,Z5248,Z771,Z771⟩,⟨(R u96 Z1654 96),Z6530,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7419 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3756⟩⟩,⟨⟨⟨Z249,Z4843,Z249,Z249⟩,⟨Z1138,Z5652,Z1138,Z1138⟩,⟨Z1997,Z6811,Z1997,Z1997⟩,⟨(R u123 (R Z3050 u115 115) 123),(R Z7737 u119 119),(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨(R u65 Z443 65),Z4978,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1360,Z6038,Z1360,Z1360⟩,⟨(R u123 Z2231 123),(R Z6997 u119 119),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3339⟩,⟨⟨Z626,Z5127,Z626,Z626⟩,⟨(R u96 Z1546 96),Z6330,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),Z7300,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3560⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5275,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1759 u97 97),(R Z6588 u119 119),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2748,(R Z7479 u119 119),Z2748,Z2748⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z921,Z5298,Z921,Z921⟩,⟨Z1765,(R Z6638 u119 119),Z1765,Z1765⟩,⟨(R (R Z2756 u50 50) u53 53),Z7496,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z263,Z4859,Z263,Z263⟩,⟨Z1158,Z5669,Z1158,Z1158⟩,⟨(R u101 Z2014 101),Z6830,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u123 (R u116 Z3087 116) 123),(R Z7765 u119 119),(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨(R u65 Z452 65),Z4991,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1377,Z6048,Z1377,Z1377⟩,⟨Z2242,Z7030,Z2242,Z2242⟩,Z3375⟩,⟨⟨Z638,Z5139,Z638,Z638⟩,⟨(R u96 Z1557 96),Z6348,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2429 112),Z7310,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3871,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5380,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1833,Z6724,Z1833,Z1833⟩,⟨(R Z2785 u117 117),Z7538,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R Z298 u69 69),Z4921,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1215 32),Z5776,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),Z6891,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3153 u117 117)⟩,⟨⟨(R u74 Z506 74),Z5016,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u32 Z1425 32),Z6114,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),Z7075,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3432⟩,⟨⟨(R Z669 u69 69),Z5184,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1600 96),Z6400,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2465 48),Z7348,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3635⟩⟩,⟨⟨⟨Z146,Z4734,Z146,Z146⟩,⟨(R u116 Z1025 116),Z5511,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1899 101),Z6765,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2890 u119 119),(R Z7593 u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z346,Z4937,Z346,Z346⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5869,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2134 u97 97),Z6937,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3235⟩,⟨⟨(R Z534 u9 9),Z5057,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1472,Z6234,Z1472,Z1472⟩,⟨Z2344,(R Z7103 u119 119),Z2344,Z2344⟩,Z3488⟩,⟨⟨Z721,Z5212,Z721,Z721⟩,⟨(R u96 Z1643 96),Z6493,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),Z7400,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3697⟩⟩,⟨⟨⟨Z186,Z4776,Z186,Z186⟩,⟨(R Z1120 u21 21),Z5610,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u101 Z1956 101),Z6793,(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨(R u123 Z3028 123),Z7696,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z380,Z4958,Z380,Z380⟩,⟨(R u58 Z1314 58),Z5992,(R u58 Z1314 58),(R u58 Z1314 58)⟩,⟨(R Z2210 u59 59),Z6966,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3320⟩,⟨⟨(R Z588 u10 10),Z5080,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1519,Z6292,Z1519,Z1519⟩,⟨(R u112 Z2385 112),Z7144,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3530⟩,⟨⟨Z777,Z5261,Z777,Z777⟩,⟨Z1712,Z6542,Z1712,Z1712⟩,⟨(R u116 Z2670 116),Z7439,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨Z926,Z5306,Z926,Z926⟩,⟨(R u51 Z1782 51),(R Z6676 u119 119),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2773,Z7513,Z2773,Z2773⟩⟩,⟨⟨Z268,Z4900,Z268,Z268⟩,⟨(R Z1169 u21 21),Z5707,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2028 u119 119),Z6839,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3115,(R Z7793 u119 119),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z491 74),Z4996,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1397,Z6062,Z1397,Z1397⟩,⟨(R u48 Z2254 48),Z7057,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3385⟩,⟨⟨(R Z643 u9 9),Z5143,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1561 96),Z6359,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),(R Z7316 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,Z5397,Z992,Z992⟩,⟨Z1846,Z6732,Z1846,Z1846⟩,⟨Z2796,(R Z7557 u119 119),Z2796,Z2796⟩⟩,⟨⟨Z303,Z4925,Z303,Z303⟩,⟨Z1224,Z5815,Z1224,Z1224⟩,⟨Z2084,(R Z6897 u119 119),Z2084,Z2084⟩,Z3158⟩,⟨⟨(R u74 Z510 74),Z5020,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u32 Z1432 32),Z6128,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2314,Z7084,Z2314,Z2314⟩,Z3437⟩,⟨⟨Z680,Z5192,Z680,Z680⟩,⟨(R u96 Z1604 96),Z6410,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2472 112),(R Z7358 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3642⟩⟩,⟨⟨⟨Z152,Z4755,Z152,Z152⟩,⟨(R u116 Z1031 116),Z5570,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1924,Z6770,Z1924,Z1924⟩,⟨(R u113 Z2936 113),(R Z7601 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4941,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1284,Z5879,Z1284,Z1284⟩,⟨(R Z2158 u10 10),Z6946,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3264⟩,⟨⟨Z542,Z5062,Z542,Z542⟩,⟨Z1489,Z6244,Z1489,Z1489⟩,⟨(R u48 Z2351 48),Z7121,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3495⟩,⟨⟨Z737,Z5225,Z737,Z737⟩,⟨(R u96 Z1647 96),Z6500,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z7406,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,Z3704⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4803,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u85 Z1125 85),Z5630,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1960 101),Z6799,(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨(R u123 Z3035 123),Z7704,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z403,Z4969,Z403,Z403⟩,⟨(R Z1328 u10 10),Z6010,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u123 Z2223 123),Z6983,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3326⟩,⟨⟨(R u74 Z595 74),Z5097,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1523 32),Z6306,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2390 112),Z7166,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3536⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5265,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6554 u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u116 Z2674 116),Z7448,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z933 u81 81),Z5342,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6700 u119 119),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2777,Z7522,Z2777,Z2777⟩⟩,⟨⟨Z288,Z4907,Z288,Z288⟩,⟨(R u85 Z1185 85),Z5733,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2048 48),(R Z6852 u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R u74 Z498 74),Z5001,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u123 Z1404 123),Z6076,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u112 Z2269 112),Z7063,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3393⟩,⟨⟨Z650,Z5147,Z650,Z650⟩,⟨(R u32 Z1576 32),Z6368,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2437 112),Z7323,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1015 u52 52),Z5459,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1852 116),Z6737,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2811 u53 53),Z7579,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z308,Z4929,Z308,Z308⟩,⟨(R u96 Z1236 96),Z5849,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6923,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3182⟩,⟨⟨Z518,Z5033,Z518,Z518⟩,⟨(R u96 Z1446 96),Z6142,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u101 Z2329 101),Z7090,(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3445⟩,⟨⟨(R Z694 u10 10),Z5196,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1608 96),Z6416,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2476 112),Z7369,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3671⟩⟩,⟨⟨⟨Z159,Z4760,Z159,Z159⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5580,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1943,Z6778,Z1943,Z1943⟩,⟨(R u58 Z2959 58),Z7617,(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨Z359,Z4945,Z359,Z359⟩,⟨Z1293,Z5960,Z1293,Z1293⟩,⟨(R u74 Z2177 74),Z6952,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z557,Z5067,Z557,Z557⟩,⟨(R u85 Z1503 85),Z6258,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2361 48),Z7128,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3503⟩,⟨⟨Z741,Z5240,Z741,Z741⟩,⟨(R u96 Z1651 96),Z6516,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2554 113),Z7414,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4826,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1129 85),Z5641,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1976,Z6807,Z1976,Z1976⟩,⟨(R u123 (R Z3046 u115 115) 123),(R Z7729 u119 119),(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4974,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1347 74),Z6026,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2228,Z6991,Z2228,Z2228⟩,Z3333⟩,⟨⟨Z618,Z5105,Z618,Z618⟩,⟨(R u32 Z1533 32),Z6314,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2404 48),Z7296,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3553⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5271,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,Z6574,Z1749,Z1749⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7457 u119 119),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3867,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u51 Z945 51),Z5360,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1818,Z6717,Z1818,Z1818⟩,⟨(R Z2781 u117 117),Z7530,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨(R Z294 u69 69),Z4913,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1199 u119 119),Z5746,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2064 112),Z6885,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3141⟩,⟨⟨(R u74 Z502 74),Z5007,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1414 32),Z6098,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2279 112),Z7069,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3399⟩,⟨⟨Z663,Z5164,Z663,Z663⟩,⟨(R u32 Z1580 32),Z6384,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2460 48),Z7331,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3884,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u116 Z1019 116),Z5501,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1858 116),Z6743,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2861 u52 52),Z7587,(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨Z322,Z4933,Z322,Z322⟩,⟨(R u96 Z1244 96),Z5864,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2122,Z6932,Z2122,Z2122⟩,Z3208⟩,⟨⟨Z529,Z5042,Z529,Z529⟩,⟨(R u96 Z1456 96),(R Z6154 u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u101 Z2336 101),Z7097,(R u101 Z2336 101),(R u101 Z2336 101)⟩,Z3452⟩,⟨⟨Z706,Z5202,Z706,Z706⟩,⟨(R u32 Z1633 32),(R Z6434 u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2480 112),(R Z7388 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3679⟩⟩,⟨⟨⟨Z180,Z4769,Z180,Z180⟩,⟨Z1095,Z5586,Z1095,Z1095⟩,⟨(R u101 Z1951 101),Z6783,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),Z7688,(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩⟩,⟨⟨Z375,Z4949,Z375,Z375⟩,⟨(R Z1305 u81 81),Z5974,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2191,Z6960,Z2191,Z2191⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z563 u67 67),Z5071,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u85 Z1510 85),Z6274,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2375 112),Z7136,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3514⟩,⟨⟨Z772,Z5249,Z772,Z772⟩,⟨(R u96 Z1655 96),Z6532,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7422,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3758⟩⟩,⟨⟨⟨Z258,Z4849,Z258,Z258⟩,⟨Z1140,Z5653,Z1140,Z1140⟩,⟨(R Z1998 u37 37),Z6813,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R u123 (R Z3051 u115 115) 123),Z7740,(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩⟩,⟨⟨(R u65 Z446 65),Z4979,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,Z6042,Z1363,Z1363⟩,⟨(R u123 Z2232 123),Z7000,(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3341⟩,⟨⟨Z628,Z5128,Z628,Z628⟩,⟨(R u96 Z1547 96),Z6332,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),(R Z7303 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3561⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5278,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1760 u97 97),Z6598,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2749,Z7490,Z2749,Z2749⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3847,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z922,Z5303,Z922,Z922⟩,⟨(R u51 Z1771 51),(R Z6640 u119 119),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7497 u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z264,Z4875,Z264,Z264⟩,⟨Z1166,Z5692,Z1166,Z1166⟩,⟨(R u101 Z2016 101),Z6832,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3105,Z7777,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z486 74),Z4992,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1385 u59 59),Z6050,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u48 Z2243 48),(R Z7033 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3378⟩,⟨⟨(R Z639 u9 9),Z5140,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1558 96),Z6350,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2430 112),Z7311,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3872,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5389,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1843 u52 52),Z6726,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u51 Z2792 51),Z7547,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z299,Z4922,Z299,Z299⟩,⟨(R u32 Z1218 32),Z5788,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),Z6892,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3155 u117 117)⟩,⟨⟨(R u74 Z507 74),Z5017,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u32 Z1426 32),Z6116,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),Z7077,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3433⟩,⟨⟨(R Z670 u69 69),Z5185,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1601 96),Z6406,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2466 48),(R Z7349 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3637⟩⟩,⟨⟨⟨Z147,Z4741,Z147,Z147⟩,⟨(R u116 Z1028 116),Z5520,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6766,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u123 (R u113 Z2930 113) 123),Z7596,(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4938,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5870,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2135 u97 97),Z6939,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3236 u59 59)⟩,⟨⟨(R Z536 u9 9),Z5058,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1482,Z6238,Z1482,Z1482⟩,⟨Z2348,Z7106,Z2348,Z2348⟩,Z3489⟩,⟨⟨Z724,Z5213,Z724,Z724⟩,⟨(R u96 Z1644 96),Z6494,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),Z7401,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3699⟩⟩,⟨⟨⟨Z187,Z4778,Z187,Z187⟩,⟨Z1121,Z5611,Z1121,Z1121⟩,⟨(R u101 Z1957 101),Z6795,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u123 Z3029 123),Z7698,(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨Z392,Z4966,Z392,Z392⟩,⟨(R u58 Z1316 58),Z5994,(R u58 Z1316 58),(R u58 Z1316 58)⟩,⟨Z2211,(R Z6967 u119 119),Z2211,Z2211⟩,Z3321⟩,⟨⟨Z590,Z5083,Z590,Z590⟩,⟨(R u32 Z1520 32),Z6294,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2387 112),Z7153,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3531⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5262,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,Z6543,Z1723,Z1723⟩,⟨(R u116 Z2671 116),(R Z7440 u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,Z5309,Z927,Z927⟩,⟨(R u51 Z1785 51),Z6686,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨Z2774,Z7517,Z2774,Z2774⟩⟩,⟨⟨Z270,Z4903,Z270,Z270⟩,⟨(R Z1174 u21 21),Z5711,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u48 Z2041 48),Z6841,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3121,(R Z7823 u119 119),Z3121,Z3121⟩⟩,⟨⟨(R u74 Z492 74),Z4997,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1400,Z6064,Z1400,Z1400⟩,⟨(R u48 Z2255 48),Z7058,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3386⟩,⟨⟨(R Z644 u9 9),Z5144,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1572,Z6360,Z1572,Z1572⟩,⟨(R u112 Z2434 112),Z7319,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1001,Z5405,Z1001,Z1001⟩,⟨(R u116 Z1847 116),Z6733,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2797,Z7560,Z2797,Z2797⟩⟩,⟨⟨Z304,Z4926,Z304,Z304⟩,⟨(R u96 Z1229 96),Z5816,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6918,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u58 Z3163 58)⟩,⟨⟨(R u74 Z511 74),Z5029,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1440 96),Z6130,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2316 u37 37),Z7085,(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3439⟩,⟨⟨Z681,Z5193,Z681,Z681⟩,⟨(R u96 Z1605 96),Z6411,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2473 112),Z7363,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3644⟩⟩,⟨⟨⟨Z153,Z4756,Z153,Z153⟩,⟨(R u116 Z1034 116),Z5575,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1937,Z6772,Z1937,Z1937⟩,⟨(R u113 Z2937 113),Z7604,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4942,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1287,Z5891,Z1287,Z1287⟩,⟨(R u74 Z2166 74),Z6948,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z544,Z5063,Z544,Z544⟩,⟨(R Z1490 u21 21),Z6250,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2352 48),Z7123,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3496⟩,⟨⟨Z738,Z5235,Z738,Z738⟩,⟨(R u96 Z1648 96),Z6506,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7407 u119 119),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3706⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4804,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u85 Z1126 85),Z5633,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1966,Z6801,Z1966,Z1966⟩,⟨(R u123 Z3037 123),Z7713,(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨Z404,Z4971,Z404,Z404⟩,⟨(R u74 Z1336 74),Z6012,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2224,Z6985,Z2224,Z2224⟩,Z3327⟩,⟨⟨(R u74 Z605 74),Z5100,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1530 32),Z6308,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2401,(R Z7169 u119 119),Z2401,Z2401⟩,Z3540⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5266,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6556 u119 119),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7449 u119 119),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z934 u81 81),Z5344,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6713,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2778,Z7524,Z2778,Z2778⟩⟩,⟨⟨Z289,Z4909,Z289,Z289⟩,⟨(R u85 Z1186 85),Z5743,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2050 48),(R Z6865 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R u74 Z499 74),Z5002,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u123 Z1406 123),Z6084,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u112 Z2273 112),(R Z7064 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3394⟩,⟨⟨Z654,Z5148,Z654,Z654⟩,⟨(R u32 Z1577 32),Z6374,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2456 48),Z7325,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1016,Z5464,Z1016,Z1016⟩,⟨Z1853,Z6738,Z1853,Z1853⟩,⟨Z2840,Z7581,Z2840,Z2840⟩⟩,⟨⟨Z309,Z4930,Z309,Z309⟩,⟨(R u96 Z1238 96),Z5852,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2110,Z6925,Z2110,Z2110⟩,Z3194⟩,⟨⟨Z519,Z5034,Z519,Z519⟩,⟨(R u96 Z1450 96),Z6144,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u101 Z2330 101),(R Z7091 u119 119),(R u101 Z2330 101),(R u101 Z2330 101)⟩,Z3446⟩,⟨⟨(R Z697 u10 10),Z5197,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1624,Z6422,Z1624,Z1624⟩,⟨(R u112 Z2477 112),Z7378,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3672⟩⟩,⟨⟨⟨Z161,Z4762,Z161,Z161⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5582,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1946 u37 37),Z6779,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u58 Z2962 58),(R Z7623 u119 119),(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨Z360,Z4946,Z360,Z360⟩,⟨Z1299,Z5966,Z1299,Z1299⟩,⟨(R u74 Z2180 74),Z6954,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z559 u67 67),Z5068,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1505,Z6260,Z1505,Z1505⟩,⟨(R u48 Z2362 48),Z7130,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3505⟩,⟨⟨Z742,Z5242,Z742,Z742⟩,⟨(R u96 Z1652 96),(R Z6518 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2555 113),Z7416,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4828,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1130 85),Z5648,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1977,Z6808,Z1977,Z1977⟩,⟨(R u123 (R Z3047 u115 115) 123),Z7734,(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4976,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u74 Z1350 74),Z6030,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u123 Z2229 123),Z6992,(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3335⟩,⟨⟨Z621,Z5110,Z621,Z621⟩,⟨(R u32 Z1534 32),Z6322,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2405 48),Z7297,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3555⟩,⟨⟨Z883,Z5272,Z883,Z883⟩,⟨Z1751,Z6584,Z1751,Z1751⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7469,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z957 u17 17),Z5368,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1819,Z6718,Z1819,Z1819⟩,⟨(R Z2782 u117 117),Z7532,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R Z295 u69 69),Z4915,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1209 32),Z5748,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),Z6887,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3147⟩,⟨⟨(R u74 Z503 74),Z5013,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1418 32),Z6106,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2280 112),Z7071,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3422⟩,⟨⟨(R Z665 u69 69),Z5173,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1581 32),(R Z6386 u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2461 48),Z7343,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u116 Z1022 116),Z5504,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1860 116),(R Z6744 u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2864,Z7588,Z2864,Z2864⟩⟩,⟨⟨Z323,Z4934,Z323,Z323⟩,⟨(R u96 Z1245 96),Z5865,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2130 u97 97),Z6933,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R Z3210 u122 122)⟩,⟨⟨Z531,Z5044,Z531,Z531⟩,⟨(R u96 Z1457 96),(R Z6156 u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u101 Z2338 101),Z7098,(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3454⟩,⟨⟨(R u74 Z714 74),Z5203,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1635 32),(R Z6436 u119 119),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2481 112),Z7391,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3680⟩⟩,⟨⟨⟨Z183,Z4773,Z183,Z183⟩,⟨Z1114,Z5588,Z1114,Z1114⟩,⟨(R u101 Z1953 101),Z6784,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),Z7690,(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨Z377,Z4950,Z377,Z377⟩,⟨(R Z1306 u81 81),Z5978,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2193,Z6961,Z2193,Z2193⟩,Z3317⟩,⟨⟨(R Z564 u67 67),Z5072,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1511,(R Z6278 u119 119),Z1511,Z1511⟩,⟨(R u112 Z2376 112),Z7138,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3515⟩,⟨⟨Z773,Z5253,Z773,Z773⟩,⟨(R u96 Z1656 96),Z6534,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7434,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3759⟩⟩,⟨⟨⟨Z260,Z4854,Z260,Z260⟩,⟨Z1147,Z5658,Z1147,Z1147⟩,⟨(R u101 Z2004 101),(R Z6814 u119 119),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z3052,Z7749,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z447 65),Z4981,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,Z6043,Z1368,Z1368⟩,⟨(R u123 Z2234 123),Z7002,(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3352⟩,⟨⟨Z632,Z5132,Z632,Z632⟩,⟨(R u96 Z1548 96),(R Z6334 u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2409 48),Z7306,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3564⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5280,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1761 u97 97),Z6600,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2750,Z7491,Z2750,Z2750⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,Z5304,Z923,Z923⟩,⟨(R u51 Z1773 51),Z6650,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7500,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z265,Z4889,Z265,Z265⟩,⟨Z1167,Z5693,Z1167,Z1167⟩,⟨(R u101 Z2018 101),Z6834,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3108,(R Z7778 u119 119),Z3108,Z3108⟩⟩,⟨⟨(R u74 Z488 74),Z4994,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u123 Z1390 123),Z6052,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u48 Z2248 48),Z7054,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3382⟩,⟨⟨(R Z640 u9 9),Z5141,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1559 96),Z6352,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2431 112),Z7313,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3578⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3873,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5390,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1844 u52 52),(R Z6727 u119 119),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u51 Z2794 51),(R Z7548 u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z300,Z4923,Z300,Z300⟩,⟨(R u32 Z1219 32),Z5801,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),Z6894,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3156 u117 117)⟩,⟨⟨(R u74 Z508 74),Z5018,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u32 Z1430 32),Z6118,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,(R Z7078 u119 119),Z2295,Z2295⟩,Z3434⟩,⟨⟨Z671,Z5186,Z671,Z671⟩,⟨(R u96 Z1602 96),Z6408,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2468 48),Z7352,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3639⟩⟩,⟨⟨⟨Z148,Z4745,Z148,Z148⟩,⟨Z1029,Z5544,Z1029,Z1029⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6768,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u123 (R u113 Z2933 113) 123),Z7598,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4939,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5871,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z6941,Z2136,Z2136⟩,(R u123 Z3249 123)⟩,⟨⟨(R Z538 u9 9),Z5059,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1485,Z6240,Z1485,Z1485⟩,⟨(R u48 Z2349 48),Z7118,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3491⟩,⟨⟨Z735,Z5217,Z735,Z735⟩,⟨(R u96 Z1645 96),Z6496,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),Z7402,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3701⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4779,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u85 Z1122 85),Z5618,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1958 101),Z6796,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨(R u123 Z3031 123),Z7700,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z400,Z4967,Z400,Z400⟩,⟨(R u58 Z1322 58),Z6002,(R u58 Z1322 58),(R u58 Z1322 58)⟩,⟨(R Z2214 u59 59),Z6970,(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3323⟩,⟨⟨(R Z591 u10 10),Z5091,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1521 32),Z6296,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2388 112),(R Z7154 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3533⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5263,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1725,Z6544,Z1725,Z1725⟩,⟨(R u116 Z2672 116),Z7444,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z930 u81 81),Z5312,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1787 u33 33),Z6688,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2775,(R Z7518 u119 119),Z2775,Z2775⟩⟩,⟨⟨Z272,Z4904,Z272,Z272⟩,⟨(R u85 Z1175 85),Z5712,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2044 48),(R Z6844 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7826,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z495 74),Z4999,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u123 Z1401 123),Z6066,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R u48 Z2260 48),Z7059,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3390⟩,⟨⟨Z645,Z5145,Z645,Z645⟩,⟨(R u32 Z1573 32),Z6362,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2435 112),Z7321,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1013 u52 52),Z5414,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1848,Z6734,Z1848,Z1848⟩,⟨(R u51 Z2804 51),(R Z7563 u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z305,Z4927,Z305,Z305⟩,⟨(R u96 Z1232 96),Z5837,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6919,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u58 Z3164 58)⟩,⟨⟨Z512,Z5030,Z512,Z512⟩,⟨(R u96 Z1444 96),Z6132,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2318,Z7086,Z2318,Z2318⟩,Z3441⟩,⟨⟨(R Z692 u10 10),Z5194,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1606 96),Z6412,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2474 112),Z7365,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3651⟩⟩,⟨⟨⟨Z154,Z4757,Z154,Z154⟩,⟨Z1036,Z5578,Z1036,Z1036⟩,⟨Z1940,Z6774,Z1940,Z1940⟩,⟨(R u113 Z2939 113),Z7613,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z353,Z4943,Z353,Z353⟩,⟨Z1290,Z5954,Z1290,Z1290⟩,⟨(R u74 Z2169 74),Z6949,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z545,Z5064,Z545,Z545⟩,⟨(R u85 Z1497 85),Z6252,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2359 48),(R Z7124 u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3498⟩,⟨⟨Z739,Z5236,Z739,Z739⟩,⟨(R u96 Z1649 96),Z6508,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7412,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3708⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4805,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u85 Z1127 85),Z5634,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1968,(R Z6802 u119 119),Z1968,Z1968⟩,⟨(R u123 Z3041 123),(R Z7714 u119 119),(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z405,Z4972,Z405,Z405⟩,⟨(R u74 Z1339 74),(R Z6014 u119 119),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u123 Z2225 123),Z6987,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3328⟩,⟨⟨(R u74 Z606 74),Z5101,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1531 32),Z6310,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2402 48),Z7293,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3546⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5267,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6566,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7454,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3865,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,Z5346,Z936,Z936⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6715,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2779,Z7526,Z2779,Z2779⟩⟩,⟨⟨Z292,Z4910,Z292,Z292⟩,⟨(R u85 Z1188 85),Z5744,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2058 112),(R Z6874 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3132⟩,⟨⟨(R u74 Z500 74),Z5004,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1407,(R Z6086 u119 119),Z1407,Z1407⟩,⟨(R u112 Z2274 112),Z7067,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3395⟩,⟨⟨Z657,Z5152,Z657,Z657⟩,⟨(R u32 Z1578 32),Z6376,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2457 48),Z7327,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1017,Z5480,Z1017,Z1017⟩,⟨(R u116 Z1854 116),Z6739,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2843,Z7583,Z2843,Z2843⟩⟩,⟨⟨Z310,Z4931,Z310,Z310⟩,⟨(R u96 Z1241 96),Z5859,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2116,Z6927,Z2116,Z2116⟩,(R Z3206 u122 122)⟩,⟨⟨Z520,Z5035,Z520,Z520⟩,⟨(R u96 Z1451 96),Z6150,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u101 Z2332 101),Z7094,(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3447⟩,⟨⟨(R u74 Z702 74),Z5198,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1627 32),Z6424,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2478 112),(R Z7379 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3675⟩⟩,⟨⟨⟨Z164,Z4763,Z164,Z164⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5583,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1948 u37 37),Z6780,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R u58 Z2965 58),Z7626,(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨Z366,Z4947,Z366,Z366⟩,⟨(R Z1302 u81 81),Z5968,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z2183 u122 122),(R Z6955 u119 119),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z560 u67 67),Z5069,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u85 Z1507 85),Z6266,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2363 48),Z7132,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3510⟩,⟨⟨Z770,Z5247,Z770,Z770⟩,⟨(R u96 Z1653 96),(R Z6520 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2558 113),Z7418,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3735⟩⟩,⟨⟨⟨Z247,Z4839,Z247,Z247⟩,⟨(R u85 Z1131 85),Z5649,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1996,Z6809,Z1996,Z1996⟩,⟨(R u123 (R Z3049 u115 115) 123),Z7736,(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4977,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1355 u122 122),Z6032,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨Z2230,Z6994,Z2230,Z2230⟩,Z3337⟩,⟨⟨Z622,Z5122,Z622,Z622⟩,⟨(R u32 Z1535 32),Z6324,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2406 48),Z7298,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3559⟩,⟨⟨Z894,Z5274,Z894,Z894⟩,⟨Z1752,(R Z6586 u119 119),Z1752,Z1752⟩,⟨Z2734,(R Z7470 u119 119),Z2734,Z2734⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3869,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z967,Z5375,Z967,Z967⟩,⟨Z1820,Z6721,Z1820,Z1820⟩,⟨(R Z2783 u117 117),Z7534,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R Z296 u69 69),Z4916,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1210 32),Z5771,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2067 112),Z6888,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3150⟩,⟨⟨(R u74 Z504 74),Z5014,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1419 32),Z6108,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2281 112),Z7072,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3424⟩,⟨⟨(R Z666 u69 69),Z5178,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1582 32),(R Z6388 u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2462 48),Z7344,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,Z5505,Z1023,Z1023⟩,⟨(R u116 Z1863 116),Z6747,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2865 u52 52),Z7590,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z326,Z4935,Z326,Z326⟩,⟨Z1254,Z5866,Z1254,Z1254⟩,⟨(R Z2131 u97 97),Z6935,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3211⟩,⟨⟨Z532,Z5053,Z532,Z532⟩,⟨(R u96 Z1458 96),Z6166,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u101 Z2339 101),Z7100,(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3455⟩,⟨⟨(R u74 Z715 74),Z5205,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1636 32),Z6446,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2482 112),(R Z7394 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3682⟩⟩,⟨⟨⟨Z184,Z4774,Z184,Z184⟩,⟨(R Z1116 u21 21),Z5597,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u101 Z1954 101),Z6786,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),Z7692,(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨Z378,Z4951,Z378,Z378⟩,⟨Z1307,Z5986,Z1307,Z1307⟩,⟨Z2202,Z6962,Z2202,Z2202⟩,Z3318⟩,⟨⟨Z565,Z5077,Z565,Z565⟩,⟨(R u85 Z1512 85),(R Z6280 u119 119),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2377 112),Z7140,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3527⟩,⟨⟨Z774,Z5258,Z774,Z774⟩,⟨(R u96 Z1657 96),Z6536,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2668 116),Z7435,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3760⟩⟩,⟨⟨⟨Z261,Z4857,Z261,Z261⟩,⟨Z1148,Z5665,Z1148,Z1148⟩,⟨(R u101 Z2007 101),Z6817,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R (R Z3077 u52 52) u59 59),(R Z7750 u119 119),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨(R u65 Z449 65),Z4983,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1372,Z6044,Z1372,Z1372⟩,⟨(R u123 Z2235 123),(R Z7005 u119 119),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3359⟩,⟨⟨Z633,Z5133,Z633,Z633⟩,⟨(R u96 Z1549 96),(R Z6336 u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2411 48),Z7307,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3566⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5286,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1762 u97 97),Z6634,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2754,Z7492,Z2754,Z2754⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29645 ok29645)
