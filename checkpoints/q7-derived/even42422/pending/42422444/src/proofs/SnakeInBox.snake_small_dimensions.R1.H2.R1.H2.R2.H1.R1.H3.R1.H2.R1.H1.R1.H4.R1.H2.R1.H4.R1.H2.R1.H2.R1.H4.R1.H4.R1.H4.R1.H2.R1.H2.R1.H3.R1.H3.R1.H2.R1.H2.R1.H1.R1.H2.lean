import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s22690 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 1157515273314795528) (lf 1122313) (lf 1122313)) (node (lf 65424633258023) (lf 909805195557945358) (lf 65424633258023) (lf 65424633258023)) (lf 14967038111) (lf 3391829)) (node (node (lf 44531361898505) (lf 1157533966891794468) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515697) (lf 1107975676205875236) (lf 1515697) (lf 1515697)) (lf 7584194641) (lf 9371720687753653223440)) (node (node (lf 270365) (lf 1157559260491448428) (lf 270365) (lf 270365)) (node (lf 59928820162635) (lf 1099008059235991602) (lf 59928820162635) (lf 59928820162635)) (lf 69827377979451) (lf 9297996777246626889772)) (node (node (lf 4094009357) (lf 747674509460684812) (lf 4094009357) (lf 4094009357)) (lf 14564368581) (lf 3408153) (lf 9372062984415078187066))) (node (node (node (lf 900812294652559497) (lf 76974471397388) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622839) (lf 747682203894595610) (lf 16711622839) (lf 16711622839)) (lf 1777873) (lf 3260771)) (node (node (lf 14295670941) (lf 91268122820646) (lf 14295670941) (lf 14295670941)) (node (lf 116561924391109) (lf 1125990074984054820) (lf 116561924391109) (lf 116561924391109)) (lf 66528306159669) (lf 9371720694350722990108)) (node (node (lf 12148088997) (lf 6125012661583527231496) (lf 12148088997) (lf 12148088997)) (node (lf 8707854107422429315212) (lf 1126007667170099268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727732084845) (lf 9372062976718496792620)) (node (node (lf 401455) (lf 891789697536802828) (lf 401455) (lf 401455)) (lf 8120901717) (lf 3326245) (lf 9372081006510169096264))) (node (node (node (lf 1207006484530167821) (lf 1157532865903755278) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 4094074909) (lf 7453367395972985421850) (lf 4094074909) (lf 4094074909)) (lf 1099008067021340836) (lf 3408241)) (node (node (lf 1515673) (lf 891820487016497220) (lf 1515673) (lf 1515673)) (node (lf 57729259986953) (lf 1098969576328806438) (lf 57729259986953) (lf 57729259986953)) (lf 2023543) (lf 7600842277067709333544)) (node (node (lf 26940786663433) (lf 1044909887320375304) (lf 26940786663433) (lf 26940786663433)) (node (lf 8191291231262545068174) (lf 9003074068540780544074) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1056895) (lf 9298086850338686091310)) (node (node (lf 3288719401) (lf 693632413443768334) (lf 3288719401) (lf 3288719401)) (lf 67626072694859) (lf 3506477) (lf 8855419053356566134862))) (node (node (node (lf 1215997190170869775) (lf 84671053053978) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12819292319) (lf 1125984577425915930) (lf 12819292319) (lf 12819292319)) (lf 62129722466349) (lf 3449251)) (node (node (lf 85837127663781805736280076) (lf 1157559257941311558) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7969930299079227113608) (lf 1126008766681628722) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2039929) (lf 9150566937645734903848)) (node (node (lf 8560118009301034123428) (lf 7453124193896525578252) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 63228026200147) (lf 3547567) (lf 9298239976024551850036)) (node (node (lf 7717953587) (lf 78070828908558) (lf 7717953587) (lf 7717953587)) (lf 8389369933) (lf 3293509) (lf 9372081014206750490710)))) (node (node (node (node (lf 40134926082057) (lf 1157536164036034568) (lf 40134926082057) (lf 40134926082057)) (node (lf 16577388711) (lf 1125977980356149262) (lf 16577388711) (lf 16577388711)) (lf 778329) (lf 3424599)) (node (node (lf 79724190736521) (lf 1044925280483049505) (lf 79724190736521) (lf 79724190736521)) (node (lf 2105505) (lf 882795692421578788) (lf 2105505) (lf 2105505)) (lf 7986913395) (lf 9298077826646756917264)) (node (node (lf 1319069) (lf 1157562559563251828) (lf 1319069) (lf 1319069)) (node (lf 59929625469003) (lf 1126034055449444402) (lf 59929625469003) (lf 59929625469003)) (lf 69827243696219) (lf 8043699245025388494892)) (node (node (lf 59926403915789) (lf 909804095509250060) (lf 59926403915789) (lf 59926403915789)) (lf 1761367) (lf 3522841) (lf 9371864833728054919240))) (node (node (node (lf 1269903) (lf 1157536164304470028) (lf 1269903) (lf 1269903)) (node (lf 1531963) (lf 8707610884998695272474) (lf 1531963) (lf 1531963)) (lf 9445732885817342951584) (lf 3211625)) (node (node (lf 14228553884) (lf 1157562554328760358) (lf 14228553884) (lf 14228553884)) (node (lf 179225630408775) (lf 909818389160411174) (lf 179225630408775) (lf 179225630408775)) (lf 68727597867093) (lf 9372026939125384740892)) (node (node (lf 161631296618535) (lf 8559982879317617229832) (lf 161631296618535) (lf 161631296618535)) (node (lf 5436465227) (lf 8707773038774536716358) (lf 5436465227) (lf 5436465227)) (lf 114852675792886373586534460) (lf 7600896323561772761134)) (node (node (lf 4228243471) (lf 9224281840953506480140) (lf 4228243471) (lf 4228243471)) (lf 14564384981) (lf 3309863) (lf 8855392030659290234956))) (node (node (node (lf 11611119757) (lf 1157554856136638478) (lf 11611119757) (lf 11611119757)) (node (lf 8389107741) (lf 9002893898167406329882) (lf 8389107741) (lf 8389107741)) (lf 62129453998121) (lf 3539313)) (node (node (lf 32437673631771) (lf 107760797237316) (lf 32437673631771) (lf 32437673631771)) (node (lf 99135164195684672269221896) (lf 909834881834975282) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 66528440148023) (lf 9371729708147047514152)) (node (node (lf 31338833158153) (lf 1125974681821003784) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465225) (lf 1099005860212703314) (lf 5436465225) (lf 5436465225)) (lf 2105599) (lf 8855401021365870575662)) (node (node (lf 3288670225) (lf 738668407570071566) (lf 3288670225) (lf 3288670225)) (lf 104576584825608357357961242) (lf 3359035) (lf 9298239990318203011150))) (node (node (node (lf 11745239183) (lf 1157559254988521498) (lf 11745239183) (lf 11745239183)) (node (lf 17114325151) (lf 9224470999834437779482) (lf 17114325151) (lf 17114325151)) (lf 1639371844329504812) (lf 3187075)) (node (node (lf 14832345243) (lf 1157554860163170378) (lf 14832345243) (lf 14832345243)) (node (lf 1663051) (lf 1098989367538040882) (lf 1663051) (lf 1663051)) (lf 66528306077785) (lf 9298275998224501112872)) (node (node (lf 8560118009301034107016) (lf 7305604284502109274124) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6107619411) (lf 3178765) (lf 9371846809433940754486)) (node (node (lf 11289920815357227335731) (lf 1107963581577969678) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 14832853149) (lf 3227975) (lf 9372081016405773746266)))) (node (node (node (node (lf 110511187435657) (lf 1157559253780561928) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825639465) (lf 6125057707475405668378) (lf 3825639465) (lf 3825639465)) (lf 106390194915959185433296928) (lf 3440993)) (node (node (lf 7674638256168252850312) (lf 1157560355171254308) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1459212463857270853) (lf 909817290185850916) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 8255365235) (lf 9372062961325334003728)) (node (node (lf 29140078370853) (lf 630578720125583368) (lf 29140078370853) (lf 29140078370853)) (node (lf 59929625468997) (lf 9002902928456405270596) (lf 59929625468997) (lf 59929625468997)) (lf 13946297033705831219258) (lf 9371864818334892130348)) (node (node (lf 1062952877965025444) (lf 1098955282677383180) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 65426781003847) (lf 3490077) (lf 9371873840927309676616))) (node (node (node (lf 1155085) (lf 1157554856002420748) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665754) (lf 909811792090644506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1908933) (lf 3244397)) (node (node (lf 12215107736) (lf 141302814277682) (lf 12215107736) (lf 12215107736)) (node (lf 13826064583) (lf 1098969576328544294) (lf 13826064583) (lf 13826064583)) (lf 13724936103172250681396) (lf 9371765731446508404766)) (node (node (lf 100067236446375) (lf 7231862342004387381256) (lf 100067236446375) (lf 100067236446375)) (node (lf 6375989323) (lf 1098987168514850886) (lf 6375989323) (lf 6375989323)) (lf 8523833463) (lf 8855337970971087274030)) (node (node (lf 97318524477583) (lf 1107962482066604044) (lf 97318524477583) (lf 97318524477583)) (lf 14564270233) (lf 3506473) (lf 8855419052257054507084))) (node (node (node (lf 112710479126669) (lf 84671052791834) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228341815) (lf 8560181047596826542106) (lf 4228341815) (lf 4228341815)) (lf 1621357445551554600) (lf 3162487)) (node (node (lf 6107160603) (lf 1157559257807093828) (lf 6107160603) (lf 6107160603)) (node (lf 119310502125765) (lf 1098986069003108402) (lf 119310502125765) (lf 119310502125765)) (lf 13798732086666477846582) (lf 8855355982071061905448)) (node (node (lf 89464347826477860678565896) (lf 909801897023062024) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7583965257) (lf 1108015258624950354) (lf 7583965257) (lf 7583965257)) (lf 3187075) (lf 9298276001523035996206)) (node (node (lf 11879702697) (lf 747675606824828942) (lf 11879702697) (lf 11879702697)) (lf 1126021967399051418) (lf 3375425) (lf 9372081009808703979598))) (node (node (node (lf 13892837519) (lf 1157516374705487908) (lf 13892837519) (lf 13892837519)) (node (lf 96718788214909369626001440) (lf 747687703600218148) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8523751471) (lf 3391869)) (node (node (lf 52228882915343) (lf 141302814277714) (lf 52228882915343) (lf 52228882915343)) (node (lf 181425459003467) (lf 129749620506674) (lf 181425459003467) (lf 181425459003467)) (lf 113643749955257345633878072) (lf 7600842279266732589100)) (node (node (lf 19998916652) (lf 9224065668171392303116) (lf 19998916652) (lf 19998916652)) (lf 1744981) (lf 3211535) (lf 9372062982216054931510)) (node (node (lf 11363716799950966136882) (lf 882783597793673230) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 6376087583) (lf 3162443) (lf 9372081032898448162936)))) (node (node (node (node (lf 109961364504713) (lf 738667307118895116) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639513) (lf 738675006787321882) (lf 8120639513) (lf 8120639513)) (lf 2105567) (lf 3539297)) (node (node (lf 679987) (lf 1157532867514368038) (lf 679987) (lf 679987)) (node (lf 117111747322053) (lf 1044925280483426340) (lf 117111747322053) (lf 117111747322053)) (lf 8255332403) (lf 9371864807339775852568)) (node (node (lf 160532187676709) (lf 7231763262812585050120) (lf 160532187676709) (lf 160532187676709)) (node (lf 8707854109071898132676) (lf 1044942872669470788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1144052860663316666) (lf 9298140892434703007788)) (node (node (lf 8707709976289488437388) (lf 882782498282045452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14967038151) (lf 3178789) (lf 9298239987019668127816))) (node (node (node (lf 42334217805837) (lf 1157509776159227918) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124085) (lf 1098962979258777626) (lf 4094124085) (lf 4094124085)) (lf 1941669) (lf 3244399)) (node (node (lf 1253401) (lf 141303619682354) (lf 1253401) (lf 1253401)) (node (lf 44535120453701) (lf 891803991187963942) (lf 44535120453701) (lf 44535120453701)) (lf 16712114357) (lf 9372062969021915398174)) (node (node (lf 1384489) (lf 882780298319118344) (lf 1384489) (lf 1384489)) (node (lf 5302181903) (lf 1098989367538106442) (lf 5302181903) (lf 5302181903)) (lf 8523800639) (lf 8855355985369596788782)) (node (node (lf 104465417232526) (lf 693632411296284686) (lf 104465417232526) (lf 104465417232526)) (lf 67626206978123) (lf 3244331) (lf 9298276018015710412876))) (node (node (node (lf 1171471) (lf 1157532866709061658) (lf 1171471) (lf 1171471)) (node (lf 4228309023) (lf 1044919782925287450) (lf 4228309023) (lf 4228309023)) (lf 1117024664621220008) (lf 3309943)) (node (node (lf 12550643867) (lf 108857154650145) (lf 12550643867) (lf 12550643867)) (node (lf 128106595147913) (lf 108857154650162) (lf 128106595147913) (lf 128106595147913)) (lf 139654621749462) (lf 9150512894450206359592)) (node (node (lf 97318121824393) (lf 1098953083654389768) (lf 97318121824393) (lf 97318121824393)) (node (lf 16174948559) (lf 1126035154961088594) (lf 16174948559) (lf 16174948559)) (lf 3416479) (lf 8855355988668131672116)) (node (node (lf 32439284441139) (lf 8560036925811680657422) (lf 32439284441139) (lf 32439284441139)) (lf 6241869901) (lf 3547567) (lf 9372026969911710318676))) (node (node (node (lf 9346855575561) (lf 882795695575695396) (lf 9346855575561) (lf 9346855575561)) (node (lf 2105535) (lf 90165456814116) (lf 2105535) (lf 2105535)) (lf 201219084517422) (lf 3539325)) (node (node (lf 10671579279) (lf 1157554862176436328) (lf 10671579279) (lf 10671579279)) (node (lf 14698520779) (lf 1062977062656868402) (lf 14698520779) (lf 14698520779)) (lf 9445854496202495295672) (lf 9371765739143089799212)) (node (node (lf 7315267629) (lf 8560027917512914272268) (lf 7315267629) (lf 7315267629)) (lf 64327403610181) (lf 3408145) (lf 9298086856935755857978)) (node (node (lf 16443154597) (lf 9076680867865308987406) (lf 16443154597) (lf 16443154597)) (lf 8523604047) (lf 3342667) (lf 141303619682337))))) (node (node (node (node (node (lf 22541666230281) (lf 1157516372826439688) (lf 22541666230281) (lf 22541666230281)) (node (lf 65425170161703) (lf 1044913185855520782) (lf 65425170161703) (lf 65425170161703)) (lf 17114587343) (lf 3424597)) (node (node (lf 82209907429036952849072140) (lf 1157536165915082788) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515681) (lf 1125990074983792676) (lf 1515681) (lf 1515681)) (lf 7584194609) (lf 9371729694952907980816)) (node (node (lf 270361) (lf 1157560360003092588) (lf 270361) (lf 270361)) (node (lf 51132458688581) (lf 1108015258624950322) (lf 51132458688581) (lf 51132458688581)) (lf 68727732068443) (lf 8855337969871575646252)) (node (node (lf 7315365933) (lf 8707610877302113878028) (lf 7315365933) (lf 7315365933)) (lf 14832804037) (lf 3424537) (lf 9372080998813587701818))) (node (node (node (lf 1171597) (lf 882794047046451212) (lf 1171597) (lf 1171597)) (node (lf 12416622761) (lf 7305658335394219212826) (lf 12416622761) (lf 12416622761)) (lf 2105561) (lf 3309923)) (node (node (lf 12080873624) (lf 1157552658723962918) (lf 12080873624) (lf 12080873624)) (node (lf 1630279) (lf 9076897052742051069988) (lf 1630279) (lf 1630279)) (lf 68727329415253) (lf 9371729701549977747484)) (node (node (lf 12148121765) (lf 693629112761401352) (lf 12148121765) (lf 12148121765)) (node (lf 8707854109071898083468) (lf 9224416979728653418564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68727329366109) (lf 9372080991117006307372)) (node (node (lf 4228243495) (lf 909804096046317580) (lf 4228243495) (lf 4228243495)) (lf 5973385241) (lf 3162407) (lf 8855365009061525962828))) (node (node (node (lf 10537279629) (lf 1157533965415399438) (lf 10537279629) (lf 10537279629)) (node (lf 8389107765) (lf 882790194863439898) (lf 8389107765) (lf 8389107765)) (lf 1908841) (lf 3441009)) (node (node (lf 1777817) (lf 1157533969039278148) (lf 1777817) (lf 1777817)) (node (lf 57729259970569) (lf 1107976775717765158) (lf 57729259970569) (lf 57729259970569)) (lf 69827109511283) (lf 7895990182247599030312)) (node (node (lf 31338833174537) (lf 1062924286098292744) (lf 31338833174537) (lf 31338833174537)) (node (lf 999913480378728590) (lf 9224434997425697816650) (lf 999913480378728590) (lf 999913480378728590)) (lf 1056893) (lf 9371873826633658515502)) (node (node (lf 3288703017) (lf 8559982882616152113166) (lf 3288703017) (lf 3288703017)) (lf 50033349713947) (lf 3326259) (lf 9298140911126400680014))) (node (node (node (lf 1216014783430656015) (lf 141297579606042) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 17114325175) (lf 8707908122574102265882) (lf 17114325175) (lf 17114325175)) (lf 68726792233005) (lf 3473785)) (node (node (lf 10478164998020239958028) (lf 1157562556476244038) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8560226109437932765320) (lf 111056177938482) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 66528440393833) (lf 9150666016837537234984)) (node (node (lf 8560081976655523119240) (lf 639588118403596300) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6107603027) (lf 3178761) (lf 9372026952319524274228)) (node (node (lf 63225878470707) (lf 1044913185855258638) (lf 63225878470707) (lf 63225878470707)) (lf 8389369885) (lf 3342661) (lf 9150666044325327929434)))) (node (node (node (node (lf 1188989886728896521) (lf 141296371646472) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3825655861) (lf 8707908115977032499214) (lf 3825655861) (lf 3825655861)) (lf 761937) (lf 3539291)) (node (node (lf 97316510998665) (lf 1157552658589745188) (lf 97316510998665) (lf 97316510998665)) (node (lf 9445588753034933305504) (lf 8560172045895129923620) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 8255348851) (lf 9371864802941729341456)) (node (node (lf 1319065) (lf 1157562559697469558) (lf 1319065) (lf 1319065)) (node (lf 51132458688525) (lf 1126035154961088562) (lf 51132458688525) (lf 51132458688525)) (lf 69827243696187) (lf 8855355984270085161004)) (node (node (lf 90673421238059478307602444) (lf 76971317280780) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 65426915254355) (lf 3391773) (lf 8855365006862502707272))) (node (node (node (lf 1663119) (lf 88520081948684) (lf 1663119) (lf 1663119)) (node (lf 3959840795) (lf 9076545766473557393434) (lf 3959840795) (lf 3959840795)) (lf 2900082) (lf 3309929)) (node (node (lf 12282224793) (lf 141300398063666) (lf 12282224793) (lf 12282224793)) (node (lf 179226167279687) (lf 91264968441894) (lf 179226167279687) (lf 179226167279687)) (lf 68727597867061) (lf 9372062967922403770396)) (node (node (lf 161631833489447) (lf 8707556831907562078216) (lf 161631833489447) (lf 161631833489447)) (node (lf 52232104534087) (lf 9002920943954426413126) (lf 52232104534087) (lf 52232104534087)) (lf 139105067180221) (lf 8855274920576303972398)) (node (node (lf 516143) (lf 1044912086343893004) (lf 516143) (lf 516143)) (lf 14564384969) (lf 3326247) (lf 9371900864724097204300))) (node (node (node (lf 13758603405) (lf 1157559254183215118) (lf 13758603405) (lf 13758603405)) (node (lf 12685107381) (lf 9076680874462378754074) (lf 12685107381) (lf 12685107381)) (lf 66527500509225) (lf 3178869)) (node (node (lf 50029859676187) (lf 141300398178372) (lf 50029859676187) (lf 50029859676187)) (node (lf 99135754527527676485877768) (lf 107757643006002) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69826975260727) (lf 9371765736944066543656)) (node (node (lf 57727112224777) (lf 7305793433487435923464) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465169) (lf 1108013059601662034) (lf 5436465169) (lf 5436465169)) (lf 2105597) (lf 9150548926545760272430)) (node (node (lf 7583703081) (lf 7305649321597894688782) (lf 7583703081) (lf 7583703081)) (lf 138003407790235) (lf 3440955) (lf 9372026966613175435342))) (node (node (node (lf 13892722831) (lf 1107970178647597082) (lf 13892722831) (lf 13892722831)) (node (lf 516153) (lf 9224480007033692536858) (lf 516153) (lf 516153)) (lf 1639378441399271468) (lf 3219847)) (node (node (lf 12684861581) (lf 1157559258209747018) (lf 12684861581) (lf 12684861581)) (node (lf 50033081294923) (lf 1107996566926999602) (lf 50033081294923) (lf 50033081294923)) (lf 66528306077753) (lf 9372062974519473537064)) (node (node (lf 3959808045) (lf 693631313932140556) (lf 3959808045) (lf 3959808045)) (lf 7718232147) (lf 3244301) (lf 9371864823832450269238)) (node (node (lf 1482805) (lf 1125977980355887118) (lf 1482805) (lf 1482805)) (lf 16980353237) (lf 3293511) (lf 9298276037806919712880)))) (node (node (node (node (lf 110512261177481) (lf 1157560353292206088) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825639449) (lf 738675004639838234) (lf 3825639449) (lf 3825639449)) (lf 1827037) (lf 3473761)) (node (node (lf 7674638256168252833928) (lf 1125990077601628196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 178125984563269) (lf 8560199067492894195748) (lf 178125984563269) (lf 178125984563269)) (lf 7986896979) (lf 9372080975723843518480)) (node (node (lf 1315079681447624741) (lf 5682236760618164142088) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 59928551661581) (lf 909834882371895364) (lf 59928551661581) (lf 59928551661581)) (lf 13946306040905085960250) (lf 8855364991469339918380)) (node (node (lf 1062946280693858444) (lf 1107962482066341900) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12618104422856315822162) (lf 3522845) (lf 8855392028460266979400))) (node (node (node (lf 24740957921293) (lf 1157559254048997388) (lf 24740957921293) (lf 24740957921293)) (node (lf 104466222637210) (lf 84667898675226) (lf 104466222637210) (lf 104466222637210)) (lf 1908901) (lf 3309933)) (node (node (lf 14362591384) (lf 129749620244513) (lf 14362591384) (lf 14362591384)) (node (lf 14362935495) (lf 1107976775717503014) (lf 14362935495) (lf 14362935495)) (lf 13724918087124272185396) (lf 9298077834343338311710)) (node (node (lf 11678318759) (lf 738665111182671880) (lf 11678318759) (lf 11678318759)) (node (lf 52232104534031) (lf 1126008766681727046) (lf 52232104534031) (lf 52232104534031)) (lf 8523833439) (lf 9150485876150976970798)) (node (node (lf 105015105872015) (lf 1125976880844521484) (lf 105015105872015) (lf 105015105872015)) (lf 16711884953) (lf 3522857) (lf 9150666036628746534988))) (node (node (node (lf 112711552868493) (lf 141297579343898) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341807) (lf 9002902905366661087258) (lf 4228341807) (lf 4228341807)) (lf 1621361843598065704) (lf 3211639)) (node (node (lf 50031738740763) (lf 1157560357318737988) (lf 50031738740763) (lf 50031738740763)) (node (lf 128106595147973) (lf 1107993268392067122) (lf 128106595147973) (lf 128106595147973)) (lf 13798705064518622036022) (lf 9298077839840896450600)) (node (node (lf 97318121824421) (lf 8707773004689676255240) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436416017) (lf 1126029657402867794) (lf 5436416017) (lf 5436416017)) (lf 3252619) (lf 9372062977818008420398)) (node (node (lf 11879702673) (lf 7231871352502177021966) (lf 11879702673) (lf 11879702673)) (lf 9224371956933029609626) (lf 3408193) (lf 9298140914424935563348))) (node (node (node (lf 13892968591) (lf 141298250432548) (lf 13892968591) (lf 13892968591)) (node (lf 1564861) (lf 882795691481907236) (lf 1564861) (lf 1564861)) (lf 7583948847) (lf 3416479)) (node (node (lf 10551960966121102983182) (lf 141303082745938) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 181425459019851) (lf 134148203888690) (lf 181425459019851) (lf 181425459019851)) (lf 136905775554793) (lf 8855220876281263800364)) (node (node (lf 19998916654) (lf 738667308058443788) (lf 19998916654) (lf 19998916654)) (lf 48933972369477) (lf 3244303) (lf 9372080996614564446262)) (node (node (lf 11363716799950966136868) (lf 8560172033800502018062) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 6376054863) (lf 3195211) (lf 141300800765985)))) (node (node (node (node (lf 109962438246537) (lf 738678858970333196) (lf 109962438246537) (lf 109962438246537)) (node (lf 12416639157) (lf 8560027925209495666714) (lf 12416639157) (lf 12416639157)) (lf 1810641) (lf 3162467)) (node (node (lf 12147990681) (lf 1157533967026012198) (lf 12147990681) (lf 12147990681)) (node (lf 13758963909) (lf 1062939679261343780) (lf 13758963909) (lf 13758963909)) (lf 7718199347) (lf 9372026936926361485336)) (node (node (lf 1315079681447624741) (lf 7305550239107557474312) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8117504253868195217548) (lf 1062957271447388228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 138555311210682) (lf 9150666019036560490540)) (node (node (lf 1433647) (lf 9002893890470824935436) (lf 1433647) (lf 1433647)) (lf 16577650887) (lf 3195173) (lf 9372026963314640552008))) (node (node (node (lf 1206988891270283277) (lf 1157515273717448718) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 4094124077) (lf 1107970178647736346) (lf 4094124077) (lf 4094124077)) (lf 2007237) (lf 3285391)) (node (node (lf 1261056277933719577) (lf 141303753916466) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 48933166964805) (lf 909818389697478694) (lf 48933166964805) (lf 48933166964805)) (lf 16980549813) (lf 9372080983420424912926)) (node (node (lf 26940786663461) (lf 891787497708077064) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858300615) (lf 1107996566927065162) (lf 114912858300615) (lf 114912858300615)) (lf 115457138711704186634616894) (lf 9298077843139431333934)) (node (node (lf 855780697969049742) (lf 7231817309306648477710) (lf 855780697969049742) (lf 855780697969049742)) (lf 52232909905995) (lf 3309867) (lf 9372062994310682837068))) (node (node (node (lf 25840603766799) (lf 1157533966220705818) (lf 25840603766799) (lf 25840603766799)) (node (lf 8523341855) (lf 1062934181703204890) (lf 8523341855) (lf 8523341855)) (lf 1941613) (lf 3375481)) (node (node (lf 14698127515) (lf 108860308865094) (lf 14698127515) (lf 14698127515)) (node (lf 114912455598217) (lf 1044943972181000242) (lf 114912455598217) (lf 114912455598217)) (lf 1144050661371592886) (lf 8855392010868080934952)) (node (node (lf 101716168335497) (lf 1107960283043348488) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448465) (lf 9224435013918372233320) (lf 14027448465) (lf 14027448465)) (lf 3449251) (lf 9371864822732938641460)) (node (node (lf 3691421747) (lf 882783596854001678) (lf 3691421747) (lf 3691421747)) (lf 6241869853) (lf 3178821) (lf 9372081013107238862932))) (node (node (node (lf 26939175854093) (lf 1157532867380150308) (lf 26939175854093) (lf 26939175854093)) (node (lf 1548465) (lf 1044925280483164196) (lf 1548465) (lf 1548465)) (lf 201218144714798) (lf 3359103)) (node (node (lf 12819095707) (lf 1157559260223012968) (lf 12819095707) (lf 12819095707)) (node (lf 119860593524939) (lf 1099005860212703282) (lf 119860593524939) (lf 119860593524939)) (lf 2056315) (lf 7527109346167288709164)) (node (node (lf 4094009381) (lf 8707601870102859120652) (lf 4094009381) (lf 4094009381)) (lf 64327672045637) (lf 3440913) (lf 9371873833230728282170)) (node (node (lf 1098981675520925860) (lf 9224254820455253835790) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 6375989279) (lf 3490125) (lf 1157502079175065608))))) (node (node (node (node (node (lf 40133852274697) (lf 1157532865501102088) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639143) (lf 1062927584633438222) (lf 12416639143) (lf 12416639143)) (lf 14966972575) (lf 3490133)) (node (node (lf 82209907429036952849072136) (lf 90165456699425) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105529) (lf 7305793448880598712356) (lf 2105529) (lf 2105529)) (lf 111225898279994892218925104) (lf 9371765723749927010320)) (node (node (lf 270353) (lf 1157562559026380908) (lf 270353) (lf 270353)) (node (lf 59928551710789) (lf 1126029657402867762) (lf 59928551710789) (lf 59928551710789)) (lf 68727732068411) (lf 7600977387255553949740)) (node (node (lf 7315234829) (lf 882782497342373900) (lf 7315234829) (lf 7315234829)) (lf 16443416773) (lf 3473689) (lf 8855355999663247949896))) (node (node (node (lf 1269901) (lf 1157532865769537548) (lf 1269901) (lf 1269901)) (node (lf 12416524441) (lf 747682206042079258) (lf 12416524441) (lf 12416524441)) (lf 1777825) (lf 3342691)) (node (node (lf 14228357272) (lf 1157554857747251238) (lf 14228357272) (lf 14228357272)) (node (lf 47834058006599) (lf 882796790993535014) (lf 47834058006599) (lf 47834058006599)) (lf 68727329415221) (lf 9371765730346996776988)) (node (node (lf 98967590600869) (lf 7305604282303086018568) (lf 98967590600869) (lf 98967590600869)) (node (lf 1695823) (lf 9224434994127162933316) (lf 1695823) (lf 1695823)) (lf 68727329366077) (lf 7822230230848925761582)) (node (node (lf 3154436111) (lf 8560199054298754662412) (lf 3154436111) (lf 3154436111)) (lf 8120901705) (lf 3211559) (lf 9150512914241415659596))) (node (node (node (lf 11611021453) (lf 141296774299662) (lf 11611021453) (lf 11611021453)) (node (lf 4094009373) (lf 8560172040397571784730) (lf 4094009373) (lf 4094009373)) (lf 66528037642313) (lf 3482023)) (node (node (lf 1269787) (lf 1157536168062566468) (lf 1269787) (lf 1269787)) (node (lf 57730333745161) (lf 1125991174495682598) (lf 57730333745161) (lf 57730333745161)) (lf 69827109511255) (lf 8855220874082240544808)) (node (node (lf 57727112241161) (lf 1098953083654127624) (lf 57727112241161) (lf 57727112241161)) (node (lf 999913480378695822) (lf 9224471026222716846154) (lf 999913480378695822) (lf 999913480378695822)) (lf 1056889) (lf 9150539919346505515054)) (node (node (lf 3288702993) (lf 8707556835206096961550) (lf 3288702993) (lf 3288702993)) (lf 67626072694811) (lf 3391797) (lf 9371927887421373104206))) (node (node (node (lf 1216014783430770703) (lf 1157552657918656538) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12819226783) (lf 9076861018447473901594) (lf 12819226783) (lf 12819226783)) (lf 1639378441600868428) (lf 3506553)) (node (node (lf 10537361549) (lf 141300800831562) (lf 10537361549) (lf 10537361549)) (node (lf 8560262138234951729288) (lf 1044946171204288562) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 66528440295513) (lf 9298239969427482083368)) (node (node (lf 8560118005452542083208) (lf 6051225687487578062860) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7718215763) (lf 3211529) (lf 9372062981116543303732)) (node (node (lf 7717969971) (lf 1062927584633176078) (lf 7717969971) (lf 7717969971)) (lf 14832853205) (lf 3162439) (lf 9372026973210245202010)))) (node (node (node (node (lf 1188989886728962057) (lf 1157552656710696968) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3825655849) (lf 9224416950041839468558) (lf 3825655849) (lf 3825655849)) (lf 729169) (lf 3318163)) (node (node (lf 7674566190327676371080) (lf 1157554857613033508) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1613893) (lf 891802891676336164) (lf 1613893) (lf 1613893)) (lf 7852679251) (lf 9372026932528314974224)) (node (node (lf 1319057) (lf 5682227753418909384712) (lf 1319057) (lf 1319057)) (node (lf 59928551710733) (lf 891820483862380612) (lf 59928551710733) (lf 59928551710733)) (lf 69827243499579) (lf 9150503889449974857772)) (node (node (lf 130303739076749) (lf 1044912086343630860) (lf 130303739076749) (lf 130303739076749)) (lf 52232641470535) (lf 3440925) (lf 9150512912042392404040))) (node (node (node (lf 1663131) (lf 141296640081932) (lf 1663131) (lf 1663131)) (node (lf 8254873651) (lf 882790193923768346) (lf 8254873651) (lf 8254873651)) (lf 1941737) (lf 3342697)) (node (node (lf 14429708441) (lf 141300800766002) (lf 14429708441) (lf 14429708441)) (node (lf 179226167328839) (lf 1044926379994791974) (lf 179226167328839) (lf 179226167328839)) (lf 66528305913909) (lf 9372080982320913285148)) (node (node (lf 161631833538599) (lf 9002704737087451774984) (lf 161631833538599) (lf 161631833538599)) (node (lf 5302214727) (lf 1044943972181098566) (lf 5302214727) (lf 5302214727)) (lf 9445872510601273245884) (lf 9371783754641110941742)) (node (node (lf 385039) (lf 1062926485121810444) (lf 385039) (lf 385039)) (lf 16711885015) (lf 3424553) (lf 8855401037858544992332))) (node (node (node (lf 13758734477) (lf 738675003700289562) (lf 13758734477) (lf 13758734477)) (node (lf 12685058205) (lf 9224254827052323602458) (lf 12685058205) (lf 12685058205)) (lf 1621361844068098120) (lf 3277173)) (node (node (lf 3959660571) (lf 1157552660737228868) (lf 3959660571) (lf 3959660571)) (node (lf 99135754527527676485861384) (lf 1044942872669356082) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 69826975031351) (lf 7600959370658021179432)) (node (node (lf 57728185999369) (lf 882780299258789896) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436448841) (lf 1126027458379579474) (lf 5436448841) (lf 5436448841)) (lf 2105593) (lf 9150666020136072118318)) (node (node (lf 7583703057) (lf 738668409717555214) (lf 7583703057) (lf 7583703057)) (lf 1126021967399051466) (lf 3506491) (lf 9298276019115222040654))) (node (node (node (lf 113811198713999) (lf 1107970179386490906) (lf 113811198713999) (lf 113811198713999)) (node (lf 516145) (lf 747687701452734500) (lf 516145) (lf 516145)) (lf 1135039063399170220) (lf 3244411)) (node (node (lf 8117414157133615939724) (lf 1157560357721391178) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1486237360290627659) (lf 1126010965704917042) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 113643749955258445950812216) (lf 9372080988917983051816)) (node (node (lf 163831125229612) (lf 8559982881516640485388) (lf 163831125229612) (lf 163831125229612)) (lf 7718264915) (lf 3293453) (lf 9371900852629469298742)) (node (node (lf 64324987412517) (lf 7305793436785970806798) (lf 64324987412517) (lf 64324987412517)) (lf 14832803997) (lf 3457353) (lf 9372063014101892137072)))) (node (node (node (node (lf 110512261243017) (lf 1157562552315494408) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639541) (lf 7231862351899992031258) (lf 8120639541) (lf 8120639541)) (lf 1827033) (lf 3490145)) (node (node (lf 417819) (lf 1157562554194542628) (lf 417819) (lf 417819)) (node (lf 178126521434181) (lf 8707773020082839044132) (lf 178126521434181) (lf 178126521434181)) (lf 7986896947) (lf 7527046284777389129752)) (node (node (lf 160531650773029) (lf 6124958618387998687240) (lf 160531650773029) (lf 160531650773029)) (node (lf 100344827939109294114897932) (lf 8707773037675025088580) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139654890217690) (lf 9298086849239174463532)) (node (node (lf 1062952877965025420) (lf 1125976880844259340) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 135804250415303) (lf 3408159) (lf 8855419050058031251528))) (node (node (node (lf 42333143965709) (lf 1157560353560641548) (lf 42333143965709) (lf 42333143965709)) (node (lf 137451705696443) (lf 1044919782925025306) (lf 137451705696443) (lf 137451705696443)) (lf 2007277) (lf 3342701)) (node (node (lf 14362787992) (lf 129751030005810) (lf 14362787992) (lf 14362787992)) (node (lf 14362984647) (lf 1125991174495420454) (lf 14362984647) (lf 14362984647)) (lf 13724936101522781667380) (lf 9371864810638310735902)) (node (node (lf 12215189671) (lf 747672308289945608) (lf 12215189671) (lf 12215189671)) (node (lf 5302214671) (lf 1044946171204354122) (lf 5302214671) (lf 5302214671)) (lf 8523833407) (lf 9298059828740921819182)) (node (node (lf 104465417232550) (lf 9224470992137856385036) (lf 104465417232550) (lf 104465417232550)) (lf 1794139) (lf 3162411) (lf 9298239989218691383372))) (node (node (node (lf 112711552966797) (lf 882790193923629082) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341791) (lf 9224263834251578359834) (lf 4228341791) (lf 4228341791)) (lf 15638012073) (lf 3252619)) (node (node (lf 6107389979) (lf 1157562556342026308) (lf 6107389979) (lf 6107389979)) (node (lf 110514274869385) (lf 1126007667169984562) (lf 110514274869385) (lf 110514274869385)) (lf 13798732086116386258998) (lf 9371864816135868874792)) (node (node (lf 101716168335525) (lf 1044909887320637448) (lf 101716168335525) (lf 101716168335525)) (node (lf 7583965201) (lf 1108019656671526994) (lf 7583965201) (lf 7583965201)) (lf 3318163) (lf 9372080992216517935150)) (node (node (lf 16174686383) (lf 7305658328797149446158) (lf 16174686383) (lf 16174686383)) (lf 1126020867820175514) (lf 3506497) (lf 9150666041026793046100))) (node (node (node (lf 113811198828687) (lf 882795691481792545) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564857) (lf 891802890870865956) (lf 1564857) (lf 1564857)) (lf 8523472943) (lf 3441021)) (node (node (lf 10551960982613844549658) (lf 141303619682386) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 120410416455883) (lf 135247849734194) (lf 120410416455883) (lf 120410416455883)) (lf 9445854497302812360920) (lf 9371729710346070769708)) (node (node (lf 1417261) (lf 7305649320498383061004) (lf 1417261) (lf 1417261)) (lf 51132995625029) (lf 3293455) (lf 8043708259921224646714)) (node (node (lf 12416622757) (lf 8707745986390446866446) (lf 12416622757) (lf 12416622757)) (lf 8523604055) (lf 3244363) (lf 141302814277665)))) (node (node (node (node (lf 109962438312073) (lf 1157515273583230988) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416639145) (lf 8707601877799440515098) (lf 12416639145) (lf 12416639145)) (lf 2105565) (lf 3195235)) (node (node (lf 14295474329) (lf 1157536166049300518) (lf 14295474329) (lf 14295474329)) (node (lf 14295834821) (lf 1098968476817178660) (lf 14295834821) (lf 14295834821)) (lf 2007157) (lf 9372062965723380514840)) (node (node (lf 99517413531813) (lf 639585919380340744) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707800064226900869260) (lf 1098986069003223108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139654822838458) (lf 9298239971626505338924)) (node (node (lf 3288719399) (lf 9224254819355742208012) (lf 3288719399) (lf 3288719399)) (lf 8120901719) (lf 3227941) (lf 9298276015816687157320))) (node (node (node (lf 1207006483456327693) (lf 1157516373229092878) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8389107771) (lf 1125984577425653786) (lf 8389107771) (lf 8389107771)) (lf 2007205) (lf 3309935)) (node (node (lf 10330573028833030774792) (lf 141304022384690) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 57729259987013) (lf 1044926379995054118) (lf 57729259987013) (lf 57729259987013)) (lf 16443416757) (lf 8855211866882985787432)) (node (node (lf 22542605918217) (lf 909801896485994504) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 1126010965704982602) (lf 113813078204559) (lf 113813078204559)) (lf 1153061709118423230) (lf 8855364992568851546158)) (node (node (lf 104465350049934) (lf 7305604285601620901902) (lf 104465350049934) (lf 104465350049934)) (lf 67626341195851) (lf 3326251) (lf 9372081008709192351820))) (node (node (node (lf 43432789811215) (lf 1157536165243994138) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325103) (lf 1098962979259039770) (lf 12819325103) (lf 12819325103)) (lf 68727060930637) (lf 3408249)) (node (node (lf 1286173) (lf 1157552660871446598) (lf 1286173) (lf 1286173)) (node (lf 128106595131529) (lf 1062958370958917682) (lf 128106595131529) (lf 128106595131529)) (lf 136356019486902) (lf 8043744278822639026216)) (node (node (lf 128104447402121) (lf 639588116256112652) (lf 128104447402121) (lf 128104447402121)) (lf 14027399313) (lf 3482023) (lf 8855364995867386429492)) (node (node (lf 63225610018867) (lf 891790796242960398) (lf 63225610018867) (lf 63225610018867)) (lf 6241820749) (lf 3195205) (lf 9298239994716249522262))) (node (node (node (lf 44531361898509) (lf 891802890870751265) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548449) (lf 1062939679261081636) (lf 1548449) (lf 1548449)) (lf 201219084238894) (lf 3383707)) (node (node (lf 8191210140627843104910) (lf 1157560359734657128) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1679437) (lf 1108013059601662002) (lf 1679437) (lf 1679437)) (lf 69827377979507) (lf 7600896322462261133356)) (node (node (lf 3020201997) (lf 747674507313201164) (lf 3020201997) (lf 3020201997)) (lf 12544308438262711230546) (lf 3457297) (lf 9371927876426256826426)) (node (node (lf 1499191) (lf 891790797048430606) (lf 1499191) (lf 1499191)) (lf 14967070879) (lf 3277139) (lf 1157503178686709768))))) (node (node (node (node (node (lf 40134926016521) (lf 1157533965012746248) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819292327) (lf 1098956382189273102) (lf 12819292327) (lf 12819292327)) (lf 17114587295) (lf 3539285)) (node (node (lf 82209907429036952849055752) (lf 90168611192868) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105521) (lf 7453367401470543560740) (lf 2105521) (lf 2105521)) (lf 1153054011597390000) (lf 9371846788543219826704)) (node (node (lf 1319071) (lf 1157560360539963508) (lf 1319071) (lf 1319071)) (node (lf 42336231399437) (lf 1108019656671526962) (lf 42336231399437) (lf 42336231399437)) (lf 68727731871803) (lf 7822338316140471222316)) (node (node (lf 59927477723173) (lf 891789696731332620) (lf 59927477723173) (lf 59927477723173)) (lf 1098999269854716100) (lf 3490073) (lf 9298077857433082495048))) (node (node (node (lf 1663117) (lf 1157533965281181708) (lf 1663117) (lf 1663117)) (node (lf 16711622809) (lf 8560036932408750424090) (lf 16711622809) (lf 16711622809)) (lf 2105553) (lf 3178857)) (node (node (lf 14228553880) (lf 1157559255793827878) (lf 14228553880) (lf 14228553880)) (node (lf 1468220762757857351) (lf 891803990382493734) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 64329148440629) (lf 9371864809538799108124)) (node (node (lf 1368103) (lf 693629114908885000) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 909835981883523142) (lf 44535523139655) (lf 44535523139655)) (lf 114852675792889672658288700) (lf 9150395804158429397038)) (node (node (lf 385063) (lf 9002920912068589207564) (lf 385063) (lf 385063)) (lf 8120901657) (lf 3227943) (lf 9298086866831360507980))) (node (node (node (lf 13758505101) (lf 1157552657113350158) (lf 13758505101) (lf 13758505101)) (node (lf 8389107757) (lf 8707745992987516633114) (lf 8389107757) (lf 8389107757)) (lf 66528037642281) (lf 3506545)) (node (node (lf 2080612379) (lf 107757643005985) (lf 2080612379) (lf 2080612379)) (node (lf 99135754527527676485877828) (lf 891820483057057842) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 69827109511223) (lf 9150368779262130241576)) (node (node (lf 57727649128485) (lf 1107960283043086344) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465229) (lf 1062977062656868434) (lf 5436465229) (lf 5436465229)) (lf 1056881) (lf 9298113871936450363438)) (node (node (lf 7583703085) (lf 6125057700878335901710) (lf 7583703085) (lf 7583703085)) (lf 67626072629275) (lf 3424565) (lf 9150666037728258162766))) (node (node (node (lf 10671497359) (lf 1157554856941944858) (lf 10671497359) (lf 10671497359)) (node (lf 17114325167) (lf 9224434971037418749978) (lf 17114325167) (lf 17114325167)) (lf 1639378441600868396) (lf 3539321)) (node (node (lf 12684861595) (lf 1157552661139882058) (lf 12684861595) (lf 12684861595)) (node (lf 8560262142083443753096) (lf 1062960569982206002) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 66528440295481) (lf 9372026945722454507560)) (node (node (lf 8560118009301034123400) (lf 693631311784656908) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 63228026216531) (lf 3293449) (lf 9372080995515052818484)) (node (node (lf 7718002739) (lf 1098956382189010958) (lf 7718002739) (lf 7718002739)) (lf 16980353243) (lf 3211591) (lf 9372063002007264231514)))) (node (node (node (node (lf 92919001391241) (lf 1157554855733985288) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639543) (lf 9224470993237368012814) (lf 8120639543) (lf 8120639543)) (lf 729121) (lf 3408225)) (node (node (lf 7674638256168252850316) (lf 1157559255659610148) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 46734412161093) (lf 8560181053094384680996) (lf 46734412161093) (lf 46734412161093)) (lf 7852679219) (lf 9298275985030361579536)) (node (node (lf 1351717) (lf 630578717978099720) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 8560181070686570725444) (lf 59928820162629) (lf 59928820162629)) (lf 67627683373115) (lf 9298077842039919706156)) (node (node (lf 846773498580074636) (lf 1062926485121548300) (lf 846773498580074636) (lf 846773498580074636)) (lf 65427317907539) (lf 3473693) (lf 9298086864632337252424))) (node (node (node (lf 111061010333836) (lf 1157552656979132428) (lf 111061010333836) (lf 111061010333836)) (node (lf 8254873627) (lf 891797393312727066) (lf 8254873627) (lf 8254873627)) (lf 2007273) (lf 3178861)) (node (node (lf 14429905049) (lf 17247649842) (lf 14429905049) (lf 14429905049)) (node (lf 118211393167559) (lf 1062940778772709414) (lf 118211393167559) (lf 118211393167559)) (lf 68727329169461) (lf 7527046288075924013086)) (node (node (lf 100617059377319) (lf 738665109035188232) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435743043599) (lf 1062958370959016006) (lf 43435743043599) (lf 43435743043599)) (lf 2089087) (lf 7600959373956556062766)) (node (node (lf 3154436111) (lf 1098955282677645324) (lf 3154436111) (lf 3154436111)) (lf 14564368585) (lf 3457321) (lf 9298122895628379537484))) (node (node (node (lf 95118293082253) (lf 84665751052314) (lf 95118293082253) (lf 95118293082253)) (node (lf 16980091061) (lf 891797394118197274) (lf 16980091061) (lf 16980091061)) (lf 1621361844068098088) (lf 3309941)) (node (node (lf 3959676955) (lf 1157554859760517188) (lf 3959676955) (lf 3959676955)) (node (lf 114912455614661) (lf 1062957271447273522) (lf 114912455614661) (lf 114912455614661)) (lf 13798732086666477846614) (lf 9371846801737359360040)) (node (node (lf 89464347826477860678582280) (lf 891787498513547272) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965261) (lf 1099008059235991634) (lf 7583965261) (lf 7583965261)) (lf 2105585) (lf 9298239972726016966702)) (node (node (lf 11879702701) (lf 8560027918612425900046) (lf 11879702701) (lf 11879702701)) (lf 999920078253801626) (lf 3350935) (lf 9372062995410194464846))) (node (node (node (lf 11745353871) (lf 1157562553523453978) (lf 11745353871) (lf 11745353871)) (node (lf 466993) (lf 7231871364596804927524) (lf 466993) (lf 466993)) (lf 8523751503) (lf 3277179)) (node (node (lf 34636696870927) (lf 1157562556744679498) (lf 34636696870927) (lf 34636696870927)) (node (lf 181424653697099) (lf 127550328815666) (lf 181424653697099) (lf 181424653697099)) (lf 113643749955258445145505848) (lf 7527055302971760164908)) (node (node (lf 19998818348) (lf 8707556834106585333772) (lf 19998818348) (lf 19998818348)) (lf 12470512453668972429395) (lf 3326221) (lf 9372026953419035902006)) (node (node (lf 11363464596172608782372) (lf 7453367389375915655182) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6376087631) (lf 3490121) (lf 9372081028500401651824)))) (node (node (node (node (lf 92369178460297) (lf 1157503178955145228) (lf 92369178460297) (lf 92369178460297)) (node (lf 8120639529) (lf 7305649328194964455450) (lf 8120639529) (lf 8120639529)) (lf 1827025) (lf 3514795)) (node (node (lf 679963) (lf 91268122558502) (lf 679963) (lf 679963)) (node (lf 178126521466949) (lf 9002920925262728740900) (lf 178126521466949) (lf 178126521466949)) (lf 8255332435) (lf 9371765728147973521432)) (node (node (lf 160532187643941) (lf 639585917232857096) (lf 160532187643941) (lf 160532187643941)) (node (lf 130305886871693) (lf 9224281871739832057924) (lf 130305886871693) (lf 130305886871693)) (lf 139654890217658) (lf 9371873825534146887724)) (node (node (lf 1062952877763625100) (lf 7453367388276404027404) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14564384967) (lf 3522847) (lf 9150666034429723279432))) (node (node (node (lf 42334217707533) (lf 1157562552583929868) (lf 42334217707533) (lf 42334217707533)) (node (lf 1126004373065261210) (lf 1062934181702942746) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1941701) (lf 3211631)) (node (node (lf 14362787998) (lf 141303082745906) (lf 14362787998) (lf 14362787998)) (node (lf 1646665) (lf 882796791933206566) (lf 1646665) (lf 1646665)) (lf 16712114389) (lf 9372026940224896368670)) (node (node (lf 12215238823) (lf 747672310437429256) (lf 12215238823) (lf 12215238823)) (node (lf 6375989319) (lf 1062960569982271562) (lf 6375989319) (lf 6375989319)) (lf 8523800671) (lf 9371846805035894243374)) (node (node (lf 96768768655502) (lf 6051225688587089690638) (lf 96768768655502) (lf 96768768655502)) (lf 51133398278219) (lf 3195179) (lf 9372026965513663807564))) (node (node (node (lf 918828892453732493) (lf 882790198017556506) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228309039) (lf 909811792627712026) (lf 4228309039) (lf 4228309039)) (lf 136904835670185) (lf 3277175)) (node (node (lf 10671595675) (lf 1157536168196784198) (lf 10671595675) (lf 10671595675)) (node (lf 119310502125705) (lf 909835981346619442) (lf 119310502125705) (lf 119310502125705)) (lf 136905775308983) (lf 8855364989270316662824)) (node (node (lf 92919941079177) (lf 1062924286098554888) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448521) (lf 1126034055449444434) (lf 14027448521) (lf 14027448521)) (lf 3350935) (lf 9371765743541136310324)) (node (node (lf 11879653521) (lf 747675608972312590) (lf 11879653521) (lf 11879653521)) (lf 1126021967331803290) (lf 3522881) (lf 9298239993616737894484))) (node (node (node (lf 1187857) (lf 882795697723179044) (lf 1187857) (lf 1187857)) (node (lf 1564849) (lf 909817289648783396) (lf 1564849) (lf 1564849)) (lf 201219084517454) (lf 3506557)) (node (node (lf 10551960982613844549646) (lf 141304022384722) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 13893214411) (lf 137447141425202) (lf 13893214411) (lf 13893214411)) (lf 9445854497302812229816) (lf 7527082324569524437036)) (node (node (lf 3288703013) (lf 738667310205927436) (lf 3288703013) (lf 3288703013)) (lf 64327135158341) (lf 3326223) (lf 8855364999165921312826)) (node (node (lf 12685058213) (lf 9002893891570336563214) (lf 12685058213) (lf 12685058213)) (lf 6376054815) (lf 3293515) (lf 141303082745889)))) (node (node (node (node (lf 900812294652559497) (lf 76969169657868) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416639129) (lf 9076536759274302636058) (lf 12416639129) (lf 12416639129)) (lf 1810593) (lf 3228003)) (node (node (lf 14295670937) (lf 91264968343585) (lf 14295670937) (lf 14295670937)) (node (lf 14295867589) (lf 1107975676206137380) (lf 14295867589) (lf 14295867589)) (lf 68727597867123) (lf 9372080980121890029592)) (node (node (lf 11611218085) (lf 8559928836122088685576) (lf 11611218085) (lf 11611218085)) (node (lf 8707854109071898132620) (lf 1107993268392181828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2072701) (lf 9372026947921477763116)) (node (node (lf 3288719375) (lf 7453376395475658784780) (lf 3288719375) (lf 3288719375)) (lf 5973385289) (lf 3309861) (lf 9372062992111659581512))) (node (node (node (lf 1207006484530069517) (lf 882794047180668942) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 4094074925) (lf 7305793443383040573466) (lf 4094074925) (lf 4094074925)) (lf 1613989) (lf 3342703)) (node (node (lf 1253513) (lf 891820483057057825) (lf 1253513) (lf 1253513)) (node (lf 40136939708425) (lf 1062940778772971558) (lf 40136939708425) (lf 40136939708425)) (lf 1135043461982617780) (lf 7379481348182792060968)) (node (node (lf 57727112241189) (lf 74772294025224) (lf 57727112241189) (lf 57727112241189)) (node (lf 999913480378728646) (lf 8707908148962381332554) (lf 999913480378728646) (lf 999913480378728646)) (lf 2105473) (lf 9150512897748741242926)) (node (node (lf 3288719405) (lf 7453178238191565750286) (lf 3288719405) (lf 3288719405)) (lf 67626341195803) (lf 3391789) (lf 8855392031758801862734))) (node (node (node (lf 43433863553039) (lf 84667898535962) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292335) (lf 1107970178647998490) (lf 12819292335) (lf 12819292335)) (lf 68727060930605) (lf 3424633)) (node (node (lf 10478164998020239958042) (lf 1157554859894734918) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8560262142083443769540) (lf 1098987168514752562) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139654554370230) (lf 8855419032465845207080)) (node (node (lf 128105521160329) (lf 7231763265011608305676) (lf 128105521160329) (lf 128105521160329)) (lf 63227757764691) (lf 3514795) (lf 9150666023434607001652)) (node (node (lf 3959857203) (lf 909805195020877838) (lf 3959857203) (lf 3959857203)) (lf 8389369941) (lf 3227973) (lf 9372026971011221946454))) (node (node (node (lf 26939175854089) (lf 891802894830452772) (lf 26939175854089) (lf 26939175854089)) (node (lf 2105533) (lf 1098968476816916516) (lf 2105533) (lf 2105533)) (lf 7584194665) (lf 9371648630159615164432)) (node (node (lf 270367) (lf 1157562558757945448) (lf 270367) (lf 270367)) (node (lf 44535388921925) (lf 1126027458379579442) (lf 44535388921925) (lf 44535388921925)) (lf 69827377979483) (lf 8043618180232095678508)) (node (node (lf 7315234853) (lf 7231871351402665394188) (lf 7315234853) (lf 7315234853)) (lf 12544308438262711230532) (lf 3490065) (lf 9372026955618059157562)) (node (node (lf 65424767508519) (lf 8560181040999756775438) (lf 65424767508519) (lf 65424767508519)) (lf 14967038159) (lf 3293523) (lf 1157509775756574728))))))
set_option maxRecDepth 524288 in
private def p22690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ef447c845f032a1c4233cc8f10ce7026445845b388562e941774003800610e42d9465f80f200a442545b38a96153c0c6c5b308d901261498bf90229000e21a80310a96153c23680030002063421685490a9a1eec3de87b7051223ec3fc8445088e1e2436a8013002a1a2c34c8025004601240e6821917c621a442586a7179603bc35a418d8a9a15243dd854b0f7a12ac254875b0f56028404f86a70d3204041f1824901c60e9c10c80bd008b162c3398580800715342a487bb0a961ef402284ab00061d6a022c54b0a9e11b40c6854d0a921eec3db8287050a10b40b486d5088e10d447d40038a96153c23680310a9215343dd87bd09521eac050809f0d4e1a6408083e30492038c1d382190b1615642c080bd0cbe1b5400180450d15197e2a582850a9e11b40c682870c8710b40b445b3850e09fc0c745a1850e0b3613f819081e303740ba845f0066015c41840e1900e201415e880c80ab19142f640058a92153c3b786b10ed20d442a68771088a152c3b980050df2117c29f81c7090a190c2ad858301c21a5c10c8103074a02ea002c5490a9a1dc433c854b0ee60a1c13f800509561d5c0918190809f15842d940058a9215343b880e10d2e086402a854f0ede1ac43b48445074a0d4433c854b0ee614fc213841d120213c422e86630ed615742f68005059a013c1468322800b152407086970d621da4000800517fe1a12070c0f10a92153c3b7854d0ee21ac43b48445074a19e42a587730a7e0a1c13f865f0b42027c04e87570d4a090c10a84f101c219740cc8559021e2f822d0c0f10a9215343b8854b0b421dca32fc05501e215242a7876f0a9a1dc433c854b0ee61be422f89010b4312ac04f875680ab10bc02a404f806215242a7876f0a9a1dc43588769088a0e941a8853f043213c432f855b01c2040c2bd86a5009e1a140e6808681c300c42a4854f0ede15343b886b10ed211141d2854b0ee614fc60380e108ba1a14029876a80ab127407883710a92153c3b7854d0ee21ac43b48445074a19e42a58773084e107447c845f08ba1be43b5876d064600c402980550d0a1a940708217042a1b2c3ab811d0b411db61c280f18a92153c3b7854d0ee21ac43b484450a961dcc3b684a901e23056218843b11f503c62a4876d083a109c33c85490a961dcc2a7876f0d621da460a80f10ed5305e0138318982b117414788ce8d6319e42a4854f0ede152c3b986b10ed611745f446b18cf2109c20e829b01e30c64013832281c3152c2a4877304920f8c2a7876f06aa0734082854d0ee214fc14484f10cba197c2ac855b0b1615ec30880e10106104406280f100b22f8c3584c13805a03b2608c2ab181f0a545f8cb830bc919e62a4854d0ee2152c3b9828504fe19e421c842d086a2fc447d4c0d878e2392605c581017530260e683550909301e12483e309e214a4602c65d180719cc3384c0196de05c25ffc42705120a1c029809297fb178c5dc811897f7168c0954bf98b3e2f0630685e08b43222c46681130b422f0414b4679886a15242a7876f0a9a1dc42228769088e1b2c221845b0a961dcc29f842708461074142827f086e10e41c382e703f61db400080150eae12a41d083df0d2e090c10a87f90a5219e405e85898ac216225fbc3e301c52fd6484822d11712fce21585db0cd2186a5f8c4ab03f61d5a5f7c83102fa22325f6c1b9026d22960d388a497d70cb44714be991e6026445b4b9f860e2e7a2b1c6690ac52f9e2a4840308510fa61f480db01d92f9633e80e297c709e420c80fc97c317140f941cf839e0652411c823104a0a2a5efc5d304e12db62158b6d02dd2f7623f847a97b704740b44bd98ac2186233ec4110b1619cc30746158abe185420845c1848e0f84231818b062a17042fdc6170bf519ee33e867a90f709c42e286730ba521de43d887705152f5e1d0837e9037207440d828a9127224c44a828a97ab038c0f9858d17a719842e34bd1887210fc18c4bcf85320b9a5e6c32f1619169621585a502512f2e1248bca8ae719542b945c98cfa17225e5c54307c609c407185d30ce6162a320c6730c812f2632a866c978f16d4317c6690c5d2e6e5cd82f0978b154431784648bd7153c2a585490fa211c43e445b98c1a17aa2a9c5530b7116f60d281728b472ea42d145578aae16f25e1c5bd05262f062ab85e2977f0bcc5cd8172977b2e2c15445ab8aae16aa2b8c66b0ae12eee1978ba3974610aa2fac6550be92ee62ab85a0976f05fc5dac11917672ea42da4b6196c222bc04b88528bff18342ff45fd8c7617f25d8c1a702dd2ebe21585a58b4a19ac30e4b6181322d825d6c13f022d2eae0d7812c975319a42cc45698cd215a25d3cb9505e12e965b585f49747188c5d0cb9905e52e7e1788b9d970a0a4a5cdc5bb173318342fb4b97860a0bc25cac5f7085615543114b938aa2176c14a4b918a9e15342a486eb0dc611c43634b8f865a0bcc5c6c2ad1717179c2f94b89860a2e1e1788297170b17c45c1c6690bb52e0624a88ac96ff0c1414b4b7d82fe04625bdc61d0bcf19ac2f345b98b7205c25bcc42b16da05ca5bbc6550b712dd62a98b738c3e10aa5b8cb6316df10ac5b6c5b916d7195430f4b698b6e2d9e33585a496cb2d9424d848d11712d9647a848f115d2d8e0d3817296c302544314b5f850e0a14097816096bb109c21182af05bd) (ReplayFast.packedGroup 6 0x157429f80ad015e1adc002825904e203dc0e4807f0dce00543fd43bf8c1e16542a585490a9e1fbc1f181010aba15343f6853f084e0a2414384c9000a02ac35b83f7082203cc02c807d011e1a320fcc5490a9a153c3f682150a961fbc255853f0cba13c42c085870d36183c0fc84430a9215342a787ed042a152c3f784ab03d609241f1810101ba157429f8427083a10641448287050a02fc049868d006a03bc2d7879b038e0d4c0b48411021e07cc2e3855b0b1a19d406f8527018a0efc2af45af884e108c1738299015107e622185490a9a153c3f682150a961fbc255824907c61574143828503f202fc08787fb02d2052c3734587842a04041d380ba819303243bf457d8b0a19142d74045820601122afc4fb07a21f922aec02516c115563ec80a10ec515462af860485f3152c2a4854f0fde15343f684a909561f6404f87628197153c2a48427083a0a24143827f06360be4015802d05ee1f9404780ed17c61f2c34686a90d6e017406588388683199430b8586866f0cdc1a082bd071b069c4514341834e226a19bc1a711310b8622486a48227237419688e681c30924071404b8d16038446182c11199003e21b804b0952003c21a8423084e0b842a78549050e0a1440888d111c20afc3cd84390226190c36741138a9e153409c844708b223ea007c04b074212a421b811305fa109c211842d05be10d43fc88fb11a223840e382bd001e10e4447400f8a92153c3cd813907be0dc429f82930bb617842a885550bca167c08b811503d60cdc0538355001e1a1a0e3c54f0a92071c22286d4838f153c2a486a70f350136143828517b5012e21b804d0226012c1b88427083a0c6c04dc41d051209fc60980a4810f160c33086108097044c02583710149013604d854d0a9210dc08983df084e1074144838d0d56092402686b9017e182c18d802500462f8a026c54d0a92109c20e8289050e0d04000804d063600b430182f7005620e43e7808f00ba1a42026c5490a9a153c3f68031009a011c07187210d22163c0e38355010e0fee2ae857c868315242a6854f0fda14fc2138423083a1064170879f073e0d44305831b0062008c5f2834107f61f3a305c54d0a92108c21382e10f3e00b4301885910b60afc3ff45618ac2182a301c0c50a9a152414482f900561f9c5f180cb0d710e36213841d051209fc0258c130635026e2a685490202040c355869d013a026c3fc84af0ec9044e21b86030a96153c23686f900061524213842308320a1c13f8439085a0b7c08984a911c22344147818f004e008c475884b06820cbc3c84113884e108c16f81750a9a1524143828504fe09e41c6879f11a2233443b8449094612bc08987718b32154430dc61b0855180e37c80030a9e15342a4842708461fb4254843711a20a3c3cd842d05bd0e362a68549084e108c146828f05be1e7a19bc2470a5219c433a85590ab6183c301841106fa0cdc1c682a6808b02f402280e28ca719ac329476f83fa13523b6c289056a02cc03880d717c51be621a80030df22fa23b5c42705120a1c1588019008601ac04747698a9a15241cd84d88d2f02fc05a468b81c20b0c34546858a9e152c2a486850d2e1fba3adc09911951d5e5fc82948df3152c2a4843d0df2117423087118b421c8a37cc54f0a9615243f785a10d091b5622586e68d970ac401183428d6b240c358c8d3060a23b2353c4470d9d02762a6854b013a026c25f46a5800e203234cc54d0a9615243f884c90fc11a5e23087228d0b153c2a486848d170afc46e40098a9e153422c85490fda1a6c373879b08960024406468588ba118c38f45bf8412136a02bc6851171000e2a4854b0f7a015c001854f0f6e16fc22f85a10e211a1604c88f48c83090c14945bf80062fa22bcc29704872fe408b40ef850e015c2a480030a961ef42a787b704fe0664388845f17dd015e00185490a9a1eec2a587bd0a9e1edc02b86d5088e03bc388845f086623e20c5cb7b085503c601181b881df048c2a685490f76153c3db80570daa111c2a587bd0eb612ac21e843311f5015e0788031021e15242a687bb0a961ef42a787b70a7e015c3c483a506a211140778711023a1d6c2558243042a13c432e855917c103be0e3845f048e062c24286410b7d015e0788031021e15242a587bd0a9e1edc02b800100261a2c08281cd06aa021c2bc85590b7e03bc3ad811d0e22117c123818a81df152402b80150d32004c345854d0f76152c3de84ab0d09015e07885490a9a1eec2a587bd01de12ac254875b0f560474050842705120a1c34b805681df03c42a4842705120a1c077868b0d2f008c04841f982022f52077c0030a92152c3de854f0f6e03bc08e871108be07e448040ef8a9e15243db8355039a04140788031021e15343dd854b0f7a14fc3ad8243042a1a1434c81f30b8a171c2ac855b0af2174c2c6808304e203bc5fb86a681df01642a6854b0a920a24072809d17c612fc35a80ef10d11a162a685490f760e9c10a854b0f7a090c082810f03e617142ac8c0a81e315342a487bb0a9e1edc34284470daa047c07885490a9e1edc001854b0f7a1c4422f843d120103c62a4854d0f76153c3db8685088a1e2422386d50d2e1a2c001854b0f7a12ac254875b0f56047438880f101421a9a34bc42705120a1c00980928d0b10cc13f8003050e15242a787b70a96)) (q (ReplayFast.packedGroup 6 0x1406584470dda005434f81570d26041402280c900020a1c13c84eb09d202f42c186610af602140dd81ad0ea9038610b81508197014402382d90196055c05f80168197211c2a58549050e09e406540478a9615242a687f1000a0a1c13c87a1088a10cc42380470036055c065c8a3014306bc05040478866152c2a487a10512109c143808f087e011a029c0270685011e002854b0a9215343f884450012108c20e88cd070e1f6c2a58549051e011c3de4051850e09e42138419068a06e404f40458002152c2a4854d0fe200141448427050e10342058355069e1a4c3de808f00260044029805100621bb434f87230d5a085c1228044819300142a585490396073437680130d2502860dd8754813f152c2a487d1000a11cc3aa409d8c2e15fa041c1cd06aa020a04dc8e7079e21941e187e88013109c20e86f9087610d460b8008812705fc4454081820608641d380bb068213c203ec6170b2100ce16a801c8013109c20e843b001100be019822f045622f2007c02f0056003a01cc54b0a92146201ac41d08320f3a019c86f045a214a017c41d04fe0a2401c80ed084e0a1c13c808f00fa00bc01a82f7037200cc21a80808067107413f828901da00142a5854900661ab422f86a080670a242138287011e00142a585490126117c34987550fa200cc02f8816812700142a4871708e61bd2040c28704f206e42138289011e15244188849035a1a0c35180330de900d62a7854b000611b4342803480ff0b5400d407d850e09fc21a8194809b08bc0b84039805a003a01ac549050e09fc4188195006a19fc01c8680806b00d401b86a0801f109c20e80810df100162a78549084e1074144828704fe157400286a901da013403e809d0df2003c01480cb011e01ee16a8018801f09fc2ae841d051215242a780050d5201f437c80ed0a961fbc213807b005a032c18f8385001e1f6203ec27f0aba107414485490a9e0014354807d01da152c3f780d907d21dfc3f285070a322422026c07d0aba013403f8832809b01342ae854b0a9a024c25f83850195024e2a4854f000a1aa42ae841d013a013421380a10136020621a831e80ff15242a78427050e0a242ae80930d1a01f44088079109615242a782890aba107413f80050d5200a4076404d8a92153c213828705121574049868d00fa107413f80050d5203b437c804c80fb15242a780050d52152c3f7854d0fda12a42558554809b204432f8832801310d419140058a9615242a787ef07c600142ac853f0a9a1fb4338800908b6092429484a90fb201f42ae829f0195002600285590b16013403f85490a9e157413f8287001206640c2871e80ff15242a7855d04fe0a1c004819917de1c7a03ec0090aba153c2a4828704fe000c03e81990e3e1a1401c883080fb00242a5854f0aba0632004c439001200142ac86010a9615242a787ef07c615742a687ed084e107403e8323051a0a643ec84a917ad01f62a4854f0a961fbc00285590006162c1f181010aba0a1c13f80e10072065438f4009800a156433886010a9615242a787ef04920f8c2ae854d0fda14fc213841d0f360e9400487d9095214a422d843f0646000c147837e80f7116c213841d050e09fc0168195063e008634280028013002408780050ab217142c5854b0a92153c3f7824907c604042ae854d0fda109c144828704fe09e407080df018a01ec3b180210d1a023c033823301921ada010c54f0a9201dc01980210e3d01ee255821503e5008608e809f0041002600285590b16152c2a4854f0fde0f8c080855d0a9a1fb42138289050e024c346807b0fb201f4255876301c200cc38f811d00fe027c004407f8aba15242a78427050e0a24049868d0a961fbc1f18101000a15642c580e1006a03bc03d87d9084610cc5e7407d8a9e1524002855900f61f64338858b0a961fbc12483e30a7e149c294845b09f615242a78427050e0a242ae80930d1a152c3f7824907c6040420e841901c2037c01a80c501de0c8c1c283d111ea0f143f2407b8a92153c213828705121574049868d0ce218042c5854b0fde09241f181010a9a1fb429f841d09520e84294845b01c20dfc01a828d064603ba026c5490a9e152c3f7824907c6040407140058a92153c080854d0fda1604002869b074e086405d40058aba15242a7842705120a1c002868d017e024a002c5490a9a153c3f6807f0fbe0e7430785950a961fbc1f181010aba14fc026826b041e001405580bf0d6e0fdc20880f7010201f43fd404d8cba15242a7807b0ec615343f6807f0fbe0e74026860f0ba616542a587ef04920f8c080855d0a7e09fc13c827105f202fc27684c9000a02ac35b83f704aa10443bf8233018a0efc07980810ff501362a7854904de07240e286e70e3e15242a6854f0fda14fc17c80bf009a13c203fc5490a9e01ec3b1865d0ba6152c3f78249020215742a687ed0a7e109c1448287015a02bc35b8005041e096413882f9017e027c04987d90d1a0e840e481c509e21b9c38f804d8886013203dc5d30b2a16042a585490a9e1fbc12481010aba15343f6853f084e0a2414382150b0e1a6c0fc8409073a1f7c05680af0d6e001412c827101ee0164047868d00fe153c2a4826d00f603dc05686b680ff15242a7854d0fda07e41d2879b073a1f7c20485810b0e1a6c10a85d30b2a152c3f782490202) (q (ReplayFast.packedGroup 6 0xca009c0ff0025004608180108103151404044f18a8a13c2277c54509dd037e08080de8a77150429d44ed8a8a13b2242c547090902ee08180ba8a4f150c29345938bb2164a2e7c6170bdd170e2e785c28adf173c2b7456d8c1a15b22b3c60d0acd182633086088c1718ec32646058caa18c22b5c6550ad5180e33586288acb19ac2b246018cd2192a2eac6690c4d10ae311842a8823186420842718c261042086c611082104162ea8270810b04140424035821a00d2041c105010517ae2a38c088a5b026c2f5408d821a0232047c10d011d121e2a7848689f3152c29644f78a9a13e227ac54d09ed041e2a684f481fb041c07e453d8a9214f22d6c6610b59175e138841117b2175a2fbc09914d917b609f85e182fe16ba2e8c5d104e1176e13885d90bad174e0148a168b8f04fc095427784ee171c585849b16b1171e24b849915e909de249849509222bda0dec42b16d618e20dbc1b704ee06f22e2c305052514a6216842f0a52237a2dfc305118516be3b881148b3314541da8ba2888b15342a480050f9e11143c8459797160bca2cac49f094a1d7a2c8cc0f055103ce5f8829281db03b407b80f28b1b239404c88ac8b17148447d40f38a961524079458780f2018a1e5c54b0a920f2a2c2c2bd0b070ddc14a457780ca173c2bb45758c1a15d2144c42708460a7416f426f805e0a24137426d8a9e1524136458188fe237a2bfc4e309a5083e2a7820f0afe112c223878a8aff153c2a687c708921e322bec145025515ee31d86568ac318ec337455f8a9e1534360873f088e1cf2172c54d05c9083e2a7854d041d0f2e1e585148abb04e42d242f996de16f2172c2e505f21b1c22286be8ab70ab42acc5e70b6d15560bf81708a5314844704513860a2e9a282c771023113ae2758c0d10c513ae1e283c110b913a620685e889b712a436d44218916148421585111792187a02dc54f0a92016a206c6550c71102e3348599022910262488531074d0fde5b385dc87d3117400143c997e60a5a010c8ed11d214c401043bf878e0bca1d3c51306ab2dd433643518a9e15343ca87e308961b7a172c54f0a9a0b9208dc13f02350d063e7873f08e21f1a0fcc8e702262efa097c54f0a9a152c09741c78a9a152400281c703f211243cf42998a9e153414c42f9888e112439942e58e9a1b14225873085c703e405b42998e961b0c22387488513026c2a785490eee11c43bd426f8a9e1524394826d8e5a11bc395426b8c4210aa122c8bd013223da119cbaf025508662a585490e861d0410ac50109fe2efa107c6d70db2111436641f98a9a15240e386ea83e714c423e41cb8a9e153439f873d088a1cba0e2c66b0c6d06ee5d7812c831b189421541678c3a10aa097c7eb0dca112c3cc411d8922126445d40f78a1a141c00440f58a16141400440f381da1f1428087c281df0cb446f40ed8a9615243ba877b09fe1de2071c6f308de1bc2070c2ef0bee18342dd80cb835a05ba064c33505e617dc30685bb035a05ca05ec4ff0e0102b615e829281571bec286870881431bfc2808718813f20dc1868904813711d42398004812310ac5bd82a8810f000c2a7854b0f460176237870508be1e9a02dc72f0f2211c43c5405188f60bbc022cb990c7900e6171842105c900d61ae808e802703d41e485610b2d004610c83a70822021c05d40098012152c2a4827f04f200a401582330f0600bc01a80388013152c2a4854d0fe20014143828500a2004400980090862211c22284470f421bb416a81688013004c42080091096152c2a48423083a01144224047831e0c6c236401380a2152c2a4854d0512109c20c828704f2004c02382d901221a4c04d805b01fa02b4055877309b61a644098079004a20d202dc0510026011c16c82890a92152c213828701221a4c13c86bb00b61d540dd854b0a921aec0098051084e0a1c144804705b20244349805d0fa20abc00882d3050a108c05b805b0eaa002420e827f025e07ec3768767085a0e1c00885490a9600242a687f10fb612b444781110e21026e008828500a2004c02382d3001209fc20e8423070e014e0fd80a6808f004c2a585490a9a1fc40028047088e1bb40088287050a05a4028801502c2002413f827917da2d7c04f81fb055e1db405140478022002447d888b0a961524142827f03f622c40f6876680270144151854b0a9215343f880050f420d4422283a500260b2c2f686450b0a011c3fa80530d3e086405e40538a92152c002854d0fe21e842228013008e02fc406404780a210c40048423083a011c1c380bf0ed60292009c54b0a921e84008805100120a242138423083a0a1c142800101221a4c03c80070dda05a41588431070e1f6c009882510660ddc4164013884e106402940118a9615242a687f1000a0a24213841d08320a1c00880910d26004c05087a1086611144238079105e0094013809b11e102862138011084610cc21f82e68027004402884330025011e40280091022152c2a48423083a202c022c38706ee1f6a009c0091022152c2a4854d0fe200141438285101a111c27186ed1026059c1cd85be8023043c2a585490a9a1fc40028001008e0324022801300221bb434f8447042e038408183a70afa02f2022c0090a9615242a687f1000a0a1c13c80cb088e1bb40ab8045114e028442540458a92152c023854d0fe2) (ReplayFast.packedGroup 6 0x134e14681670ca6180c5b985f50d8200cc36a8a7105462214443819b026604dc09c81fd0d5a0e2426984d508ea14dc1778431153213942a846ad8d5a0acc54c82b70c891b6654486858d0a1a9a36ac6c10066069c5b7816f030a25dc0b38b670daa1b5e01189cc8dab2eac1008a788d9f27f401189a08d832dcc2fa817f0c0a2ddc0b786bb061a06b40d3803306fe275c32fc023130113e6182865e849f093c27c44f5844213d2349c09514f1154e2a9859c81a7034c032466f812a2862330c389055518ee192863a80270fc4009465f8d4e10ac1928bc10c75176615b85d88c2718bc30d40338066184c30ccb73085617d45e0869286c70d8c14b45d3856e0ac2019c0330ba5184e01983050ba71b3c330451985460c1435c8b7302ce2ddc2fa8605081a180c32983bb0cbe13940d0438f865a16ca019c43100650e2e1ac848680671b3c146861907160e3c04b80330a322dcc0b381850bea194c30982ef0b9a11d40cd864d09a90e3e18686cf051a18641c5842b0b72025c36186d487170e441c5838f151e21f443f85510ba5186633781850d82025c01986cf16e617d4177832505620adc30981670c0611fc2e6861908a119be33786c10a3200ca360c66f00660a8c14686cf061a2dcc0b386b90bea180c32983bb012e184c32f854509ca1b042a846138c26286a35ccb7302ce2ddc2fa86050ca605bc0b8819b045204dc0fe84d50a5e11d423886b905e519be1c482b5064a2dcc2fa866e8caf02644e4451f8b720aaa28cc16708562dcc3298b9916ee1814178816f02e211ac1da819b0452147c09b86570a311b564ba8025142d1b3e36780328c3f05fc30f46cf82fe186c5d4811502721b360bf8b7316ee185c0b746b9876a146428f84668c8b11fc22845478aea16ea1bfcb730c8a186a180c09702830264517403380660c0435c84fb034e050404b816708562dcc0e2865317322ddc30282f105de05bc0b983b502f206140c1822906fe151c23784d50402080c0ff82310b921744360c84d004a20620a0c38908561b345cc82ef064a0ad2019c30109f600cc35c830503de0c1443a8879034e0e241c8838b071e2a142a88a8b05660b640a089308d7305fc35f830180661ae4537830508562e6418046b9806605fc2158b7317322ddc302816f0d760c1435142c9852600fc2b785e282870ad41598325056e1892019c4fb00661b0416481430d721b362158b9905de0cb42e946b9851a07ba0a1c2c90722050c2e9c42b17320bbc17883350786174c4e545cd88fe059c2158b73038a2e645bb860508f20bc40b984650a5e0ed4114851f0a31050e1c8887f10fa0e3c1c5828d0aa210c4547414182ce2dcc2d28b6716ee05040b78183028515460b38b730c0607145bb86050341103e2ab816e859f0b3c15842c98d72069c14684fb02ce10ac5b981c517322ddc302809702e608a40f782ef05e20c9419a83b506fe11fc16482d305610dfe23284790a3e14bc28c42c9943600a44e741ef834e2dcc5bb816f030605e40b9842b0bfe025c30d860102ce07145b3830908c2118c23d82c908f20bac2a0836f013216940968231041a131c2e685cb0b9215445e985d103de103c258837e8d8f133423c46b98712069c0b3842b16e62d9c0e28b9916ee05bc0bc81830d5a0e3c1c586c70a8e11fc240846111121ae417846c788f2133409646c182fe1afe5b98b7717611aae09e81148d43062c36144e7835a2db2019c0330bed0eee1dd833105e5068623f81a1059205e40c1814c86030bbc178833507861aac4e3414d86120532164c1ab0a7211e20d0c47f02e205bc233846904a606841f0823d029b0c042eb827109ce0154226844f029a0b22019c6a1006605fc5b98b7702de18142158b990d7605fc5b98b7702de06b404b81670bce0bf436083710d7d1b0e19682ac8d7f1afc15046c1885617fc0b385e701320dbc17582ad154d1afe15b82a7144600a44ea42a7865a0a9a019c43100651aee177847308d100ce0bf8b7316ee05bc0d680970c362ea414686bb0002026408a813900651a861c886a1071205fc35682b505660c9416a842b16e6186c5cc8b7717520bcc0b783c3035a1aee35d8029144e19a449046bb93b219a448a46b9876e1ae409641a396d205ba0a1c30906021ae4096812b0346050c2eb46b9840607fc2eb46b7947e00a44f646ad85a60aca355c02914211aa60c582aa8d4f0c142d946a5813225f2351c09915491a8604c8aa68d3f02fc00e469d970a0bba34dc1450b491a665b981a516ee05ba349c29706c60bc2346c1a502dd1a2e044801a8d0f0b041554685864a0ac415b85c48d07025c51f468189c612ca33fc32f171a0bba33ac025131919c60f581248cdf0da4179466d861a19ae03c803e8cd305fc32a4661813229ca32fc4d303fa04d409c8453089e0adc23085d98bb20ac232ec09914e9195e297876e8cab052c08a464d83fa04da325c139022919165bb8ba90c3d190e09c81328c7b15b42dd463b85620adc1494639826e04d40cd81390c6f05bc318cbb3022918a62cf85bb0c3d189e1828625973a0bba311c5df0c0a11aa310c5570c3f045430ec16f0c3304e430bc19b0265184e01289788c23138c0b3865309a5183e04c860d812e28822f7c185061a11aa2ecc32505dd150e18682ee80672a94019893482070cbc1564033817e)))) (q (q (ReplayFast.packedGroup 6 0x1cfc47d81cb96ee127c5b9404b8846109c16f8419068a0cfc02d804b0a82072c19b85510ba50e36211842705be10641a2833f00b62374461868303960c1c19a85af0046210a18dc423084e0b7c20c8345067e016c2a5854906360e3422280230ba61ae435dc1730452145a35cc54b0a9216ec5cc86b785e20ed428a45d38846109c16f8419068a0cfc02d841d035a1a0c1dd82bd108d11162138419068a0cfc21c85d2871b238c46a82bd11fd0c6e2138419068a0cfc2a7841d088a0e343418219066a210c011831b000611bc39c46838846109c16f8419068a0cfc46e854100b6012c0d68337108615460ab8682871b108c21382df08320d1419f805b00960cb415e8219071a15440d68157108e1a0e0118046888b108c21382df1186233419681cb088a0bbc29685f509fa2dca281c5030a120022023c54f0a96109c20e828704fe011a1a2c437085a0d1421c80270ba709fc143818f0846109c16f854f0a92016c2d785d302fa19362ae80e30de9174e143828504fe09e44458877057a22022d7c287050a09fc13c882f104e0af4411455d8136153c2a4871308e21c5a2a8c133066d1506172809b041d016e2a7854900b6026c398846f0e6d0d1620c842700560d121f0c17d0b5d03ce15e80f305510d3e0448133069e2004438814511150d3e1a7880d027e200a1a7c13d0296228a18ac3e10a7e13fc1de8005069e0c5430a83a507420a52046c08f011a075c00e4537805603f2243c1d5090d06de0db85198372074409a44e584ca03f226ac47f0c2611a2258c335035a06aa1ddc83f108210a2198c4e3089d06ae5b98b770bea10343a4414d806610cc0a641a187220ab20a6c763029a0eec0d083050d4e0cb40d585cd066106ae353832d060a059c3298b730e9618142fa86bb030a06ac36743e7812a2b2a198c3e7165906861dd8763029a059c3018b73081a18145bb803316322324463847f096211ec2e68325065a0cc40d08b0d09ca174c22644b1918e232421585b9033612c4586832d0e46134e0ab81328963066c0b3865316e617d409b813303fa04e4269853705dd0eee3b1814d16e61d2c30285f516ee12c426a830505e20eec2e6817301aa296226acb730e962c6455b89f1034e17341868023133112c63b1814d16e61d2c30285f516ee0b1418283bb0b9a05bc0c286fe87770c140d386bb13ae061432f42c596e61d2c0f7c02913e106ae269819b0c9905363b181ef029a2dcc3a585f5013206ac0c282c507760bbc178832d07861bcc37843bb885616e45b985f509620c141dd44b189aa1caa162c099035606145b9874b081a17d41628551064a0ad41c48097096217344b68023138512c61828a4510aa215c28c42c582ce194c5b985f5033604cc09b813903fa134c1778461060a2dcc20685f505e611dc1e18541148a215429b41ab96e617d43028b7702de1aec18281ab058a0eee1968682858b0bcc1e18a2c83572dcc30285f516ee05bc35d830502ce180c20686b907120ad41598325056e0bcc3b283c3148905363b181ef01322dcc20685f5058a12c40a68551065a15741828ac6829b0b14258818302f2059c301842b0b722dcc2fa8033033606ac0a682ef065a2dcc3a5802913b905361dd81330272055c0a684d587221b0a258c0c509a90b16258818516e61d2c3b9414d860a11844608b0f117e252c32282c5029913565b9874b0c0a17d45bb816f0d721aec1c883050d6d12c60b3860316e61d2c30285f516ee05bc35c819b0d760e240998305056604e415b8645005227ca0f7c16716ce00cc08784fb0962026430781a7025a07bc04b85cd146907be5b98b77034e05bc206830508c21b1c0f744b18132186c30081670c062dcc20685f516ee1d8c01986d5034e05bc2a8832d09aa1cf4258855d8b9a2b6a26acb730bea069c2068b7702de15441928173045205d40b386530e9600cc22d843d056a1354127855d024913561c4852f08f2135423f80290dd91b565b9874b0daa06143b946d596e61d2c30285f516ee05bc36a86ba8eff0cb4177477b8ade17e23bcc1a70b491dde4dc8775812e27823b9c0250edf00a44ae476d92ce025c4c5476b8a4e1d9e6018bde8ecb11fc22684c508ed1d8e21f80328eab02644e0474b881a17d45bb8335035a1d262a8816e8e870614600451d840204aa1f3c42b17821a1458c424f8a3a145c1f3824e8ce320b4415828a896305d4182846308c22c3c58884e3089e12c409c86708e7b10f40194733861a0c144c2472f861a0c144bf472b8d4e0bcc1e18a3e8e5302fc05347238d4e253416082a88e3f07f40954719812a2782388c17502e11c1604a8aee8e030cbc17746ff804a26aa37cc0bf00311bce01189688de326f44f683c3172d1bb610089e28dd70e4415546e7812a290a2e2c2c30b891b7e2fa82f08db317c45c18b7e8daf026455846d5861a0c144bf802313a51b060c2803e881f103c2fc455185de118423d4537860a059c3018b73081a0a8c23f8645089e0adc1d282b10aa20c9429b847689a70c9423a82b507121352019c6c10066134c36a8a8c8c7f155c31f46d5865a1a9c54486ad96e617d420682ef061a25dc2188a9908fe11ec0d686d689a71b04019842b17821b640b3860316e61034360803305462214443828d09a610c454c847f0b9a11ec19283310562154415b84e50899) (ReplayFast.packedGroup 6 0x916211841d070e06562a7854d0f6612a43d441838a9e15342a587b50da6111c3dc417982fe300207bc61308d5024e017809311f1028607b80a10e7a0a1c142827f04f20614013867081ef028401780f7087a060a07bc73d048a028424b80f7032a11fc5b9860508ca026430d85d5000a14d4299802f02f2060e013872c82f3152c2a6854f0fd6108c20e843f070e1f5c0bc818311560f741d0853f06ee0c3c14787f90bae085c22840f7848a1cf40508521013222e421e80f6832b19cc21980a10e7a026407bc17f10e502f6004854f0a961bcc3a040a1848a1cf4050800500121d3423f8521017a125c2c582450e7a0284002847f0012148405e842f0db502f6478842f11e9028620e824509f61064050802d07a1028627d802f0a960a1c13f8279005a009c11b8195014203dc05e474d800a1174004458b800a11fc2a6854b0b1610ec21e88cd1116186c5d48b8302320a5c0f585bf86e212fa2c5c005001211fc2c543cb8c36135431788fd08d610bc2908906848b2d841e582448b0300bc46f88cf057e203a14fc47f084e107420c82e9067e0a7c196809b03962f4421f85bf0b01072e017854f0a9a152c143827f032222040bf871d03961c6a14fc2e9084e106419f847f088600bc24e854f0a9a152c143827f0f921f1c254849f09561efc5b9875d051210341078bdd0242066c0c88441068a0a7c23187a28e8f00bc3a347498c061912222c32f088917362458b73174e2ddc07b81728397072c0b74581805e153c2a6854b0b021ecc3da87a30a42127c04d85cd17d51d1e24788b68e8b153c2a5878508be1e1a1c6c02f050e09fc0cd855d03220654269802307191cfe099889c8e7b00bc5f44737805e153c2a6828704f206d4452874c8e6300bc143828504fe09e4482817f11251cb65f7817f030a2072395c28704f206d42a788d1114e0c140d387388e4f23bc18288d48e4b0f0447947238d062dca388c32505611bc6300861a8d9308b40b940478a961524023404b8916012a362c13f02511aee0398342808f145428b83b504522efa017c02f050e09e421b80f1008d19362f482a88c5b07b4458457b891a23c2268c4890855133e5f9829088db0ddc08e440f827e04542d1812886ff16ac3164341881e0bba18bc28704f204d40da4047862e10e402340f581ea140c5df4337857a0242198c4e3099d0c5e017828704f200ac0dc42f582fa05ba0e3c3770791063e5fe82928097126445c402f8a961524025802f038e10d43b4890705ea2dcc5bb840d031e0cf418b864d0d7624220c7c1c7086a00bc21c888f050e09fc013818f0d9220ca18bc325067a19340f942f5892623d20e3c1c700960bd4216876911f9071e0e3848f091a22ba0e3c6c5009610dc17a83310c362ea45c183170a0a04540f581ed02721274211841d070e22bc1bb837f052a0adc0e343178d8a012c017843705ea0cc42a7854b050e0a1413f827902ea05f423682fd062e0a5c1bb867086631da446942f5891200bc025861b04d617542bd82f5066e138c1a0833d071a04dc09981fd027213442388330866f10b401781ad0056211a17ac4890d8a2dcc206818d0aae10b40178439050e09fc17a8337004e063c41786c982fa0d1219bc54b0a920c940f986bb11fd0bd624486c516e610340c68557005e153c2a584e3066e0d040f982f502de05d40be846d062e20da17ac54b0a9a1d44362849d005e10dc2a785490846107428a82f5070e11b43a28175095e1412362c42d009600bc21c854b0a920a1c142827f04f21c8c4488489031a2dcc2ab840d1116138c19b8341067a20ec0d6817303e608a428b88928aff12242bf46b9884610741c3455f835e04a21bfc54d0a961ae2172c48d06ee0dba14cc48f0c3500be2a4854b005e145420e8419079e10dc21c8025008d00be2168439005e2254025854f0a9a1524143828511fe0dfc4548161034e04fc17286c517221b24237855f055e136414c84c512150dfe017843711aa10e444a88ef0a9e152c0998139086a242437a842b0c360dfc5e08ba902ea045c378846c8deb123447b46f185fa16cc14b84ad066d1bb60d381288d072ddc2fa817301360bca318c63102e109b608a859f0dda167208ecbf3052900be27d827f04f208d40178723117623b408e822d0dea09b2076cba10b7500be13f8437050a14c421a86f1087207ec00484fb04fe09e411a854d0a92109c211841d08320e1c1e68683013603b41a18029005e13ac3be46f18a62124427d827f04f208d42a488eb17ea1c42136c26d0de11c8e3b4804a8e231cb437ac09b0de10d0619b854f0a9a15241a046f388de1d3a378c42b173206342ab854f0a9616cc17982fd01ee1c4423646ed97322ddc17980f702e11b6e04c88b88d071b6c34187448db712a425787268dab1d6c45541c78a9e15340e384710faa1b6c22587928d9f0e6c15a46c787360aca35cc7450e8e1a0e25587248c9b06b442545d391fe14c447e45af97f604522a8c1670c06114a025c42d009515061968445977a0bba1c6c1ad034e20f21a2c54f0a921932025c43700950cde04d854f0a9a15243a6846f0ea5012e2138419068a0cfc21182df00b6012c18dc8e711ae0af4462404b8846109c16f8419068a0cfc02d854f0a9a152c18d82fd08da05d41c6832d0096233418385af0046174c21a816f0e82)) (q (ReplayFast.packedGroup 6 0x8c123872d061a1c2a0b6c02f0a9e1b4423185a10d7903c605e820f087610c407a8335064a024c091854f0a9a20ec423884b05620a7416a816d0ff902f6107843101ea0cd404d83250126060c091854f0a960a1c13c8009017a11bc37282b105360b543da830d048a03c4123c81d02961fea122c847046b008c417420f814200bc2a7854b084e107418c82350006083c23787b4846b109c20e80f5066a060c2118419050e0a1413f8279060a0c341dd82198046208a107c183084e028420e802f0632044c002812301ea0c94049854b0a920a1c142827f04f20ac415b820f10ee0a4c2ef8bc10bea10ac27e86b71129083e21380a1083a00bc18c854f050e09fc0c881cb82fe1c2a0a3c217093a177c5e08605085611a427e84c3048e04443ac84bd0f520f7c1d08527180a13b207ac3250126060c09180a10a9e15342a5828504fe1fcc44180f5001211bc1fc87eb0dca0ac415b81cb118a051c473842f11d61ae43eb84ad03f61d820a3c54f0a96109c050841d005e0c643da830f062215343f582170886051c220820f06e212f414a87610bbe04443028466841f12742a5854d0a9e1fac004853f0fae12fc1d081eb0c2a104433284ed098614e428281870bb5072e050843105aa239c0a5880881eb02840918883064a024c0c1854f0a9a03d4218843b11ce23ac23f82b1053a0b54404816d8296136c37140f5830602840178427083a0c6407a811388de0fa207ac0a10246220c4628427083a00bc18c81830a9e153407a88eb0882116415b811308c605b40dac48d11c905b60c6861b17722e0c08c84af0529044e2a7854d0f660a4c24f8bf281eb0014050812311062314213841d005e0c640c1854f0a9a10bc473811308c6062436887b31052112c1498bc101ea10aa089c123005e0a1c13f8191014210bc47380050246220c4628427083a00bc18c81830a9e15342a5870b0e361af4189844b105203d430d8505170607ac2df829481eb02842a58549083a106427e88ef0a2a00941e740938306048c01780a10a9e152c2a4842708460a1c13f819101ea145428b83b50452024c04d81f902fe06d40b685bb0b6a2ddc5cc8ba903962dcc0898119094a086447541138a92152c07a85170452024c04d802f0142060c09181f902fe05b45bb8515076a16ec5cc81cb16e609fc1438191036a153c2a684310876044c475847f093e1c6a0e5c27f050e00bc0c880a103f205fc0da809b065a0bc4182845d118610ec0e588e083f3220c19688808127048c13f8287005e0644050842708320cfc0c1854f0a9610740fc87150f9211fc23087a7063210c404941f9824609fc143802f032202842138419067e060c20e81f908c6021c18c829b0862083c04941f98a92152c07a8517045214541da812304fe0a1c01781910142109c20c833f0306153c20e855d0e2611fc22e8087063210c40fc40f5824609fc143802f032202842138419067e060c2a5854904f203d444188ef02fe091438a87170a0208d437e42458306028407a8123110605fc477827f050e00bc0c8854f084e108c0da852111d610ec10cc42f05be044c18d847f0e0506d62a7854b043103d6091827f050e00bc0c881830a9e152c07a809b065a2fac440817f02de2ddc0da8219801211bc38e41b58142060c294811316e611fc27e800481eb048c13f8287005e0644050842708320cfc0c1841d01ea1574296873108c6148404383190536083c60a40f5824609fc143802f032202842138419067e060c2a7854b01ea1cc438a871308ba0d0207ac0f50356060e01780a1084e1064143827911d2060c19f80ef048a011c4828219062e06d42048209120510260f9849103790916017819b026622920c1c02f0ed2240c2048905030609145b94409805e1da448180a111d21134204802f045a22da226c02f0e49091601780a111d2152c2a485150a2e0ed41148682830700bc24a88b6824700bc21f843d0246233c480818306ee23ca0c1c43d024600bc48087470306186c017843f1726233a0c1c43f087a048c017843311f202841228183089a109c20c82b708920ac435d8b90889b00bc22689008307048c017843d1202028421f8433048a23e40c1844d89c61da44814183824600bc21f88cf014223a4213841d17a210f4480843311f2060c1838831048a1d1c20c861b0baa113415b82c30562203c3458342848b00bc47c88e9084e108c20c833f05be03bc1074123884e028420e8bd1086610f421f854f0a9a091446288eb11ce11fc0c184cf08c6119424f84a50e36048c3af44cf91d623142a7854b08461074472838706ee1f5a232c0a1087e2314213841d17a210f4475843311ce11fc0c1854b0a92118c29088ef0a2e08a45b98b7702da0ca60cd81a70e7d060e2a7854d03061ecc368849f0952112c2674245884e028420e8bd1086610f421f854f0a960ca447d88cd060a000c1e8857b0ed223f429888ff088e09143da44478a92152c28a83b508de0f765ca82ec87a3109c050841d17a210cc21e88fb0a9a152c20c833f02261e9c17787a51732127c2154329887e0ca418286d4865311fc0028427014210745e88433087a10fc2a7854d0a9214fc0c187b30da2085c2258785048a1fe435c87a907420f7c1e8890709da13643328b5d0f460fe4194861487a3085c29885390986135412381c30ed5) (q (ReplayFast.packedGroup 6 0x26c182830d10ee208c0bf8023068606e41c680e280ab012c21e842701421074017843b06320c142a6854b00aa12fc0f58003001204e42a481170b3e16745d48b990c0a04bc23f846f0c360bb41da85030a2a23fa097c09b02ea11a2089c771022d0156025843b087a02f41b88305084e028420e802f0632015404d40bd850e00bc166409b850e0284017854f084e106413c870b0e5a008c1a181b9010e026c39c4055884e028420e802f009610ec18c8305000611bc34e8b7e80970024050802f084e1074025843f17a2048402a88f911f6233418283d10006024c2bd8769088e174a02ac05516ca002402580a1087e04e401780bd119e044c15e80ff11be20c43888123860e16ca089c02f0a9a15242a884e3120613641c4842b0b720a9c3b488de81ff00bc2138419057a1b2c46f40bd80aa00240258121084e028420e8bd1087e1064143828504fe09e423f829f05620d0c0498305061a0862049c54f0a9a152c3da87b309561d6202ac427014210740258bd1087e0024017890100aa11fc0ab872a80ff153c2a6854b02da1d8425087ea80ab00bc2a7890111a2204423f830505861e12025cb65005e0284213841900962234447888b053e0ac41928343005e2234143828504fe09e42d9830d0046206a025c055005e1cb402a8031004a10ac5cc802f02fe219c02582b101de0bcc0ca83c70e61012e192804b05e5015e017817f1201015630d8ba90c960022025c5490a960ed428a80a1005e20c4482802509d50026050854f0a9a048c0c1805700fe11fc02582fd0012116444588e7060a233421d88fb054215ec1b8861b0c0218b425a4009830601fc0258057001211c423f80bd00aa0c1404988cd087623ec2bd81aa81270c1403ac4310da9015615b818300fe11fc05088e7086210bc46288eb036a10ac5e0829506ee2392025c07f030611fc050854f0a9a012c4738431085e116446288eb056e0a4c0da8bf28097015c004807f08e2060c23f8483017a024c09180a10a9a152c2a4853f084e106402a80f10f4e1cec36987b906860abc03a821709b21ebc35984c5073a0fd407f825b112223f4277842f0cb6199c33d85db0a76061c02583ca81e302840178427083a0a6c18c405580ae002403f8471017a02842a7854d0a96109c20c845900aa1f3437487510f3a0d0c036801b05c21a3a02ac54f0a9a116402b800900fe11c405e80a10a96109c20c80550f1e1aec39a4055830601fc23f81230fea015c0048471090202f404982a3014214fc1d280f10b9e01543328113087623ec2bd8b73088e17d447f82ed0a660ee41384113814200bc2a58427083a0c6422086d3093a085c27840f1805e152c213841d08320b1c165828d06321e9c39d86d3068601b4003868880ff015c05e80930546060c050854f0a9a152c2a4842708321fac3e486e50686085c02c80f10982136415784590f3204bc1d288e709de198c02a811300fe1ed2089c34d060a0b1a078c427014210642a5854f00ae02f43e483430a9a1fac00480930306048c017841d022610ec21783190f6a1ac426287dd01e22d74182812f1199044e02c80a1005e153c2a5828704fe01fc3da8147022600c418681991106062438e41478a9615342a787eb0012028401784410d62116426282af0fb9044e02c854b0a9e1b942a687eb001210c408982d5055e1f7412284c51122052c4094113886204bc11a407f814200bc213841d063e0c6414d8031086204bc1224057817a024c0c18123014200bc2a7854d084e107402b831900fe044c2208459028e001410782470f661e8c15787ad098a241c290849f01ea242a123c0a1060a1ac4468853109120654393420f8a9e15342a48423083a136415783870f8e1e8c3df8305095223420a3c45f08ba109c050841d005e051a089c183022602f403f845f08ba109c050841d005e015c0a3c319000611c41a04113885e01fc21380a1083a00bc02b8319017a024c0c181230a9e15342a4828704fe044c0a384d90daa0c140c886790f661b443d1870b08960abc3a241478a92152c28a83b500fe109c050841d005e015c18c80bd0306051c18286b1032a12544554147800a153c2a687b30da20bb42f885f517062dcc26188fd041e234a089c005085e01fc21380a1083a00bc02b8319017a024c0c181230a9e153408985d3028e028429884fd09fe1ac41ee4113800a10bc21380a1083a00bc18c854f08320f3408988cd11fe0c1427f87b0822710740508419079a15242a684d9000a109c01783190a9e044c27f814791aa1c9c44a87b30da2051c107c44b0525044e2a787c1055e0d42078c0a1085e2e040c180a111ce02f45b9840d06522f7202bc05700ff02842c640578876015c0c180bd086210ec07881130a42083c37a8b73031a18142068bb917ba066c0918895086202f40498183005e02842a7842708320a1c13f81910e6211a432a86bd0e26027c40a8343069e01fa107c43b16ca03d20cac5490a9616620b6c54f0a9a1652089c8fb0a4215ec47f80f58a92152c28b82290a2a0ed439140f1887610c405e81830142152c2a4847f08ba239c47d85210af623fc28a83b507b902f60498183064a083c05e80f102260a6c15840f1817a083c21d843101ea0c940498183024603c4158829b053a0b540b68023048e23ec417830d0329091e017854f0b42) (ReplayFast.packedGroup 6 0x126450443dd892e126c4f543d7891a126c53f43d5891a126c4f343d383a602821e8c2bd17522e0c2ea8115015a118422843cf87120ad21e6c2b70e2107560cb815d026604d407881d487970adc1c482b28127024c25943bb83f6093405243b597e60b821a8c2bd06a10ec61048020875f148428843ad823211ac1d5c6050b390e9630d8ba916f90e865dc819b0c86045a060c0bf018202bc09a813703a205a21cec305071d0e2e1e38ba682b7056c09a42af8216042405141d5855e07541c54393841204d21c5c2af071611621c6c5e3052d07560ea845886a30afc48f434f82ba00721a6c1a70d890d164df809513bd0d0e1178b62867f195c4e642e785ce275a194c5e505550c8614a8bf10dd50c7e04c89e4863b0b64159431b822e12b42294319827e07b408b431784d606341e4860b177212d42318118862b0af408e43118dbe177a187c22d05fb05fc5da855485f3025c4dc42ed8132279a173c09913a1096e244868080231514008416587c6096a0b1c1650502058a113c18502dd02ae11380aa81e30eb407840f581ea114a170c2c305290b361ad808e8593173c2d842c787ae104c1ea42a7841204da14fc17d0a090a6e31f847c851712545b94289838a11e2070c33501c10416082807d80fa037a086c10d0c120e4a05dc589017509fe0be8114842b09fc10a4287857a1aa2142c1ad08f509fe1598357056909e6301859a84e30b5415940a986e202a2137cb73081a2f72136c5a3022909a609e804881ef148424580f684b70924293421f843e04d20dec35b0379091e111821b026908d616184e3052a08d4229419785b20ac20c9c19304f6065a122c3070591090e1d783a9056508de209841b068508d65e0862a820f0eb40834219840e04da10bc0630ae6193210ac2e70565072e0e5820f866a0ce456b41f984d2101c07e41cb93ba0cb44ef41bd83a601b404741b5860e0a4a0ccc40109c906561618292832301e4005418795b60afc566418383ee038a0b6c39b016905ae190841b0639051e201853c825f05740994121866a0bca08fc209150103fe18282ee81eb2d9c2f382ab099204aa078c4d709e903be1d583b10169038e07580a2817b0614360863d02dd02ae1d984f68007000c21440a180060a2a04fc559055102760de847c8137154c08c40939782193a044c2430529021e0c284d48107055c09a407f88fe11a203ac74902cd0176044801880af0fec2c7405587822e9a029c1450251012e5e48b7702e2118c2884047845e05ca017c305068100860bf8638801f08b424c82f880130f1c1178bbe800b06141a04003800a0024211800308aa109c21f82e7002a048421e841d070e029a002c003001211542138423050e0a1413f8169002a001416f82890876014a002c27f050e00bc0c880a1000a009439680290095001620e80a1083215242a58005079e1452002c7690832028413c827f046e00240018455005e0a14143816905aa110407882b70272109c0028023068606e41374005883a10641e9827904fe08dc143802f03220a14396800f000a008446a809f0092224a010c02f0a621ad40554005805e00844774003801200bc143827f0006047c0c84003814200bc00188e9001204e4213841d0832001421f843d08662f4409088c511d6239c23f809300fe0c4c30d88290baa1144365831a800b0284001802f11d2109c20e888302fe012c0028023063d001601780a1000623a4441817f001204e42a7854d0a960014473847f0046026c38e871b008e20a2025c42708320a1c13c834303720d12023c02f014223a418988c501c610ec4754005805e028400188e9110605fc0048139085e23ac08a8ba9036a186a001c005086609fc143802f0322011c21380a1083a10c418c842f001204e4025830500060ac41928055111e015c08a82ef00b72e642cf4055860a10cc13f8287005e064421380a1083a10c418c8055084e028420c8343005e10cc011872c8007000c2a7854b084e106419f808700ba072c0fc404b80ea0012023c005086600bc143827f03220014025842f0862011c01788cf120202842a58423083a10643a380f5120a0e1c47983cd06ee0f043e9404b805e0c9415880ee808f02840178009027200142198427083a10c418c842f1202233c02580ff017a223402d8031088615342a4827f04f2011c071872102d61d1c3c080f5004a08da023c02f017a0bfc3fb80090272011c482826d02ee1214323809d0bf6020c25581170b3e2f045cc831505e5020e2a68549050e09e43a987cf0372016403680830d2102f6017847108de085405e40ff801204e40508427005e00142188433111a10bc480854f0a9a106407187970e6e0574365858081c7127c255811280b7153c2a6854b0006038c3da805b0f65038e017847108de173405ec0471209016e25584a90af10156001854f0a9a152c387870d0e16127c23785b2809700bc446854d0a961cb44188115060e167c387870d178212a414b400581420024017854f084e10741438285009610ec21e831902c202f4002888d119e015439688310c720c1c5af80030dde11c43854055805e23e42138419050e09e401180ff068606e402d400580aa11fc0024055809610f421d888b00aa2332002c009050e0a14025843d084e028420e802f08760c6405e81690a9e106413f8279000a))))) (q (q (q (ReplayFast.packedGroup 6 0xac4192843d1532062459a84c505de167c2f881150ad2155217dc42f08762c6424e8313004a11ba134c42f087a2a6421d8b19052609a42ef85e3157a2ddc5dc861e856b026448883130526063c5c1864684c30ad40168649012a026415a85eb085e10f421a843b1486296450c802712d60c4c02489270b321a5c015826101fa10141fe8413082e0c8c17d4649812a026415a85eb087a19240bf8a188c9300b415a45eb886a00b452d44ed89da2a6a15ac43501320ad459b809514b610bc5a3843d1536127423885eb004a26b41838143165e0af422381e1031d17ae21a8099056a025452d843d15360094276c17d13590ad621e843b013213b45448b1302fe025404c8a43004a266418682b50b3e04640f0842a856b2e64177832500520ad45e689f08aa704fc2a985eb022913b604c809509da0c141898a570c8b00944d145eb9752079430d44ed887a026404a84ed0c8a0a4c2f18b83177217ac0a18a57152200944d18189031e191e0f0861a8bd710bc21e8a8d165a19a42f54645885e0adc1598b2d058617ae4a78a4f017e166406b80a5097a028a276c42f013202542f582bf057a255452c8b35017e166401480d714060294197837109d917ae217843d0bd6026459a8a91088e079c0f082fc8bd70a4c2ef85f50efd013e02785ea8c87009401180fc84e709cc13d81b88c7b0b54158462d892e126c51e462b891a126c4a246298b5e25940c28a1c8c2b06b44eb4055892e01522cbc4970b2d0eae0c4830d08fe0eaa309c099012e28c2305c099012e28e22f7c1850bde141c0b844db8296136c33441a3865a069c5df418b8926062c375412d834604b2201c403027a052c5564187830e24e449d82bd1281061e0c382c105862b1a304c6a3156d18060bf83408bf71d5c08c45db81322c9a2bdc57b01f9176653c80971425174e18285cf891a0f2203ec07d0ced17360be89828b7f1b5c56045b18b62265411589708b6308bc11689668b5f05f40bf896e8b47178c5dc85df16ee1172059c0f901650fbe1bc83ef0cf916860be81188ab30cd42ac82f2851311fc14481668b3302fc05943a9853a0ea4159453f85b2006a296c53f092e14b22cbc3c1174516563538a9a8b1f29841168a3284bf026451641098212097a001c10900050ea608483a88b1304242c4442582122f9a050c1090141107e05f834e875f122c1d7440f976a1a321c2c01902720adc04442af8bf20bba141c13d022d09f620785bc82170ce415441098212042c13e8283014a12f41574283884a107c1c381090216029213ec283021209f408582af014a0e1421f81fa800b0c340d280048b1b0c340c280f6881306b420441f3866a06b40f9458b8d1a103e5b48baa81db03b40b74383834a103a1c0c1a7065a0d02001c3810706000a2c4c1d1026e09940504581857a30421f5c33908f9074609a81d1026d0ea61d483eb000515ee13080b487a7035c07e425f84be0f4a2bcc1d3037115ce1b2816688d311a40b7455d8ace2f04006829501720dc40534487890e15741e183c5162d157659083c71625121e5268a43078229021acc359090d15662f981c503e5118e18382f081270dc404982948377069c0dd44298936118a198c4890661064624d8428806f0b0c0a581908017195401b800a8aab001c01f4553827e16ba2a7c15d026913a65ee84e9055106f60de801a8a9b0c1c4c1454b827204aa2a4c2d9124d151624a849b158514fe53584930a590cf619e86ce87570eac08a453d845e16f2187c1ed061d051e0a384d886e70dd41b985d68a770c943674539892a2a7a29ac33d032d14ce4f5848b13cd14c619a82ee8a5b297c2488a608a532bd42448af28a2b124451e4503965a10b45974501951a10cc59644ff8936123c546843d166113f62498aea89ef0e6c26e415b840a056a234cbc708d113d626b841c89e3167c2dd861f144913be0bf816e89db1b6407f44eb931611360be8307098a167c2dd844c89b709e432244d7860a1312267c1190993167c262cbc11732176414944c1866a2e8a16bc49715c10536249814c80a30cd4028426d827e069c13641d583aa0c72131c2d70565051e26e8263028d0e561ca82b2897f2b9c2168ae48443088427b4103865e165c08144b5885e2bca1fdc3fb151112ce259843f086e2a52259cb1508722a1a203c2b7080d12be2578439087a2d02257ca95086a2a5a256c4af087212b2257cb3f08662a52256c42d152512ae5098439146d12a65bb8226894306140b8449f893e2a7421c8b4e893f10f421a8a9a890b121454e843f1639121621e843b1511120e2418a9d08662d22241c43d085e2a62240c9af087a25da23dc47b086a10b457d447b95f210bc580447188e210d421b8b1c88e32c6c21d8b4e88df26bc21789aa88c7118c21e843b14e5119e4b9843f1309119609f827e88c712341eb843f15a10b2653e843f159d053e164814e84db09b43624461841218e2223c4470c350b360eb82cc88bf005c01a801c88bb05f4226c61d04fd013e0a7804f0c91112e18980ac888f2e0c0564429891e12645ab4427891e2aaa211caef09322d3220ec17f0c511066526822b15a907d60fa8124881b126c2468afa880f01dc00c440394f6051453643fb886e2a6a18dc14b06350fe624d849315a50fd615f82a880930b0c0a5804887570eac23443e993c2) (ReplayFast.packedGroup 6 0x2c04c8095011e04242188a588183030405380a5048e039a084c08f0016012404a8a49148a123c2168433148e095450a408f8016026404a808f148610fc50c408f812a0264005808f148610dc52d40eb803a005c1ae82de811f025404c80490016297402480950132002c24781ed011d03a61dd80a681cf09340fd40d983fa0e24057857f003a196415b851e811f110c087845b0882044c09c814b124e023c09f8a24811f02fc0998135040a007400b829d05b601a40e98109014a03ac04740d78de2096a048c11704f2114a005c0490132050c00581df03c207b401289af006f05f4600400b8122050c0c98099001602cc01b82fd09ae167c5be40378132064c0a18091001600dc0598049085a1bfc0a581171752009414c89ae806f002c0488143032602640128037017e035a01bc00b0122050c0c980490132009401b80d7922202ce183817d099d00de012810f051a00a401b837104860e1c20d80e9014602cc22f808f070902ce13d828103f5002e0488143021e00b40c9828d0092026459c848f004a268c0058951017e00a40be81190b3e2f0401b837104860e1c14a841b056e0ff201bc0bf014a029c07380d703f6086c058400b81b22cdc2168b350586052c19181170016166c3288565006e003450080b901f202cc0588389073607f42bf8b3a8123050c0168193009202640488b39164e123c0f68245166a10b459b802501b2268a122c2bd04c2254401280bf134605f408c85fb0b360dc42f380a50556035c0f7c3890b3102460248099048a0244598848f0286043c17d8025053e2682048c193012203ce19680f28123064c18380490132024424781ee81230af418380250052258c1978090848b064c04c8245060a0c1c1a5842d0dfd0d2e04c82fd804a26b2122c1430092026412281e703c2123c5a4842d05fa2d3a122c0990696116c216850300520914501434b81320d2c1c78b2e8697050c08781930092026404a839d11b6236417d8b31004a26840c48119075a167c29285230ada2f045cc8041007e2dfc2a182f101be0d2c1f7439d873a064a203c32f0d4d0ff6046801887bf0c1422343d1860a11120a1c02d028602641e88b2709fe2a342158439004a2e6459789a10052150c19a89fc87a3064c016814307a2012404c83df091e2ce424f83fb865a0c1407943df857a0f7c54880250872268c59b8bf308950f7e196809087a302642418501091e0f445488a99065a10b42ca43d1887210cc5a3839d1669050e016819301320f440248099092a123c59c849f16aa0c141cd814287a30f7c21983d115210f7e01283d115222cd44d18439166e021e189808687a3009430d8b73170617d434283d112ee0c1c31d85b287a3009421c8029135a28141d2c3070a610e5e1cd8209016a02ac26e4329862606240c74263872e098a191c2c30296190217dca8d03da2cc2005c14b0ac62ea400542c58896244215ac1ad16f109860a58112832700b40c9804901322ce4589848f087e2a440f68505086e2cdc21f8a910312191212ac1ed0749064e12a81930092026458e8b1b091e10e4544802503da0a7c4cc42558326012404c843f086e2d3c1fd848f03da009414f89ac832709840c9859d16ee167c5cc856d0092026415a802504aa26bc24784b084ab0624186803f04aa150a15acba90052012404c8299140d0986024809904c22c7424782c484d302645444261805210fc04c8485139a123c0128977030a0c3430d818d0b6615a42ab803f04ab017c0b74245865e16ca0c9c04901322df40f581e103da2c74218804901322d240c980a3017e256432a818903df00944d741938092026407289af031205ae18684d481b7123c3b840d983121412024c261071210bc21a849d013202540248471168e296c01289ad01b62cbc15e82ab0bca2e0c056830701b1036e02484350132098404a8a5b004a26b424e847107362d4424a808101b300b459b4081860e01d6262842a8093025404c804900ea25ac21e8a1904c2036c04083890046009c4e08a57060a19fc0bf8a4f0aa613142784075812a0264130804901b6020421e843508761274012848100ea244405f802d02d6268c0c9830502fe036203ac3890132052c16181ef13420e6c4d8849500e907be161814b07a20ca206dc43b148600944cc4049810210f421d8099012a036c5218a19062606240248927017e154c512841d0b4615b41498407007d036e040843d087602641228a8903de253412a80da83df02640f78255861a00b458941ef831219542cf856d0cd607ba122c31301b609140c2831300620204130843d0132095449982c30526177c2b5866b0056273212ac09900920ad415e894f0736256c24a84d4848b0c4c0188081087a02640c28255152224cc161824500f200a44e64255813201244a882b5057a253c262863300fd036e018843d086a10ec05f802d02d6064c0c280d98132025413484bd09761c1c05280db01b2035c38783df0e121bec357850704aa004a134c0a30dee03640ef86fa810310bc21e84350876127404c809514b22c6454c802508de06241348313017e00b40b581930d2a020438684b70972029a134c42f013210f454c849d04c2025452c802508de062421d8b1912aa0bec13482bf165a0e6c5a58495064600ac501861b0ad219aa191c2b7085e10ec58c82bf165a)) (q (ReplayFast.packedGroup 6 0x28da1e2c17d03c5088626c822109bd0cee2778bb30cd1023631e82d504e20cec057808c816f0e6c05b435786ae10921bec47f06f90eee23f81a705bd0596276818502c90dfe0bf81e286fb014c1bf837c8287050c3bf42cf89360b3a1dbcaab075b0254512439586260e521d1c3f703290e7620c822f045a28b21cacbc3044d0e3e04c8a38870b276c0d28aa486fb0514228437b922e069449a4379812e0d7604c8a1286b32b2c194c09714590c8604c86e68637054c0aa80a0862f063412dc17d177218820e9c08f079608f2055c5bb0b6a15b45e08ba9007e0a4c0038114811305fc31840678016263c0058067087225ca033c00b03a610d44c8825b03a60c5c033800b086e10d42218985063602ac487839712fa04fc04440ab886e261418d814b086e261417085dd16ce10d4221839701561c7c4be431b86ee262a12dc1d3086e10d418b80670016264c4c5898513220ddc121890f04b62f0418d858284b726444c283770486243c327825b055307ac1544089817e029c0f5808906370adc13a42a9817e029a13ac69f05621be403582cc846b17545d482c302960c6c11a4243829608d2111c13f014706942d24067862e019c00583291322090c11180a30016262c15e85850bba179c30189930726082409c845309c2198426e42438016261a111c00b130e019c0058329057a26444c583770641028e18b800b12fa002c0338329027e26444c380a30bba16144c541298916186a051cb670252180c2f382bd055211cc228406780ce002c4c24067801610dc4c7401d817e1be400e81d700ce058413a822307a6028a085c0bf09a6055c01a40a7814e028c121810a815705b405584f686970adc3634329886a074e005898e806b007400b806903a600d218bc00b062d0c8e15f8582862f263c216898c85fb167c2dd845c84ff0c1c264827e85f7002c23d42f78922063216fc18508d10b462a38062844b0b441ca421f844a087a16dc2db15ee0f1c57142db87860f1457642cf891a125c58442a1891e2d3a14fc27502d109be19a826e853b0f0c26041d5885a10bc0ea429982fe0372140c33501b909ee0d7826e84f305142af426987361b3c2cc80bf080a15ea028c1af00a103d616081450c0603d2129c96302fa2732124c209016d045e0a58116847b12243084193857a064a05dc3a3017501f6124807c81b3126c06c408d80560064013808c83830c140bf8b8716fe0edc2ef85e316ee18145dc817102de11ac08a811904a6070411e852704221d9a133c4950065099603c8261862602f212ec3770b01057e0af86be84ab05fc1828380849b04fc123c17d03b505960bf897680fb05941f1807c848b2ebc2e3421b84ce097428b42138d8e08241c9845709ed034e19a80d3024107ee30d847f1789078e2af8b690195076e3768b69176106ee04b896683270aa42c885e70ae503760d680cb0c7e2f72054c5691706010414b80dd015106260c4866c8177084c1be80bb0c0d063e1348a7282bf07740f1809a828717cc2f386c28257125c30d411386760b3a072c0e50145043618981890c460a5a06bc48901ad017605f805c82170fb41c340fd867213a2078c2a105ee0ac2077c313030a11aa075c32f0551027e0658339013d023e244808e81cf08042be40d9892a123c5aa4011801a004422940b9827e059c30d8b671752050c09540b3861a02f2052c3070c49024e05f80b0811f138c2a8408782ce179c085406f892a08040dd404984120a9c27280b6807303bc10a400b81320254024800b011e00e4219806f14ba29642478093149e021c27c8a56810f00e404a800b0132023c037843314b2012452e848f004e021c4b5409387be295c2238313004e25aa048c1fd0a9501be04a8099001600e421c8a5a808708641038265016100e6021808f0016012404c809514ba286424781ed0126293c01c8091085a296415e826100de249a048ca19051a296c2208091057e107c4934091865225ac013817f14ae0c140c74039807210b422a86cd14b500e615b8a5d051a00e4037c0bf012202c409b8697080201bc272409194b2293c146820914be138c05281390121029605f8133002e03ac06c8069082a15ec2cc4093943229740528139026a04cc1048a5f01660adc05c8a5b085a29640a584e3124e024c07e40b9865225ac01384f514ad02ce09c82b1056602bc078801d124e052c52c842d06b21162052c1131431010e047800b0092026404a8a5d143228940f6819306e2010c52780e7022e166c2b28b6701fa249c05982b7001a02e405240b38016026404a86c70256080452f40a59432029c052824d03f609d410d80b1016a100429b864314ae02cc4b540fd817e029c052824d03f609d4111821b002e1a5c058839900ce03f2073c13f027a057c2a48a588087023c04c800b0092025452e8a19144a064c1bd837906e207b4430885f01ce043409c813f027a2964493842d017e296c05280170652010c4b5410d811e026408b859b0b3e179c5b38bc102560804086415f827204f434f892681cf0adc073410d85560aa414983f3068e0432073c2bd057e296449380bf003a029c052815f01cd064e04c800b0092025452e81ed091e023c0ed81170112166c15b8b670256080452f86c7149e0af40c941db827e064e52c842d062e296a0a1c1db022d042618983c8811f) (q (ReplayFast.packedGroup 6 0xac41388431017e0064060839906b6000a06bc3a1037e106c06b8099028106fe21b802e82c3059c30180990c16248c51a84e30296114a0a0c419147500be20d825f06be0504017841b003a058404c8199876228da0b0c161074202644dc832f032610b451a41618132082431c817d071d050620d802f003a02640248a2e805f106c01783a1082e0f3a017c41b06be050420d825f08360f3c1d0802f083606641d0852d02ce071404c8160833314b421584c5060e02641c740d78926126c51d402f883600741d08199005e10d41e7860b06ee026451a824301ae0aa44914199883600741d0842d005f06640174049841201220b1c32f07e9058651e81f31371051e5cc841c805f292c27a8a64803b00bc00e83ec805f289400ec41b003a00bc1ae80e702ce2d9c1a6402f883600bc20240f5873609c206dc099028e28f200ec43b003900be218801d81b6097c00e80db005e18b407a83a106ba07a40b0840502562ea45d6813f022a08fc0b38b6701321b1411980550b2e21444278a2f04ae06fc10582ff06560dcc18a40f581b603d412f41618a76165a0a3c0990b2e0cb451740f581b600bc00e83a1028e03d40f483c10d9e1b1c19282b705e617c45c185830c15051e1d0814701eb07a41e0862d08562e640c6855705e60cb407a414789e61b3c1cd814682bf10ac5e085ff0b062e8c15282e481b700bc06d40f594aa099c51740db81b6298424c8a3281b7163c5b8402f883600bc12f405b86ca0a52017c02f01ea106c1ae83a101b613ec24e8405027e057c24d8851109e28dc18281c102fe0d8408a805b05e1057e09f861b17520454314822302fe008c4e2402f81ea007420d835d02be10d4073802f0132182c1b38a3482bf10d4073860b06ee0d2c08e40f581ea106a083c0b70c1503d621683a1085e036a073c48d093628e206dc60b02be02de1bb85d2805f294c51780db0631007620a806f040600bc1d0835f046a0b1c21d843103d202dc249816716ce101409f83c10ca6039c07a80991472023c15b801c81cf02640eb8922816f124c202813f03d2059c5b380b701ce28e404782b7088d03d60b18925125a11044948391027e041c198401d82c2007205bc3ef016e08040b38a3501ea28ba05bc3ef016d007604986970802007211ac02f04060d7c11a841f14b228cc09f82e0846b107c5198201016e08cc493813905ba1a7a101c06f0742106c0cc8437005d07fe09f81a283e304f41f041a3834e1bb45b484ee813b2ecc5d8402f805e097c04e402f813a0f3c04e83ed005e02740d1852d074207a40a0826b0bfa0f041c8818b06de0a3c02a41a3834600bc04e852d074207fc0f483c108562e6423182f70b5604ac5d481f10406111c15b8405175a07ac1b841f1975204f40f8851d046a28d2223c44f05610dc608e83710e51080e494890d0046088c4894107898e133437081070db907fe1d081e90a5a114422341f1827a02dc14186ab0a3a16940ff8203047e07c40df8851109e21ea223c2f70aae0a6c2234451832e113e1928596888f099c491429b827a1de20f4c0991479068e1ae809d83d2297a022c1a7065a02740d1850b0a1e11f402282f283470cb40d381a302e6142414d409d834e2de45d1850d0139111618287008883171c494442583d615720f4c02f03d228921f7c489092229a2133c1a70d9107a650c8267083e298451982f70b1e155c2e1817107de07a220fc4950a29106e0058a32805f00bc037c3cf14bd00be017806f082b0fb4512406f882a01ba20cc033146d105620a83a0882f0e4424986a0882b124c0a083910d410c665288a53063228ba133c201146501be0378a32805f00bc13383cf07da0d74249818d17721014111846501320fda202c0991469099e52f802f0742101420a84171452099c51044178742105c24a8a32882f00cc53180b9146d105650e826714251016512843514322974244861b175210140f68bad14b11016244861b175228d4111846507ef26e41c7c02312cd00be017838f079f026451d438f87420f3c017825f085a0fdc1bb838e87ef124c30d8b8316fe057a1f6c09914410f3e27d83a1093a10b4017819910d621b450f8a2b149629940bf81c1060a1afc5d8836117350666249803302bf026451b402f885a0e840af8a43032e0c941d08199143e28ac532817f034e00ba0ccc197064a066452d803301fe12542f985f916ce155c51081a717562ec42778629004626da0ccca5b006603fc24a84cb0be607141f6847c82bf10b45198199143e28ac532817f034e057c0964199892a00cc4958a29143a04f417040b7827a08ca058c0b1033202d2024c1370d9e0e6c05b8073080a0122169c325079d097616986c683af0b540eb41618df2058434f421d872209720ebc6f90d3e0fdc0b0c1d7043a05821fbc69701260e6400e43b3873605b410a83b309b90e863098a5685c32ebc28e405385c20fdc029426987420632038c39b0d9e09a4038859886fb0b0c1be44138412153a1e8c39104790d9e2158bc10b090d7e1ae8a1881fb06bc07e4311857a0f42155c4770986113a148c41305560d7c1b383110521104e2f285e9170617d4148836105e1022e0458159002d0ff6196812287e705fc0be898e87df044411943ed834e28821f1c60d15550f4e1e083c714650f2e1e5822d0456299a1e5cb05045e) (ReplayFast.packedGroup 6 0x38e04a8a79033200145778071155604fc0d14071804613aa028c61b17522dcc5bb811504da05bc09c86171555007e18e82d9032e007c2a74005812e02540028acb13c210e40388af1060a10cc57780e300a22aaa071c43315de2bd40ab843d026a2bcc06c81fd0b660b4c11e408b860a014623f8050800b001404a82db0116025c53c8aab13c2038c038c0c500e1038e13b8ba3064a065c1118aee8117001404a8097018a01244f082db04ee1302002c097000a0314045828f009229c2045c005020a022c04a8aaa8117031402440058116036419580e30936124c5408005156610d418440e381c62a7c24a8a7881c7041407185451555038e06c843509ea2bc424a8b508117025c1f3809514f2041455584f915e210d4131815b0102262c05f80e30086022c05040e38a5602fc07480e3070e0f94125851a81b306ac06c432b87f22c7c24a8aca86331cbc2a6401f82ba04bc057801e862b0e8c2be416b830a05aa036c3c7074d007e036801e861313d458142f796e62ddc1a1429f83a204d414f81b685e32bfc2458afa85cb12642478a0e85c306b419d4037845a00da16ec137026607f409c81d2839b2c142458b00809f073402742cd84260e5a0d5c49b0355041608780048203040408242c7835a156215ac22d05690aa619a8408854b12345514203812a080a147c00501cb002c53c4005800a00a4072809d04ab025400140e581ca0954002826d02fa0502072c0e504aa2bba13dc0970121016e2ee805b02cd09c6011898884bf04fc1f04255800a0274123c097040700a400141e1865a0592072c005005203920d1c02304fe262a0b2c1671746179c1b482ac828718641b2836d170d0506011898a81cb10c407240638efe15040a185f3056e0e245b38062824313442dc83f481cb039404e800307ce027400180e5024208fc04a842d04aa2bc206cc0d90a51048609080e5013a000c0b2813d085a02540d18af0824302740018199013a000c04a81210282065c1928005004603940d7c98b034e0c1c0be83408283039456c412d815216d2090c09d0006025404e8ae301cb027406dc0970005026e0be81e703c2026a059c09913e100160058004812300940014077832e0b6437c82cd0d3d018e34f80910d2d001600280db00c627940ff89e280c7036c04e8063000601dc138838280ef001406d809d15ca018c0018af9034a05040bf825f0b6a07ac5d481150d5604e44a080bf01ca005c4c680770165036e00280db13c2278c09f843507aa1de206dc005013a018c0018121004a036a090c12d040604fc0d785a50d8a04842d44203800a02740318003086a10341018674825b001404e80630006277c57280c1004a2622009c30506c6144a002c42d048e02740318003000a0a8c0e5801313ca069c30083050862276a009c4fb035e09ec578814102fe18042db812d01da0c242b8801300c900162168247000a27744f281a709de16ec21884d713b50016123842d013a018c001828f054a10c4578814102fe16d45d486ab127e05042dd8197004a0c9426b800513090a9656e81cb000a0a560128986851f0274031800304f710bc13d814102d216ec090c36d1732048213dcb01091a1afc138c02507e509a620b89e884cf00944c9425f976e13ba123c09d13be091c04e8ae30546110c0e584bf034a05a4277836b0ab5091e04e89df013a2b8c04e806300062b5c012898902fa091c34c858b027a124c0fe893d15d602fc0b64259812e2b2a12bc3070719094e5bb80ca8357124c2468b0681af123456f40d5892600ca031c0970e32027404b8063047e034e19781a501a615c403280cf01a22efa069c5b70be603542de40638356027404b80d300c60254578810d15dd018e06b823f034a0254578814102fe16d45d481150d5604e449f81970a7e0c9403b80630ae216dc2f9817301ab035417940d3813a025c216823f034a025457786c50b52169c2ba8b9916ee034c2de4243891a264211fc09515c508d6249849b13d1080e0be869883e70a5c5c283a4813b080c04e81f3046700b450c409d805a080c04e841a8407009c101420b830a2ec2101c02d03e60d74015802d040602640f98966840700b4101809903e626e406084311469080e016817d013207cc4dc8a2d034a030451a820309de0c4c1ca83c501560adc09c869f1245080e0f98099085a28da0f9c095013a07ca0a2c1450ef108060c2869883e7025c53c41dd891e281a0e0c48d15a106fe19c827a8357025c38c4199812e0f9a0b4c17f0d31059604a893e82c3258c1898a04813b025c04e4141834a13ba086c13f06fd036e577898b0182278204ec0db085e00ac2168431004e059435f809d0282162c0ee898b15e62bc40868aca8283281c50289f112c6043625384a50219036e01580db140609b4013825281b7009c382813f01820dfc033409d813a046206bc09515b103060be838280df052c1d5402f860e05f41c0401384b2004a010c17d0d7d007610f81688007000c017801d07420124153819b041210dc03781990132008452d406f9426286450b8a1d0936006619681aa8007000c51d809914be000e00183a101ae036c00e80d70182107c50c8a3314ba163c0f6826916f1000e037801d0742035c017841b01820d7420f8431000600642cb83cd02c1030621d802e8033002c51e400385aa)))) (q (q (ReplayFast.packedGroup 6 0x3640c68557019605f410dc0271315074e0a581d28093002c10d8ae9091a06342ab8613004a012210dc00b059a036404b8027031a096c10bc02d12cd080e567817f019501a60d6806883ff123c59841f3856e0d3a0f4c307060a25ea055c17d0156032a0f2c29f026d078e04c8a8c811b023400241d7812a293a01cc2130071036e18381f280d70c1c0794049931205f430e83e08013002402480db01ca01ac21a80d900160c5c0a041d197e606520e3c3171321039e0058aca80d70024035804980920e6c073406b81b601ac0058af080d704bc06d806b001200ac0e3800b09ea2b2a0e3cb3b15c612540eb8023134501be06a84f515a501ae06d8431038e002c0978af10012002c0358023127e262c0378aee838f04bc06d80090056071c002801b01b600240978213038f00ac59b806b167625442188b3508fe136c0a58669056e17842cd82b10c06071419282aa837b056453b41b9812e10120b6c493054903e621a8ade8013036c01580f902da2b645718009065a10dc56581b9028101fe31a807e8373096c18382ae836f096c12b4197886a03620c8c025134105b6015820280132b645718af1065a00220afc4d102be2f040b282eb06c5057609a81e082b329f40a68a80828f0fcc31c40ff828e03fa09ac36b06da2e3a097c02901b600ac3498002822f025c0f440db805200ac06d41139596262c06885e303690426067843515e103e60218a8c81e32a0c4ca844d15d9038624d82d681a3096c4c540cf83222bdc2458af281932bbc5658af10896262a046c11300560b5415982b107fe03c404683a9026e086c0db40b5849202d410f858881270ddc084401d84120a9c1c981d1003a02c203ec0d1019e0322031c2bf010d010e0498a790cde01f40498a89022e00b4548804314e2018c183802512ed010e049802d152229e408b8043022e024c19680e1005201f45448017066e2a62049c37900fa045c04980f9031e02645368063060e00944b940f986f203e4021811681f3024c20b80991501005e05f854f02ba04bc1038579002d024e1bc8099005a29da021c0bf04120a9c1c981590086024c07c81b8822f045c1bc8693143104ae04c8a76822f01f40c78029004a04ac04c892f12e6045c4e4412b926625dc4e68117857e01e419c81ad042d01f603e811714f20cb421d83d702c901f603e811714ed00660d38018822f10dc03e843b01322a4454e8a9b065a123c356407d886e01f2073c20905c501f603e8095013208ca070c49b0a7102ee24c849b1541022e04c8aa1056a273203eca7d00fa0614013897280fb10ec53c83d709ce00ac4e4407786720a12038c02d0bb100e6363839b041200e200dc2090726074400e816c801b003405d8116800b007c005807115c60014246843d15d10016038800b003e00141d0802913be006c55480251312080421c8ae6803701c4002801f0742002c21f84d3159210e40cd802515ce006c4c4407180e2002c00f8a77000a0e8401289890016007c571810515da125c01040718016007c00283a1004a262453b8ae3155201c4246849715d210d4573807708762b2203bc17d04b6107418986350ada01f423540718016007c53b8aa9003e00141d080250016007c18b8988803f01c421f801f037a01c6038801f00160014070812b01ce00940148433011601dc0d7843d081901de18381af00ee10e41dd89e480ef12341838077087210f4580408b931a257421c808b131d039e005800501cd04ae0708a2d004a00a44c289db0256043c214412b821e080421c82c881c310cc5198acb15de0094014898b13c20c1c09a8077834a06141ca84690892078a038c0050016000c00f802500ee01c401280e10256065c0d783d7086a29f41b68365171106be1838618832f0c1c082824d00aa2bfa095c02512e626340828995092e088c3b740e1959a29cc4c28465020a2ea40958ad480e300945658a79131609345778197064a06ba00fc01f087e0014001801f004a079200fc01f00e2002c00281ff01ce0094014810b12fa274418380e1030a10e455740e7821e10f42558a3901ce0c140e341ff8866043c5168aa5159a00a426989db087210a40cd826f159d007e002800300520014001802500e2002c00f8aa513a229b44be817d060e038200fc015001603a40ff80810926038c00f41ff92e613d403340e994e62614195831680e3002c0028a3315562b2c03884d30872066c0128af11316006e074801a80e3002c0028a3300e2079e012898a80e3002c53c81e700e227820f3c307001629e40be80e083cb0b5413a407d80fa01020ebc18d0bc2155c09c8617044d06f6218812703ad06ae0f381e504f902e624c80b88333126424d8b2080ef00a403b415b8132289209fc17d09cd01ee04c8ab680e705f40b8401b80360ac200ac6c70726082400a816c8037134c0ab81bc800b03140028613003501ae16a82b3056201cc0358137015e01ea00dc23f000b025c002843f000a025453c843115de0b5421b82b115e20c940ff829915562784004c14105fa2e642a14005812e0254004843315de0664002801b1556069c0a0830700d204d621c8af080d311fc16f401b89a6055c21c819b00d20504578801b01d30adc1ca4009812e0022071c4350355007e1848a808013025453c800501c6065c192801f155604140d3800915ed) (q (ReplayFast.packedGroup 6 0x125c56540898112002c008800d019e003401680e6819f0a8c06d8943085e0a644a040898092002c00880890019024616780ce81130a8c06d808901c603d42468091160103d62158b730b722ddc1fa820281e324fc076c13502c903a649f84971291039e0488ae681c7024457840498876012206dc02d041d022e27e8ae2809310dc006808b065e002c00880db127e2bc402481e681b700340458135018f0cbc0b2408b80160044006802d15d224f4571848d011502c60be898881170a8c107842b035a00942ba858713110226016893c80e3126c24a8b3a803b00b4008c011003a26e400680031246009c0448966803b00443ba800d003a00440458097127e2b8c21d8259011e10d4038401d802200743ba408f865e0afc313401d802202c4047800d012e24fc5798ae315960cbc15f8625060a01c40908af5085a007205dcae915c60c8c56440b18022025c49f80b1086e01c2058c00d012305fc065809f00fe16d4003840a811f00443ba808b8022003404b893f004e262c044c07902fa01fe19c81ad05a2032a038c09715e1004600880950ea9004612a800d00e2025404c8011004e25ac0be809e80e3025421d809914ba07b4013896b02fa0464129859c8073126c24789588037126c0ee4011924e0afc521400d801a00440f18a748023003400d80111506272453c8071000a29dc1e0807f00720b1c540407f801a00440388a7700362a0c002843114f20f044e481e5058e047a038c00d002201c2030c02700090046006801b0176022a006c00d0022277400d8ad900c22b645708ad7078209ec4c3817d15ae083c0d680ec80c30384013824a80a30a9c10480b08093150c3bd81888023003400d80991666012404a800300220642024c027001a006c04c803796662684008c499006d003600d800b001a27ac4f080110466036c4f04011804e27844f58497062e2572006c00b00360034008804915c62bdc10982a915e90126024801104f50126008800d0016006c024805109d62b8a028c0f1042601441e0844d058e264a028c0f1092e04fc4c440498016006c00680491316039c12e8277062d0126024849708620c5c4c2404988622b52008c00d00160754008893f004e06b44c5817d00f205bc2db85bb0ae215b4030803b018e00b451940118036002c0088027092e025c09f82168023025c0168a3c801b002c00d80490022009c002805115de2b8c49f814b00fe2b2c161803915ea09dc0478075085606341da83030ace2ee4006407f800a24fc0a58025000608bc044814680a301fc008c0490016006c048828d00a200140088aef15c6044c161893e8023125c0e38317131a26240a582c30782047402d8ba70b2e0dd42b2860305fe0ccc00840518036002c024809101c62bbc4c5817d00a201a408440e38036012424b80db035a2de401685b081b7125c18b409181222bbc4c58acb086e06b409f8af104ee0cec07a893e8123125c048813f1309024621b808d87e6139a024c00b00362bdc024899500ff009c13d404995fe2bdc0be804915aa139c03482cf086a2c12024caff035a139c21b8277160a03d419d8948806700944b1401b801600cc53a89c914f2006c038804904f629dc5398a7912e601fc53e843514fe0ddc06d407f94f2116c10981bc809329d40388a7904f600144978a7314f60b0c53b8a7912e606d401c8bc102b2038c215401b886200cc005801b086e29f200dc033001629d4038808d14f2116c00d81bc8067002c0198ad90066002c03f8ac7012201244c38097043d01260248ad701d22b7407c81b681d303a41bb842f15bd03a618985a3052d0246019800b13ba01fc0748ad915ae2b1c0e9809115b903e61bb80f881232b5c107843515be1234091829d0121087e0128a2e83a7074c56d40e9801600cc56c8027001600cc4ee807f01d22b7410f824b827e261a10fc48d01f103a60bf8adb158e06b423f8469004e0c4c4c3407f886201fa048c295145d01fe019800b00fe10dc56e407f8066002c03f8ad715b6074c4ee407f806601be005804995b200b418040338016012421a803313ca05fc21d89db09ea277c21789e3004e257412d831300fd00ce024842f009210d400580e900662bc45778acb02fe13d457181ad08fe11a4189821a8067012421a800b01d2087c174800500720ba40378b030926025c0488032843f087c00ac0150071087e21a821f15ce2c0c249813f004e263a10fc21f000a009c1258afd131a124c18b424b847e124c195899300d30c4c034423f82fe139a10fc17f047e05fc170821f15f908fe4a3821f8926139a074c43b0093002c02482e901d2278410f89db089a08ce13d895c843f10c41748005003627844f480d5086e2792074c049001603a4579821f01ce13d45788233047b10b4577407d835a0cd40c6807d0aed08ce17480e7000a24fc0a582c3011e00e457a421f843e10c4577421f886e2bc40e9c17f0501051e21b8af081d30124174800501d200e421880e900920ba4002801a81d30124174800b028e025c00180e915a6113413340e9804a0354074844d00cd00ce019898f01022b3a0a3c049001610dc0a341c7800a0c5c4874147886203641748005012e000c01281c7028e07f401989431606074c57c403385d20014019841d128e264c2b68188838f03640e340498016012457182cd13c2) (ReplayFast.packedGroup 6 0x4a07ac0f515e103ce0468013057a069c07940f5857a069c2468b0101e70e5407e80ef0046006a078c49b091e06ac04a801b00522972076c0ed0936123c59c40ef8486262a009c07703822b2a000c00b000210cc577843d08722bc40b381c508fe069c35f8b710ef211e40ba8229027214bc12781248003004c00c800b08720002052c0051279000604b8001004600ac01483a1035e259a000c09709f6043c0b3818d16ce155c21e8433000203bc0d28699175616f42d28175038608341288229047604e411881250b96172412785ad0a5e054414488b511661742000c00101e603c405240f395f209e44f240f18aae069413c82270cea06e2077c9e5122e0184105895c81a300b400240138872034400c800b08562f04077801315b903be005801908660cb419b86a715f1034621c80190016034421e802b15ce2ba403f827081a30064005843d0866186c5c1808901a2278c4ee858513cd03460b381c5031a155c2d581a50d3216f42d28175045204e4092824f0a5e069401681f901de09e4068828915b9034614381ef01a103be1f58ada81132b9c04489de8033002c00c80f1011a0ba400280ef00520ca2077c08d086603ba00cc0f1087202340058ac700322b3a078c0f1001603d2078c00b0872043c04680f301e103d6046802b159103ce0138ac881e30b244ed820108cd03be093838512721a6c56640d7860a0c1c033409d96562ca403f899e8127024c06b8ad88127126c0ff408d887e024c1478093020a027404640e596021234578401b80360392076cae9091a2b8a073c40d15dd03961ea89e081c718ac49f40d1837e250a024c0e309360122049c437087e024a05cc02b13c1024e21d80930862039404880d101710396072843b02fe024430d81691752039c12f8245023605e40ec814113c1039e5a68aef061e2d22072c43b012217b40b4817901ca00a40dc40e5941a08b44f140b9968e2bc405c8b5281bb2b7404c8b2e81b7125c24d8b0481a3034401483cb16e103460688223063d034657c8a0b001e2d6a067c2f7146502fe04c8097146d024e008802b017e10ec049801100520bdc00140bf811a2a8205dc12f002102d61a18a2e81670bb450340a593c6051448b40a3845a128204fc35515e62b8c519822f07a60eba046c097011a000a049c48b092e2a72046c0290021022656b81bf15c901fe246809280fb0a3418c40518332033a027c2e50a6500ce0048a70803f0ba400f401d821e0032004c0090019004619f80e50022010c32e803308760274095809d012e000c0028435004a02640c7892f12e629f40f48079003900ce021865d013a04ac027803307ae02640c781af12e5013e0128378806702742188099001a00cc0b68005125e100c0514033813a10c4363839b0d9e089411b8357044100760d280bc802317dc006c00d0022010a00bc49b091e26ba008c01700662784028801d0022003401689df009e278c2098268809f03cc18289e503c210d41ea403380a2007400b800d005a02645008033003610d40274033865a048c0194051802e002c3bb404f940a0c14079842f1405007600b80890166276a00bc00b003a116c006808900220004093804f00a2023403e8017004a01fa00bc2a303960db41b581930206005a046c00b001a0a8c02881cb003a0224008808d013e0cdc11e409f8546072c19b81e1002f005c572408d801a0a8c0e580a5159501f6564813515950146016804f80160074008804f000602fc0288197012e01f4571404f8016007422d800d011200440008127004e0d6403f8097009e259a03fc04f131501de24d848f1639013e0be80cb00fe027c2db85b5057a07145d4807702320454108804e810f0c4c07b401d811200340058087003a02345658af115c60cbc07f408d801600340448087003a0db41b5810315ce0ec4045401d811a2b2c578802713160c4c00e80d10bc618d414b80ef094612d2046c08d004e124c1b5836518220fcc15e846101b210bc57e408d86560ec4567408780160224008800d011a021c5658af1080e2b8a043c08d016a0a8c0e5833703c2021a05ac0c715910236013808c810f2b9405f81f3010d02960b28ac8806b02fc01a4089886e0294005808913ca27841d88234814b002c04489e1001a002c04480a513be0a8c0e58164814b00b417c4089886e0222047c99109162652044c08f0112002c00682a3005a072c012802d0862007409a80a4811f004404480bf0876014406c401d95de2bc400e833901b9022621b800b001a022421882a30396023c052cae505322b9a044c02d001a002c0448437011f0cbc5b981650e962bc2044c4370016016c0138089012e16bc2734089827e262a02dc61315c5012624c8b3c803b05fc2764011801600444f0801d0016003417482a3039603b200ec00b002200744ef4011801a004400580490112023c19780b5057e029415f83f50bce016c0f340b5865e039a047c15d127d0226044804900160044006808f017610d405a40bb801a2b2c21a833915a2123421585b9055a06841c48ad30492082415380fb0a3102d615180db07ea17945c1802d0175023e006893f011e10d4315408f867210ac2dc81a1055a251c1c48209054e09cc05a4089809200340058089065e03c404780ed15e1023e197808f01cf03b456540e395c6125c57640cf95aa))) (q (ReplayFast.packedGroup 6 0x56a003c00700920a6c010803f004e01040038049031a155c082802f001e03444874041805600fa010c0070092008201fc007007e01240c68bb90082041401781270096025c022813d05060f8406d895d004a26e2022c005031a155c02980250089012e003803f00920104082802f053600144a4893d00aa0c1c011890e809301040038105005e024424b8049086a027c028804b021a10bc57f4051820a0cf413b40498082125c003803f020a00bc00280e9027a012402583c5022e00944ca4049820a0014074813d0092125c13f802313290106003804100a22b8c010821a80a3001c020802f05460a6c05b4041800e00fc082802f012201044f0843515e2043421784228083041413b833d05462b8c05b813d034500fe046803f004a0d6201fc08d000e00bc4c2803f13b60f1409e835901a224e201fc08d005e001c0828051130a097c566803f127214d4002403f800e02344c2810500a207c2003c001002200ac000808d14e600bc008802312e629dc002892f000e000453c81af0172123417d402f80ae010401f802f0042009c4c34057819e015c0178ad700820414570803f031a01542ab8307130e009405a4057805e2b62026c17d0c6d00fe017803f020a038456c4041805e00fe0008a74805f033c021802f007e01040138b7316ee041402b8097005a003c02689b880af262c4f0804d82fa1a32020c02b007f0104026805b009a00fc0188001010a034c001404d804a00fe01f869900ca02c201fc9df007e2572020c02300b200a4020817d0ed9010600080410005011649f890f035e24f2020cb7316ee0414600804d0b6200fc576402f805e009c021810501ae0122017c04100860414067809d005e012c060842f0089012e1ee83e8805f00ac0828049005e0272022c423092e2bfa020c04300820114013804a80a70dec4a480471245012e015802d16e62ddc0828089001e05f434c89eb009626e2027c99113160c8c48740458082009c02181050082033c047817d0056013c060868d081e0bc42da81eb01520c4c21681cc8083033c021810500ae10ac30d8bc1175201140668aed15d2014c4ef8ae30b06010415b805d1279014e5b98b770a7a014a066c0cf0086015c0228031004a008c04280c701a628ca042c77507ed01165b98b77020a0114576898902fa1a6402689df00520e82022c10500ca00fc022899480cb059c5b38b7316ee10ac5cc85750b72069434c832f177603ac38085bd1756157c17a817b02ee01941ec83f105760ae4128820d1042207c2eb40578086041404840438002010a020c13d057e1094141403f8c362ea45b98b7708562e642b6817d07c2048c183803f0082118c03986ab023204ec1938085019a0f6c120805701bd033e04680cf005a0d6206dc1a50d3204442d240d781ae04d402440d7808a2bda067c001019e04140468a72819f02345648ac7008a2b5205cc2c3035e0db45cf40b795b2007c49f40a3861a186c5b98ba70c5e2ddc2f7404b845e122c600401993f627bc4fa89bb0032028c11783c700960e2a051c01916e5027e06d8af0807300e40714007834e06141ca8261000e076a04ec995092e262a03fc1b515d100664fd848b13ed003e4ca895d0a7a259a000c001001e10f4048400f8032003c04e800b0172000457b807f127e0344067409d8032002c0008af715b2003c046843d15e604a45c184390866009c064407f834a1a6c2198aee803310f400c800f013200ac0008027005a06342ab808905f206342ab85bd087216c403f83ca81132c244f3853d1471021e4f183b5122d003e21e8001001e10e4043818d004a155c044800b013e2bc2044caf714c208ac2de80231411021e0078087011210e40008025022e0f0428980be8113021c000800f0062043c046826b031a2dcc2b085570bea0094243839d02e20bcc5d38173068e06742e08511022d021e0078067812e014e01283a0801f0004087843300a6003c06b808700ce022424089ab136614840fd408980aa02dc4da4087886610e400081af010e2dcc2158ba716ee18145e085ef036a2d1c15e8081165d021e5a98b4d07be0204599400f886610e400080871346269c4d489a506ee0ed404b83a10052258400780a50111021e21c8001013a2cf459c8b37030a021a04ec0010872039c0878b7308562ddc5e0809d095e028c574409d8872043c03f8583095a0af4161809d000a254a073cb4500fe2d0a029c08d000210e4087805301ce2c8424289990b1a2c6a073c001011a039c4cd8067133a0f042108ba7045a1cca073c4330872000404680e70872043c02a830d01320b22073cb2502d62c8a029c001021e02344cb8b1709661d0c1168ac8800303b4219843d08720004046801300a603cc049802b003603c407380e301ca018403480ee81e7002c0794053811a004c015801b034a06ac073805306fa0d9457840f3811a004c07380f301e903b607b80f9001610cc21e8439000203ec04980e701da001401180e30036069413c80530b520d945e085c515e103ee07b80f9001610cc21e8001011a024c07380d901da001406b80e3062a07f41d940f9801610f421c800101ee03ec07c80ff057a2c0418280fc81ff10cc21e80e7000103f61488af281f703e4000848d01ee002c21c8af1000210f421983fb01cd03e6000843d01d903de21e8001011a) (q (ReplayFast.packedGroup 6 0x362198013001a0a9c00a82090336020c0c3801715ce0e540338988802f10cc009843d003e009400c801b0bbe005c25480e4803f041c05f400d8866004c0068025003e10f406c861b1706025c51b80210b8a28d2010c923147228ec0308079006d007e5728aeb00e210f45748377043a0ed40528036801b00342198013003a007c21e801b127a2b9402c8ae88037186c5c180190102263c4c685c5121d006601b8187036a013a006c4330026003400e84d30056186c0c38b8308da10f403f8990801b10cc0098025087a008c09984d3026e086406c831b001a059c0c185e7005200dc04b809c8027004c013843300162bc45778ae3060a10f401189e1062200dc00a80d900e9004e018819b003e004c01b8015003a2dcc5bb800b0031004e018819b0866006c0e7843d002605540fa401b83ee002c578801b1315004e0cd80950026186c5c18021057e00bc149403188660a9c00e861b170600ac01b800b019100be03181608057134c09981370052054c04581f7087a029a014c0c3015e0852010c957058a255200fc1570069007621e80d880370c4c0c2812d044d00660b78af1030a262a009c0130072006c132801680270a84578400f800202ec0078433087a007c00e8019159a004c0108acf02d62612010c0250651007e04c801d9596007421e8076803b2c6c00c8321004a10cc4cc816b1631006621e80190866004c5648acf15a22b345658027130a2dcc0b38b770bce089c0cd82a715a60b7401b83d1072207f4343813102ae24e200cc09916262b2c0168320801f10e405d4001801e023c05d800100f6003e05d801d001e006404c801f0042021200fc0970031003e05d8001003a00fc007800100c9003e05d801d00320004007807d009202ca007c00f01750066000803f005600a400080510b7e007c21a8018803f000401480510b7e2aac2a2802f0062177c01d801f126e065401e403b807600da01ec42f157900ee000802f00522aac2a280310bbe02b402d40318bea0bbc29d877f006d00a6000802f00522aac03a8001003201041d64029800200dc5b985f500520ff44c04029806e000401182e7088a10e455f401d817600a400e8085005700b400083b6805302ec00e80290109003e000800e8053026404b80218002028200ec001003a008424c8aaa8043000400e88a1113e2dcc21585f517820084044830708c606d41e485b307720ef41cf83490822164c014822d155500a600080890b6603145b9856b16f230040c080df007a017c01482e680432dcc2fa8b77003a0004512822f00da011c23a83be803b0004307802500aa0c1c00086a4800b00ac008400380ba026402e800f003a2abc020803f092e00840218003000a24d444b80b505ce00bc0628025031a2e9c4be856f1772155c185817d07c2168403982f5029208e401d4003805e043c1e183c100ae000a00ec031003a1822018c031006e0134029825d006200dc0258005009a011404c877100d5014e029804b005d014e022817f021e002c55980d5007e30040518053013d0136025802f008a05fc2188abd16e62ddc0b7861502d6197a025c02b05ce08fc022c04b00b900c61518042803b017404c805d0c1a014c02e803108b6010c00e802f0626050a00ec04505460134015801c809b0c4c0d680cb00d202ac02680bd072a16ec2da81c906a62f045d4829702320e7c108814f0595010e0218021005d012e21d80868087010c555806f0096026c4c0404b808600c4025406f95560ba4087806f04aa00c4044406f8122260202bc041007d010e01b8043001e00a4063801c808704d401bc06f0012010c0378057000e02640038105016e00da02bc057151901be21c80dd00de02c42ed80b10172024c4fe802903ad024e04984b081730264058c0b1016e261c0378ad702d6024e21e8092816f02dc56c802503ad02de04b8099043d02d6014800e816710f42df40b188662b6a054c10b001102860168a20813f08b41178a20803b0074173409d9246058c1d04095836206cc0504091831a2ee42ab85a103be01ca047c0071549022e1028207014101f6012807c8097012c4c04089804a2602043c48d0b7d005e00b80ee80e301c40454085800200ba03cc48d02bd00fe01f8ac480d724d43348aac80cb003c020c42d008101760058aaa80af026400340418082017404c800700830104016800500ae10dc0058aab154a2ab40358935076a0ddc032406b80a2019621a8ab08083015c02080430002041432e805c8083010402b843700162a94556802d005e01ac029405d80020a3a02dc433157901661bb83b480af10e40044053804a25f2028c48d084d012e012800e807701e40cf81a9020200ea024c3770b9d01160bf85cc805f00bc55d401995760c1455f400d801a10f400d80b308660144022801906ee02640434019801a10f40598433087e012c4ed89f913e627d414582dd16ee066c00c822712bd0066006843f009627d421e8025004e0d140a68018808b003421e80b3086610fc2158bc1008a27b44fc8049123101161bb858306a20112028c00d087a006c219843f0096281448e89f1140607440b08305004e2802024c43f086601240c5404b88720032024c2bf058227ca022c91b13da0ed44ff4043954e026455c4041820a010a01fc099156900be04c8aa8804300b4007c3e3012a) (ReplayFast.packedGroup 2 0x16001c002800300010016004810f0003003400780010009003e0008011048e00ca000c43f000100360468001801e02ec0008439002602642198013001a009c0168015003a005c0cd84d30056061c236843d0c15005e00e8b7316ee02fc11381ba802b0a9c00a80a90336061c0dd8395017d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22690 : (runProg 6 (evenMask 217) (s22690,get4 s22690 0) p22690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h74 h75 h85 h89 h105 h114 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have good : Claims4 f s22690 := ⟨⟨⟨⟨⟨⟨Z141,Z5976,Z141,Z141⟩,⟨Z1375,(R Z7145 u105 105),Z1375,Z1375⟩,(R u112 Z2434 112),Z3708⟩,⟨⟨Z360,Z6368,Z360,Z360⟩,⟨(R u96 Z1652 96),(R Z7520 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u55 Z2843 55),Z4812⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6680,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1927,(R Z7724 u89 89),Z1927,Z1927⟩,Z3109,Z5462⟩,⟨⟨(R u21 Z1103 21),(R Z6964 u105 105),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u74 Z2177 74),Z3433,Z5751⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z6059 u89 89),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1446 96),(R Z7412 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2481 112),Z3771⟩,⟨⟨(R u74 Z504 74),(R Z6423 u105 105),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7551 u105 105),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2950,Z5101⟩,⟨⟨(R u114 Z924 114),Z6780,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1975,(R Z7753 u105 105),Z1975,Z1975⟩,Z3163,Z5507⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),(R Z7002 u105 105),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,(R u48 Z2254 48),Z3496,Z5788⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6132,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1531 32),Z7445,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u114 Z2574 114),Z3827⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z6535,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨Z1828,(R Z7615 u105 105),Z1828,Z1828⟩,Z2999,Z5332⟩,⟨⟨Z995,(R Z6833 u89 89),Z995,Z995⟩,⟨Z2025,Z7809,Z2025,Z2025⟩,(R u48 (R u32 Z3274 32) 48),Z5564⟩,⟨⟨(R u32 Z1206 32),(R Z7075 u105 105),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2312,Z3533,Z5828⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z6323 u105 105),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1604 96),(R Z7473 u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2750,Z3861⟩,⟨⟨Z695,Z6592,Z695,Z695⟩,⟨Z1866,(R Z7704 u89 89),Z1866,Z1866⟩,Z3052,Z5409⟩,⟨⟨Z1037,Z6893,Z1037,Z1037⟩,Z2089,Z3339,Z5648⟩,⟨⟨(R u9 Z1264 9),(R (R Z7121 u89 89) u105 105),(R u9 Z1264 9),(R u9 Z1264 9)⟩,(R u48 Z2362 48),Z3639,Z5862⟩⟩⟩,⟨⟨⟨⟨Z161,Z6000,Z161,Z161⟩,⟨(R u75 Z1406 75),(R Z7157 u105 105),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u48 Z2457 48),Z3719⟩,⟨⟨Z380,Z6377,Z380,Z380⟩,⟨(R u96 Z1657 96),(R Z7524 u105 105),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u49 Z2895 49),Z4874⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6708,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1932,(R Z7731 u89 89),Z1932,Z1932⟩,Z3117,Z5476⟩,⟨⟨Z1114,(R Z6984 u89 89),Z1114,Z1114⟩,Z2189,Z3439,Z5760⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z6072,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1466,Z7418,Z1466,Z1466⟩,(R u112 Z2487 112),Z3794⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6448,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7580 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2958,Z5189⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6787,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u55 Z1980 55),Z7771,(R u55 Z1980 55),(R u55 Z1980 55)⟩,Z3184,Z5534⟩,⟨⟨(R u21 Z1162 21),Z7015,(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u112 Z2269 112),Z3505,Z5798⟩⟩,⟨⟨⟨(R u69 Z281 69),Z6152,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u32 Z1535 32),Z7450,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2647,Z3832⟩,⟨⟨Z621,(R Z6543 u105 105),Z621,Z621⟩,⟨Z1840,(R Z7689 u89 89),Z1840,Z1840⟩,Z3009,Z5339⟩,⟨⟨Z1003,(R Z6838 u89 89),Z1003,Z1003⟩,⟨(R u48 Z2035 48),(R Z7820 u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u112 (R u96 Z3300 96) 112),Z5573⟩,⟨⟨(R u32 Z1218 32),(R Z7084 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2318,Z3589,Z5833⟩⟩,⟨⟨⟨(R u69 Z329 69),Z6340,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u96 Z1608 96),Z7487,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2757 u50 50) u53 53),Z3866⟩,⟨⟨(R u74 Z704 74),Z6612,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1871,(R Z7709 u89 89),Z1871,Z1871⟩,Z3066,Z5415⟩,⟨⟨Z1041,Z6937,Z1041,Z1041⟩,(R u9 Z2096 9),Z3372,Z5671⟩,⟨⟨(R Z1276 u17 17),(R Z7126 u89 89),(R Z1276 u17 17),(R Z1276 u17 17)⟩,(R u112 Z2378 112),Z3645,Z5868⟩⟩⟩,⟨⟨⟨⟨Z185,Z6020,Z185,Z185⟩,⟨(R u32 Z1424 32),Z7398,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2471 48),Z3760⟩,⟨⟨Z404,Z6396,Z404,Z404⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7539 u105 105),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u49 Z2904 49),Z4902⟩,⟨⟨Z894,(R Z6724 u105 105),Z894,Z894⟩,⟨Z1941,Z7738,Z1941,Z1941⟩,(R Z3130 u53 53),Z5480⟩,⟨⟨(R Z1143 u85 85),(R Z6989 u89 89),(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2203,Z3456,Z5767⟩⟩,⟨⟨⟨Z247,Z6084,Z247,Z247⟩,⟨Z1489,(R Z7436 u89 89),Z1489,Z1489⟩,(R u114 (R u113 Z2551 113) 114),Z3813⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z6512 u89 89),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7585 u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R Z2968 u50 50),Z5257⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6796,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u55 Z1991 55),(R Z7779 u105 105),(R u55 Z1991 55),(R u55 Z1991 55)⟩,(R u55 Z3222 55),Z5547⟩,⟨⟨Z1180,(R Z7020 u105 105),Z1180,Z1180⟩,(R u112 Z2286 112),Z3514,Z5807⟩⟩,⟨⟨⟨Z288,(R Z6307 u89 89),Z288,Z288⟩,⟨(R u32 Z1573 32),Z7455,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2651 u50 50) u51 51),Z3850⟩,⟨⟨(R u9 Z631 9),Z6560,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1846,(R Z7694 u89 89),Z1846,Z1846⟩,(R Z3021 u51 51),Z5386⟩,⟨⟨Z1015,(R Z6856 u105 105),Z1015,Z1015⟩,⟨(R u48 Z2047 48),(R Z7825 u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3318,Z5584⟩,⟨⟨(R u96 Z1232 96),(R Z7096 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R Z2344 u105 105),Z3614,Z5837⟩⟩,⟨⟨⟨(R u69 Z341 69),Z6352,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u32 Z1642 32),(R Z7494 u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u55 Z2796 55),Z3874⟩,⟨⟨Z739,(R Z6632 u105 105),Z739,Z739⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7713 u89 89) u105 105),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3078,Z5423⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z6945,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,Z2136,Z3384,Z5706⟩,⟨⟨(R Z1330 u10 10),(R Z7130 u105 105),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u48 Z2405 48),Z3661,Z5872⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6045,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1432 32),(R Z7404 u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2475 112),Z3764⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z6412,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1749,(R Z7546 u105 105),Z1749,Z1749⟩,(R u49 Z2911 49),Z5028⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6738,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1971,(R Z7748 u105 105),Z1971,Z1971⟩,(R Z3155 u117 117),Z5501⟩,⟨⟨Z1147,(R Z6994 u105 105),Z1147,Z1147⟩,(R u75 Z2233 75),Z3488,Z5784⟩⟩,⟨⟨⟨Z267,Z6112,Z267,Z267⟩,⟨(R u32 Z1520 32),(R Z7441 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u114 (R u113 Z2555 113) 114),Z3821⟩,⟨⟨Z565,(R Z6524 u89 89),Z565,Z565⟩,⟨Z1819,(R Z7598 u105 105),Z1819,Z1819⟩,(R u114 Z2987 114),Z5311⟩,⟨⟨Z989,(R Z6829 u89 89),Z989,Z989⟩,⟨(R u55 Z1996 55),(R Z7800 u105 105),(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R u55 Z3229 55),Z5555⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7071 u89 89),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,Z2303,Z3521,Z5814⟩⟩,⟨⟨⟨Z300,Z6312,Z300,Z300⟩,⟨(R u32 Z1578 32),(R Z7468 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2679 u115 115),Z3856⟩,⟨⟨(R u69 Z652 69),(R Z6573 u105 105),(R u69 Z652 69),(R u69 Z652 69)⟩,⟨Z1854,(R (R Z7698 u89 89) u105 105),Z1854,Z1854⟩,(R (R Z3046 u115 115) u121 121),Z5394⟩,⟨⟨Z1021,(R Z6866 u105 105),Z1021,Z1021⟩,⟨(R u112 Z2064 112),(R Z7832 u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3331,Z5621⟩,⟨⟨Z1255,Z7101,Z1255,Z1255⟩,(R u48 Z2350 48),Z3620,Z5849⟩⟩,⟨⟨⟨Z354,Z6363,Z354,Z354⟩,⟨(R u96 Z1647 96),(R (R Z7515 u89 89) u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u55 (R (R Z2809 u51 51) u53 53) 55),Z3879⟩,⟨⟨(R u75 Z761 75),Z6656,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u69 Z1906 69),(R Z7718 u89 89),(R u69 Z1906 69),(R u69 Z1906 69)⟩,Z3104,Z5453⟩,⟨⟨(R u21 Z1099 21),Z6953,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2150,Z3393,Z5730⟩,⟨⟨(R u74 Z1353 74),Z7135,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u48 Z2409 48),Z3670,Z5942⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5980,Z158,Z158⟩,⟨Z1378,(R Z7152 u105 105),Z1378,Z1378⟩,(R u112 Z2435 112),Z3710⟩,⟨⟨Z377,Z6372,Z377,Z377⟩,⟨(R u96 Z1653 96),(R Z7521 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u55 Z2844 55),Z4825⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6684,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1929,(R Z7725 u89 89),Z1929,Z1929⟩,Z3111,Z5469⟩,⟨⟨(R u21 Z1104 21),Z6966,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u74 Z2180 74),Z3434,Z5752⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z6062,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u96 Z1450 96),Z7414,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2482 112),Z3773⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z6428,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1765,Z7564,Z1765,Z1765⟩,Z2952,Z5114⟩,⟨⟨(R u114 Z927 114),(R Z6782 u89 89),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1976,Z7758,Z1976,Z1976⟩,Z3175,Z5508⟩,⟨⟨(R u21 Z1159 21),(R Z7009 u105 105),(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R u48 Z2255 48),Z3498,Z5792⟩⟩,⟨⟨⟨(R u69 Z275 69),Z6136,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u32 Z1532 32),(R Z7446 u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2628,Z3828⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z6536,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1834,(R Z7616 u105 105),Z1834,Z1834⟩,Z3000,Z5334⟩,⟨⟨Z997,(R Z6834 u89 89),Z997,Z997⟩,⟨(R Z2027 u119 119),Z7811,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u48 (R u32 Z3280 32) 48),Z5565⟩,⟨⟨(R u32 Z1212 32),Z7076,(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2313,Z3561,Z5830⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z6324 u105 105),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1605 96),Z7474,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2754,Z3862⟩,⟨⟨(R Z697 u10 10),Z6600,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1867,(R (R Z7705 u89 89) u105 105),Z1867,Z1867⟩,Z3054,Z5412⟩,⟨⟨Z1038,(R Z6894 u105 105),Z1038,Z1038⟩,(R u9 Z2090 9),Z3351,Z5649⟩,⟨⟨Z1267,(R Z7122 u89 89),Z1267,Z1267⟩,(R u48 Z2364 48),Z3641,Z5863⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6004 u105 105),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1414 32),Z7158,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2462 48),Z3741⟩,⟨⟨Z391,Z6380,Z391,Z391⟩,⟨(R u96 Z1658 96),Z7525,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u49 Z2898 49),Z4875⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6712,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1933,(R Z7732 u89 89),Z1933,Z1933⟩,Z3118,Z5477⟩,⟨⟨Z1121,(R (R Z6985 u89 89) u105 105),Z1121,Z1121⟩,Z2192,Z3452,Z5764⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z6074 u105 105),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u21 Z1483 21),Z7421,(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z3799⟩,⟨⟨(R u75 Z544 75),(R Z6496 u89 89),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7581 u89 89) u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2959,Z5191⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6788,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1988,Z7773,Z1988,Z1988⟩,Z3193,Z5538⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),(R Z7016 u105 105),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,(R u112 Z2273 112),Z3506,Z5801⟩⟩,⟨⟨⟨(R u69 Z282 69),Z6160,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u96 Z1546 96),Z7451,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2648,Z3842⟩,⟨⟨Z622,(R Z6544 u105 105),Z622,Z622⟩,⟨Z1843,(R (R Z7690 u89 89) u105 105),Z1843,Z1843⟩,Z3012,Z5362⟩,⟨⟨Z1005,Z6839,Z1005,Z1005⟩,⟨(R u48 Z2039 48),(R Z7821 u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u112 (R u96 Z3306 96) 112),Z5574⟩,⟨⟨(R u32 Z1219 32),Z7086,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2341,Z3593,Z5834⟩⟩,⟨⟨⟨(R u69 Z330 69),Z6341,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u32 Z1628 32),Z7488,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R Z2759 u50 50) u53 53),Z3868⟩,⟨⟨(R u74 Z714 74),Z6620,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1873,(R Z7710 u89 89),Z1873,Z1873⟩,Z3067,Z5416⟩,⟨⟨(R u21 Z1044 21),(R Z6939 u105 105),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u9 Z2099 9),Z3375,Z5679⟩,⟨⟨Z1307,(R Z7127 u89 89),Z1307,Z1307⟩,(R u112 Z2386 112),Z3649,Z5869⟩⟩⟩,⟨⟨⟨⟨Z186,Z6024,Z186,Z186⟩,⟨(R u32 Z1425 32),(R Z7400 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2472 112),Z3761⟩,⟨⟨Z405,Z6398,Z405,Z405⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7540,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u49 Z2907 49),Z4903⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6733,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1943,(R Z7741 u105 105),Z1943,Z1943⟩,(R Z3131 u53 53),Z5484⟩,⟨⟨(R Z1144 u85 85),(R Z6990 u89 89),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R Z2212 u11 11),Z3458,Z5770⟩⟩,⟨⟨⟨Z261,Z6092,Z261,Z261⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7437 u89 89) u105 105),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u114 (R u113 Z2552 113) 114),Z3816⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z6513 u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7586 u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R Z2970 u50 50),Z5283⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6799 u105 105),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1992,(R Z7781 u105 105),Z1992,Z1992⟩,(R u55 Z3225 55),Z5548⟩,⟨⟨Z1191,(R Z7021 u105 105),Z1191,Z1191⟩,(R u112 Z2287 112),Z3515,Z5811⟩⟩,⟨⟨⟨Z289,(R Z6308 u89 89),Z289,Z289⟩,⟨(R u32 Z1574 32),Z7458,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2652 u50 50) u51 51),Z3852⟩,⟨⟨Z634,Z6564,Z634,Z634⟩,⟨Z1847,(R Z7695 u89 89),Z1847,Z1847⟩,(R Z3023 u51 51),Z5388⟩,⟨⟨Z1016,Z6858,Z1016,Z1016⟩,⟨(R u48 Z2048 48),(R Z7826 u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3322,Z5585⟩,⟨⟨(R u96 Z1235 96),Z7097,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2345,Z3615,Z5845⟩⟩,⟨⟨⟨(R u69 Z342 69),(R Z6360 u89 89),(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R u96 Z1643 96),(R Z7512 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u55 Z2797 55),Z3875⟩,⟨⟨(R Z746 u11 11),(R Z6636 u105 105),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7715 u89 89) u105 105),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3080,Z5427⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z6948 u89 89),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,Z2138,Z3385,Z5707⟩,⟨⟨(R Z1333 u10 10),Z7131,(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2406 48),Z3663,Z5922⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6046,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1440 96),Z7405,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2478 112),Z3765⟩,⟨⟨(R u74 Z497 74),Z6416,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u114 Z1750 114),(R Z7547 u105 105),(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u49 Z2913 49),Z5053⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z6739,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1972,(R Z7749 u105 105),Z1972,Z1972⟩,(R (R Z3156 u117 117) u121 121),Z5503⟩,⟨⟨Z1148,Z6998,Z1148,Z1148⟩,(R u75 Z2235 75),Z3489,Z5785⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z6116,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1521 32),(R Z7442 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u114 (R u113 Z2556 113) 114),Z3823⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R Z6528 u89 89),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1820,(R Z7605 u105 105),Z1820,Z1820⟩,(R u114 Z2990 114),Z5312⟩,⟨⟨Z990,(R Z6830 u89 89),Z990,Z990⟩,⟨Z2004,(R Z7801 u105 105),Z2004,Z2004⟩,Z3234,Z5557⟩,⟨⟨(R Z1199 u119 119),Z7072,(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2306,Z3524,Z5815⟩⟩,⟨⟨⟨Z308,Z6316,Z308,Z308⟩,⟨(R u32 Z1582 32),(R Z7469 u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2734,Z3858⟩,⟨⟨(R u69 Z653 69),(R Z6575 u105 105),(R u69 Z653 69),(R u69 Z653 69)⟩,⟨Z1857,(R Z7699 u89 89),Z1857,Z1857⟩,(R Z3048 u121 121),Z5399⟩,⟨⟨Z1023,(R Z6867 u105 105),Z1023,Z1023⟩,⟨(R u112 Z2065 112),Z7836,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3333,Z5624⟩,⟨⟨(R u9 Z1257 9),(R Z7118 u89 89),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u48 Z2352 48),Z3632,Z5852⟩⟩,⟨⟨⟨Z356,Z6364,Z356,Z356⟩,⟨(R u96 Z1649 96),(R Z7516 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z3880⟩,⟨⟨(R u75 Z762 75),Z6664,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7720 u89 89),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z3105,Z5455⟩,⟨⟨(R u21 Z1100 21),Z6954,(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2153,Z3394,Z5731⟩,⟨⟨(R Z1355 u89 89),Z7136,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2410 48),Z3677,Z5956⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5992,Z159,Z159⟩,⟨(R u75 Z1394 75),(R Z7153 u105 105),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u112 Z2436 112),Z3713⟩,⟨⟨Z378,(R Z6373 u105 105),Z378,Z378⟩,⟨(R u96 Z1654 96),Z7522,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2866,Z4848⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6688,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1930,(R Z7726 u89 89),Z1930,Z1930⟩,Z3112,Z5473⟩,⟨⟨(R u21 Z1105 21),(R Z6982 u89 89),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u74 Z2182 74),Z3436,Z5757⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z6064,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u96 Z1456 96),(R Z7416 u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2483 112),Z3774⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z6432,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1770,(R Z7578 u89 89),Z1770,Z1770⟩,Z2953,Z5137⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6784,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1977,Z7762,Z1977,Z1977⟩,Z3176,Z5514⟩,⟨⟨(R u21 Z1160 21),Z7010,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2259 48),Z3500,Z5793⟩⟩,⟨⟨⟨(R u69 Z276 69),(R Z6144 u105 105),(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u32 Z1533 32),Z7447,(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2645,Z3830⟩,⟨⟨Z618,Z6540,Z618,Z618⟩,⟨Z1838,(R Z7617 u105 105),Z1838,Z1838⟩,Z3005,Z5336⟩,⟨⟨Z999,(R Z6836 u89 89),Z999,Z999⟩,⟨(R Z2028 u119 119),Z7816,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u48 (R u32 Z3283 32) 48),Z5569⟩,⟨⟨(R u32 Z1215 32),Z7077,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2314,Z3564,Z5831⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6328,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1606 96),Z7481,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2755 u50 50) u53 53),Z3863⟩,⟨⟨(R u74 Z702 74),(R Z6604 u105 105),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1868,(R Z7706 u89 89),Z1868,Z1868⟩,Z3060,Z5413⟩,⟨⟨Z1039,Z6932,Z1039,Z1039⟩,(R u9 Z2093 9),Z3352,Z5651⟩,⟨⟨(R u9 Z1270 9),(R Z7123 u89 89),(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u112 Z2375 112),Z3642,Z5865⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6008,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1418 32),Z7162,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2465 48),Z3756⟩,⟨⟨Z401,Z6384,Z401,Z401⟩,⟨Z1712,(R Z7532 u105 105),Z1712,Z1712⟩,(R u49 Z2901 49),Z4900⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6716,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1934,(R Z7734 u105 105),Z1934,Z1934⟩,Z3121,Z5478⟩,⟨⟨Z1140,(R Z6986 u89 89),Z1140,Z1140⟩,Z2200,Z3454,Z5765⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R Z6076 u105 105),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u21 Z1484 21),(R Z7434 u89 89),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u114 (R u113 Z2549 113) 114),Z3800⟩,⟨⟨(R u75 Z545 75),(R Z6504 u89 89),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7582 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2962,Z5192⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6790,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u55 Z1989 55),(R Z7776 u105 105),(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z3210,Z5541⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),(R Z7017 u105 105),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,(R u112 Z2274 112),Z3510,Z5803⟩⟩,⟨⟨⟨(R u69 Z283 69),Z6293,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u96 Z1557 96),Z7452,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z2649 u50 50) u51 51),Z3847⟩,⟨⟨(R u9 Z624 9),Z6548,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1844,(R Z7691 u89 89),Z1844,Z1844⟩,Z3018,Z5374⟩,⟨⟨Z1009,(R Z6841 u105 105),Z1009,Z1009⟩,⟨(R u48 Z2041 48),(R Z7822 u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5581⟩,⟨⟨(R u32 Z1221 32),(R Z7088 u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2342 u105 105),Z3595,Z5835⟩⟩,⟨⟨⟨Z336,Z6343,Z336,Z336⟩,⟨(R u32 Z1629 32),(R Z7490 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2784 u117 117),Z3869⟩,⟨⟨Z721,Z6624,Z721,Z721⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7711 u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z3075,Z5417⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z6940,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,(R u9 Z2102 9),Z3378,Z5692⟩,⟨⟨Z1316,Z7128,Z1316,Z1316⟩,(R u112 Z2387 112),Z3656,Z5870⟩⟩⟩,⟨⟨⟨⟨Z187,Z6028,Z187,Z187⟩,⟨(R u32 Z1426 32),Z7401,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2473 112),Z3762⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z6400,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7541,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u49 Z2908 49),Z4957⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6735,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1950,Z7743,Z1950,Z1950⟩,(R (R Z3152 u117 117) u121 121),Z5486⟩,⟨⟨(R Z1145 u85 85),(R Z6991 u89 89),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2223,Z3462,Z5779⟩⟩,⟨⟨⟨Z262,Z6096,Z262,Z262⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7438 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u114 (R u113 Z2553 113) 114),Z3817⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z6515 u89 89),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7587 u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R Z2971 u50 50),Z5284⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6807 u89 89),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u55 Z1993 55),(R Z7797 u105 105),(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R u55 Z3226 55),Z5549⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z7035,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,Z2295,Z3517,Z5812⟩⟩,⟨⟨⟨Z293,Z6309,Z293,Z293⟩,⟨(R u32 Z1575 32),Z7460,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u114 Z2670 114),Z3854⟩,⟨⟨(R u9 Z637 9),Z6568,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1848,(R Z7696 u89 89),Z1848,Z1848⟩,(R Z3025 u51 51),Z5389⟩,⟨⟨Z1017,(R Z6863 u105 105),Z1017,Z1017⟩,⟨(R u48 Z2050 48),(R Z7830 u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3326,Z5586⟩,⟨⟨(R u96 Z1236 96),Z7098,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2346 u105 105),Z3618,Z5847⟩⟩,⟨⟨⟨Z346,Z6361,Z346,Z346⟩,⟨(R u96 Z1644 96),(R Z7513 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u55 Z2807 55),Z3876⟩,⟨⟨(R Z747 u11 11),(R Z6644 u105 105),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1899,(R (R Z7716 u89 89) u105 105),Z1899,Z1899⟩,Z3099,Z5430⟩,⟨⟨Z1095,Z6950,Z1095,Z1095⟩,Z2141,Z3388,Z5727⟩,⟨⟨(R u74 Z1347 74),Z7132,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2407 48),Z3665,Z5930⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6048,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1444 96),Z7406,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2479 112),Z3767⟩,⟨⟨(R u74 Z498 74),Z6420,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u114 Z1752 114),(R Z7549 u105 105),(R u114 Z1752 114),(R u114 Z1752 114)⟩,Z2946,Z5055⟩,⟨⟨Z920,(R Z6741 u105 105),Z920,Z920⟩,⟨Z1973,(R Z7751 u105 105),Z1973,Z1973⟩,(R (R Z3157 u117 117) u121 121),Z5504⟩,⟨⟨(R u21 Z1149 21),Z7000,(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u48 Z2248 48),Z3491,Z5786⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z6120,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1523 32),(R Z7443 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u114 (R u113 Z2557 113) 114),Z3824⟩,⟨⟨(R Z591 u10 10),(R Z6532 u89 89),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1821,(R Z7612 u105 105),Z1821,Z1821⟩,(R u114 Z2992 114),Z5323⟩,⟨⟨Z992,(R Z6831 u89 89),Z992,Z992⟩,⟨Z2016,(R Z7802 u105 105),Z2016,Z2016⟩,(R Z3261 u119 119),Z5562⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z7073,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,Z2309,Z3525,Z5816⟩⟩,⟨⟨⟨Z309,Z6320,Z309,Z309⟩,⟨(R u96 Z1600 96),(R Z7471 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2748,Z3859⟩,⟨⟨Z671,Z6580,Z671,Z671⟩,⟨Z1860,(R Z7700 u89 89),Z1860,Z1860⟩,(R (R Z3049 u115 115) u121 121),Z5403⟩,⟨⟨Z1025,(R Z6890 u89 89),Z1025,Z1025⟩,(R u112 Z2074 112),Z3335,Z5628⟩,⟨⟨Z1258,(R Z7119 u89 89),Z1258,Z1258⟩,(R u48 Z2359 48),Z3633,Z5858⟩⟩,⟨⟨⟨Z357,Z6365,Z357,Z357⟩,⟨(R u96 Z1650 96),(R Z7517 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z3881⟩,⟨⟨Z774,Z6668,Z774,Z774⟩,⟨Z1924,(R Z7721 u89 89),Z1924,Z1924⟩,Z3106,Z5456⟩,⟨⟨(R u21 Z1101 21),(R Z6960 u89 89),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R Z2159 u10 10),Z3395,Z5746⟩,⟨⟨Z1360,(R Z7138 u105 105),Z1360,Z1360⟩,(R u112 Z2431 112),Z3703,Z5960⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5996,Z160,Z160⟩,⟨(R u75 Z1403 75),(R Z7155 u105 105),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u112 Z2437 112),Z3715⟩,⟨⟨Z379,(R Z6375 u105 105),Z379,Z379⟩,⟨(R u96 Z1656 96),Z7523,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z2890 u119 119),Z4867⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6704,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1931,(R Z7730 u89 89),Z1931,Z1931⟩,Z3115,Z5474⟩,⟨⟨Z1113,(R Z6983 u89 89),Z1113,Z1113⟩,(R Z2183 u105 105),Z3437,Z5759⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z6068,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u96 Z1458 96),Z7417,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2484 112),Z3793⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z6440,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7579 u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2956,Z5164⟩,⟨⟨Z936,(R Z6786 u105 105),Z936,Z936⟩,⟨Z1978,(R Z7769 u105 105),Z1978,Z1978⟩,Z3181,Z5518⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z7013,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,(R u48 Z2261 48),Z3501,Z5794⟩⟩,⟨⟨⟨(R u69 Z277 69),Z6148,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u32 Z1534 32),Z7448,(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2646,Z3831⟩,⟨⟨(R u9 Z619 9),(R Z6541 u105 105),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1839,(R Z7688 u89 89),Z1839,Z1839⟩,Z3006,Z5337⟩,⟨⟨Z1002,(R Z6837 u89 89),Z1002,Z1002⟩,⟨(R u48 Z2032 48),(R Z7818 u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5570⟩,⟨⟨(R u32 Z1216 32),Z7082,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2315,Z3566,Z5832⟩⟩,⟨⟨⟨(R u69 Z328 69),Z6332,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u96 Z1607 96),Z7482,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2756 u50 50) u53 53),Z3864⟩,⟨⟨(R u74 Z703 74),Z6608,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1870,(R Z7707 u89 89),Z1870,Z1870⟩,Z3061,Z5414⟩,⟨⟨Z1040,(R Z6935 u89 89),Z1040,Z1040⟩,Z2095,Z3357,Z5652⟩,⟨⟨(R u9 Z1273 9),(R Z7125 u89 89),(R u9 Z1273 9),(R u9 Z1273 9)⟩,(R u112 Z2377 112),Z3644,Z5867⟩⟩⟩,⟨⟨⟨⟨Z184,Z6012,Z184,Z184⟩,⟨(R u32 Z1420 32),Z7171,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2467 48),Z3759⟩,⟨⟨Z403,Z6392,Z403,Z403⟩,⟨Z1723,Z7533,Z1723,Z1723⟩,(R u49 Z2902 49),Z4901⟩,⟨⟨Z883,(R Z6720 u89 89),Z883,Z883⟩,⟨Z1936,Z7735,Z1936,Z1936⟩,Z3124,Z5479⟩,⟨⟨(R Z1142 u85 85),(R Z6987 u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2201,Z3455,Z5766⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),Z6080,(R (R u69 Z244 69) u85 85),(R (R u69 Z244 69) u85 85)⟩,⟨(R u21 Z1486 21),(R Z7435 u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u114 (R u113 Z2550 113) 114),Z3810⟩,⟨⟨(R u75 Z548 75),(R (R Z6508 u89 89) u105 105),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1796,(R Z7583 u89 89),Z1796,Z1796⟩,Z2965,Z5213⟩,⟨⟨Z967,(R Z6795 u89 89),Z967,Z967⟩,⟨Z1990,(R Z7777 u105 105),Z1990,Z1990⟩,Z3211,Z5543⟩,⟨⟨(R u55 Z1167 55),(R Z7019 u105 105),(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R u112 Z2279 112),Z3512,Z5805⟩⟩,⟨⟨⟨Z287,(R Z6305 u89 89),Z287,Z287⟩,⟨(R u96 Z1558 96),(R Z7454 u105 105),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2650 u50 50) u51 51),Z3848⟩,⟨⟨(R u9 Z630 9),Z6552,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1845,(R Z7692 u89 89),Z1845,Z1845⟩,(R Z3020 u51 51),Z5381⟩,⟨⟨Z1014,(R Z6849 u105 105),Z1014,Z1014⟩,⟨(R u48 Z2044 48),(R Z7824 u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5582⟩,⟨⟨(R u96 Z1229 96),Z7089,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z2343 u105 105),Z3613,Z5836⟩⟩,⟨⟨⟨(R u69 Z340 69),Z6348,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u32 Z1636 32),Z7491,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u55 Z2795 55),Z3870⟩,⟨⟨Z738,Z6628,Z738,Z738⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7712 u89 89) u105 105),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3077,Z5422⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z6941,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,(R Z2104 u33 33),Z3380,Z5704⟩,⟨⟨(R Z1328 u10 10),Z7129,(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R u48 Z2403 48),Z3658,Z5871⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6032,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1431 32),Z7402,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2474 112),Z3763⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R Z6407 u89 89),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7543,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u49 Z2910 49),Z5001⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6737 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1960,Z7747,Z1960,Z1960⟩,(R (R Z3153 u117 117) u121 121),Z5487⟩,⟨⟨(R Z1146 u85 85),Z6993,(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u75 Z2224 75),Z3467,Z5783⟩⟩,⟨⟨⟨Z263,Z6100,Z263,Z263⟩,⟨(R Z1516 u85 85),(R Z7439 u89 89),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u114 (R u113 Z2554 113) 114),Z3820⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z6516 u89 89),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1818,(R Z7590 u105 105),Z1818,Z1818⟩,(R u114 Z2986 114),Z5309⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6811 u105 105),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u55 Z1994 55),(R Z7798 u105 105),(R u55 Z1994 55),(R u55 Z1994 55)⟩,(R u55 Z3228 55),Z5550⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z7068,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,Z2300,Z3519,Z5813⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6311,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1577 32),(R Z7461 u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2674,Z3855⟩,⟨⟨(R u69 Z646 69),Z6572,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨Z1853,(R Z7697 u89 89),Z1853,Z1853⟩,Z3035,Z5393⟩,⟨⟨Z1018,(R Z6864 u105 105),Z1018,Z1018⟩,⟨(R u112 Z2061 112),(R Z7831 u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3328,Z5597⟩,⟨⟨(R u96 Z1244 96),(R Z7100 u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2347 u105 105),Z3619,Z5848⟩⟩,⟨⟨⟨Z353,Z6362,Z353,Z353⟩,⟨(R u96 Z1645 96),(R Z7514 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u55 (R (R Z2808 u51 51) u53 53) 55),Z3878⟩,⟨⟨(R Z749 u11 11),(R Z6652 u105 105),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u69 Z1901 69),(R (R Z7717 u89 89) u105 105),(R u69 Z1901 69),(R u69 Z1901 69)⟩,Z3101,Z5434⟩,⟨⟨(R u21 Z1096 21),(R Z6952 u105 105),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2144,Z3390,Z5728⟩,⟨⟨(R u74 Z1350 74),Z7134,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u48 Z2408 48),Z3668,Z5934⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),(R Z6057 u89 89),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1445 96),Z7409,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2480 112),Z3769⟩,⟨⟨(R u74 Z501 74),(R Z6421 u105 105),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u114 Z1755 114),(R Z7550 u105 105),(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2947,Z5056⟩,⟨⟨(R u114 Z922 114),Z6742,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1974,(R Z7752 u105 105),Z1974,Z1974⟩,Z3158,Z5505⟩,⟨⟨(R u21 Z1151 21),Z7001,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u48 Z2253 48),Z3495,Z5787⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6130,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1530 32),Z7444,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u114 (R u113 Z2558 113) 114),Z3825⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z6533,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨Z1822,(R Z7613 u105 105),Z1822,Z1822⟩,(R Z2995 u121 121),Z5330⟩,⟨⟨Z993,(R (R Z6832 u89 89) u105 105),Z993,Z993⟩,⟨(R Z2024 u119 119),Z7803,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3264,Z5563⟩,⟨⟨(R u32 Z1203 32),Z7074,(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2311,Z3528,Z5819⟩⟩,⟨⟨⟨Z310,(R Z6321 u105 105),Z310,Z310⟩,⟨(R u96 Z1603 96),(R Z7472 u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2749,Z3860⟩,⟨⟨(R Z694 u10 10),Z6584,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1865,(R Z7702 u89 89),Z1865,Z1865⟩,(R (R Z3051 u115 115) u121 121),Z5408⟩,⟨⟨Z1035,Z6891,Z1035,Z1035⟩,Z2086,Z3337,Z5647⟩,⟨⟨(R u9 Z1260 9),(R Z7120 u89 89),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u48 Z2360 48),Z3635,Z5859⟩⟩,⟨⟨⟨Z359,Z6367,Z359,Z359⟩,⟨(R u96 Z1651 96),(R Z7519 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u55 Z2841 55),Z4767⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6672,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1925,(R Z7722 u89 89),Z1925,Z1925⟩,Z3108,Z5459⟩,⟨⟨(R u21 Z1102 21),Z6961,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2162 u10 10),Z3397,Z5749⟩,⟨⟨Z1369,Z7139,Z1369,Z1369⟩,(R u112 Z2432 112),Z3704,Z5972⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22690 ok22690)
