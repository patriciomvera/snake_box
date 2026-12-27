import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s29416 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 6198817661073102192664) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 1157533965415399438) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300615) (lf 1125977980355821582) (lf 114912858300615) (lf 114912858300615)) (lf 69827109511283)) (node (node (lf 1215997190170869775) (lf 8855364989270316662824) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1499191) (lf 11141390374) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 137447141097494) (lf 134704738771093) (lf 134704738771093)) (lf 1153061708849987774)) (node (node (lf 5838921751) (lf 8855364995867386429492) (lf 5838921751) (lf 5838921751)) (node (lf 4228341791) (lf 1157562557281550418) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855819) (lf 115459861659686) (lf 138003407855819) (lf 138003407855819)) (lf 3506473)) (node (node (lf 270367) (lf 9372026973210245202010) (lf 270367) (lf 270367)) (node (lf 57729259986953) (lf 7231862344203410636812) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908933) (lf 135256305746036) (lf 1908933) (lf 1908933)) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 8855211860285916020764) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288719403) (lf 945844442366623764) (lf 3288719403) (lf 3288719403)) (node (lf 5436465169) (lf 9224317870850037137422) (lf 5436465169) (lf 5436465169)) (lf 139654554370230)) (node (node (lf 7600842271574581174410) (lf 7600896322462261133356) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8120639543) (lf 141300800765994) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038389123694614) (lf 8560036932408750424090) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3449251)) (node (node (lf 32437673631771) (lf 8855419042361449857082) (lf 32437673631771) (lf 32437673631771)) (node (lf 499761) (lf 81372987424776) (lf 499761) (lf 499761)) (node (lf 8389369885) (lf 13153894442) (lf 8389369885) (lf 8389369885)) (lf 3350935)) (node (node (lf 12148121765) (lf 1157516372826439688) (lf 12148121765) (lf 12148121765)) (node (lf 8560262142083443769540) (lf 107761535320076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1117024664621220008) (lf 3342703))) (node (node (node (lf 10403029131) (lf 7379481342685233922078) (lf 10403029131) (lf 10403029131)) (node (lf 3288719377) (lf 141300800765974) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 107762072190996) (lf 1728595) (lf 1728595)) (lf 69827377979451)) (node (node (lf 7674638256168252850312) (lf 9150666019036560490540) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33539064422427) (lf 14093918290) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901705) (lf 7748515301152875118618) (lf 8120901705) (lf 8120901705)) (lf 3326223)) (node (node (lf 981886983952621706) (lf 9372062992111659581512) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105505) (lf 945830694041763848) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 1044946171204288554) (lf 14967070935) (lf 14967070935)) (lf 3342663)) (node (node (lf 31338833174565) (lf 1157562552315494408) (lf 31338833174565) (lf 31338833174565)) (node (lf 981897982156300426) (lf 9224470992137856385036) (lf 981897982156300426) (lf 981897982156300426)) (lf 201219084238894) (lf 3244411))) (node (node (node (lf 112710479093899) (lf 8855211866882985787432) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 141298250367012) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 945846087204503574) (lf 64327403610181) (lf 64327403610181)) (lf 138555311210682)) (node (node (lf 99516339658901) (lf 9298059828740921819182) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074925) (lf 1157560357318737988) (lf 4094074925) (lf 4094074925)) (node (lf 50033349713947) (lf 134151425392676) (lf 50033349713947) (lf 50033349713947)) (lf 3359007)) (node (node (lf 1302559) (lf 8855392031758801862734) (lf 1302559) (lf 1302559)) (node (lf 179225630408775) (lf 639588115719241740) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827033) (lf 127556637229126) (lf 1827033) (lf 1827033)) (lf 3539287)) (node (node (lf 101716168319113) (lf 1157562552583929868) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724033677) (lf 6125057700878335901710) (lf 114912724033677) (lf 114912724033677)) (lf 66528306159701) (lf 7526983229984559317008)))) (node (node (node (node (lf 13355786375) (lf 7527046284777389129752) (lf 13355786375) (lf 13355786375)) (node (lf 3288702989) (lf 1157552657113350158) (lf 3288702989) (lf 3288702989)) (node (lf 113813078204559) (lf 115458251046926) (lf 113813078204559) (lf 113813078204559)) (lf 69826975260759)) (node (node (lf 87420906365063) (lf 9150666016837537234984) (lf 87420906365063) (lf 87420906365063)) (node (lf 65425170161703) (lf 1157533967026012198) (lf 65425170161703) (lf 65425170161703)) (node (lf 8117540287063797563540) (lf 14093533206) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1056889)) (node (node (lf 84628054252200188107210772) (lf 9372080995515052818484) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341871) (lf 1157560360539963508) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675210) (lf 137450094542886) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244331)) (node (node (lf 1319071) (lf 9372081032898448162936) (lf 1319071) (lf 1319071)) (node (lf 99135754527527676485877768) (lf 747674506776330252) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1613989) (lf 9224281871739832057924) (lf 1613989) (lf 1613989)) (lf 3228009))) (node (node (node (lf 110511187370119) (lf 9371783744745506291740) (lf 110511187370119) (lf 110511187370119)) (node (lf 4228243499) (lf 1157560354097512468) (lf 4228243499) (lf 4228243499)) (node (lf 7583965257) (lf 945837291111366676) (lf 7583965257) (lf 7583965257)) (lf 66528306077785)) (node (node (lf 9346855575561) (lf 7527172396562072010796) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639513) (lf 141303753916458) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 1044919782924959770) (lf 122609976631495) (lf 122609976631495)) (lf 3383707)) (node (node (lf 50031738724379) (lf 9372026955618059157562) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 6125012661583527231496) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 15570108458) (lf 14832853149) (lf 14832853149)) (lf 3473729)) (node (node (lf 161631296618535) (lf 9127862280) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560262142083443769480) (lf 127552744914956) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8389238829) (lf 3211639))) (node (node (node (lf 13624369291) (lf 9371765731446508404766) (lf 13624369291) (lf 13624369291)) (node (lf 7583703081) (lf 141303753916438) (lf 7583703081) (lf 7583703081)) (node (lf 7718232147) (lf 127553281785876) (lf 7718232147) (lf 7718232147)) (lf 69827243696219)) (node (node (lf 679957) (lf 7600869301964008489006) (lf 679957) (lf 679957)) (node (lf 138001394393243) (lf 17248878696) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 9003056027753991962650) (lf 16711885015) (lf 16711885015)) (lf 3490065)) (node (node (lf 85837127663781805736280076) (lf 9150512914241415659596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459212463857270853) (lf 108860778528776) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038159) (lf 1099005860212703274) (lf 14967038159) (lf 14967038159)) (lf 3162443)) (node (node (lf 57727112224777) (lf 738667307118895116) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 7305577264003856629774) (lf 1679437) (lf 1679437)) (lf 140753663492304) (lf 3391869))) (node (node (node (lf 112711552868493) (lf 9150368779262130241576) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716799950966136852) (lf 1157536165915082788) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102762974726248130400632852) (lf 891803990382395414) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389566525)) (node (node (lf 98966516727957) (lf 9298086850338686091310) (lf 98966516727957) (lf 98966516727957)) (node (lf 8389107757) (lf 1044943976006484038) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961242) (lf 7748515306650433257508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195173)) (node (node (lf 34636696838159) (lf 9372026966613175435342) (lf 34636696838159) (lf 34636696838159)) (node (lf 113812943986823) (lf 666609713483513868) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810649) (lf 115462277578826) (lf 1810649) (lf 1810649)) (lf 3318163)) (node (node (lf 8560081976655523119240) (lf 1157509776159227918) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 990906280989769868) (lf 7305649321597894688782) (lf 990906280989769868) (lf 990906280989769868)) (lf 68727597867093) (lf 6715398548333900709904)))) (node (node (node (node (lf 891803995215036551) (lf 9372026936926361485336) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 103915460010125) (lf 738671705165406228) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 137448483930126) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13798705064518622036022)) (node (node (lf 113811198697611) (lf 9372062974519473537064) (lf 113811198697611) (lf 113811198697611)) (node (lf 135802505322663) (lf 1157552658723962918) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254355) (lf 16778215446) (lf 65426915254355) (lf 65426915254355)) (lf 2105593)) (node (node (lf 119307280490633) (lf 9371909859828724056118) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819325087) (lf 6124949611188743929864) (lf 12819325087) (lf 12819325087)) (node (lf 9224362949183415074970) (lf 7453376409769309945894) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375413)) (node (node (lf 1351717) (lf 1157502079175065608) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 9002758782482003574796) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 9224317901636362715206) (lf 66528037642281) (lf 66528037642281)) (lf 3244397))) (node (node (node (lf 110512261177481) (lf 9372080982320913285148) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015105872015) (lf 10804871190) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 747678904822841364) (lf 14027448521) (lf 14027448521)) (lf 113643749955257345633878072)) (node (node (lf 82209907429036952849055752) (lf 8855355984270085161004) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622839) (lf 13288128545) (lf 16711622839) (lf 16711622839)) (node (lf 999917878962176198) (lf 108861986488346) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326217)) (node (node (lf 6107389979) (lf 8855365006862502707272) (lf 6107389979) (lf 6107389979)) (node (lf 1548465) (lf 747672307753074696) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 909834881834975274) (lf 14832738461) (lf 14832738461)) (lf 3195205)) (node (node (lf 96218610196615) (lf 891801246032773128) (lf 96218610196615) (lf 96218610196615)) (node (lf 1486237360290627659) (lf 7748515293456293724172) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 200119438377004) (lf 3408249))) (node (node (node (lf 42333143965709) (lf 9371783745845017919518) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 10805788698) (lf 16174686383) (lf 16174686383)) (node (lf 119861130461395) (lf 7748542319452104507412) (lf 119861130461395) (lf 119861130461395)) (lf 13946306041455445950554)) (node (node (lf 1220629) (lf 7600896323561772761134) (lf 1220629) (lf 1220629)) (node (lf 1126004373065261210) (lf 17249026170) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 7305658340891777351716) (lf 14564368537) (lf 14564368537)) (lf 3424537)) (node (node (lf 121506572230805) (lf 9298122895628379537484) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111747322053) (lf 134149546344456) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 111063828348996) (lf 14966972575) (lf 14966972575)) (lf 3342667)) (node (node (lf 97318121824421) (lf 9395511308) (lf 97318121824421) (lf 97318121824421)) (node (lf 6241755211) (lf 78068144324622) (lf 6241755211) (lf 6241755211)) (lf 7986913395) (lf 3359103))) (node (node (node (lf 918828891648401546) (lf 8855274917277769089064) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915996881045) (lf 1098968477689872420) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530389) (lf 1125991174495322134) (lf 119311307530389) (lf 119311307530389)) (lf 8523833463)) (node (node (lf 2080579607) (lf 9298239972726016966702) (lf 2080579607) (lf 2080579607)) (node (lf 12685107357) (lf 1157540566511796298) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 9003056033251550101540) (lf 138003542139083) (lf 138003542139083)) (lf 3162407)) (node (node (lf 86441664369572614550798350) (lf 9372026969911710318676) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 113263121064070) (lf 9395421196) (lf 113263121064070) (lf 113263121064070)) (node (lf 1777873) (lf 137452510462026) (lf 1777873) (lf 1777873)) (lf 3473761)) (node (node (lf 1342104577880981547) (lf 1157516373229092878) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 44535523139655) (lf 7231871352502177021966) (lf 44535523139655) (lf 44535523139655)) (lf 13724936103172250681396) (lf 7600878292670588829712)))) (node (node (node (node (lf 40134926016521) (lf 7526983236581629083676) (lf 40134926016521) (lf 40134926016521)) (node (lf 103365905588364) (lf 10805739540) (lf 103365905588364) (lf 103365905588364)) (node (lf 999912930287337614) (lf 8560199055398266290190) (lf 999912930287337614) (lf 999912930287337614)) (lf 139654621749462)) (node (node (lf 113811198828687) (lf 9371729710346070769708) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974287311014) (lf 141300398063658) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426781003799) (lf 1044946171204288534) (lf 65426781003799) (lf 65426781003799)) (lf 3252619)) (node (node (lf 972878685320454280) (lf 8855337977568157040698) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325175) (lf 9002641686692668473352) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 9076689888258703278118) (lf 6241820749) (lf 6241820749)) (lf 3522871)) (node (node (lf 160532187676709) (lf 88519813021704) (lf 160532187676709) (lf 160532187676709)) (node (lf 119310502125705) (lf 909804095509184524) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098088) (lf 9076897073632771997770) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3244399))) (node (node (node (lf 900812294115631238) (lf 9297933719155262193694) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 104465417232526) (lf 1056790) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948557) (lf 9932455956) (lf 16174948557) (lf 16174948557)) (lf 9445854496202495295672)) (node (node (lf 97316510998665) (lf 8855364991469339918380) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416524441) (lf 13557047370) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 134150754304026) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 837756402579759242) (lf 8855419050058031251528) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1515681) (lf 9002758780282980319240) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 1126007667169984554) (lf 8523604055) (lf 8523604055)) (lf 3162439)) (node (node (lf 100066833784966) (lf 1044923633363648520) (lf 100066833784966) (lf 100066833784966)) (node (lf 120410416455883) (lf 7748542315054057996300) (lf 120410416455883) (lf 120410416455883)) (lf 8523472943) (lf 3506553))) (node (node (node (lf 1207006484530069517) (lf 9298239963929923944478) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879653521) (lf 1157559254988521498) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 1125984577425457174) (lf 1744981) (lf 1744981)) (lf 139654890217690)) (node (node (lf 29139004497941) (lf 9371783754641110941742) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124085) (lf 1157540566109143108) (lf 4094124085) (lf 4094124085)) (node (lf 51133398278219) (lf 108862657576996) (lf 51133398278219) (lf 51133398278219)) (lf 3440925)) (node (node (lf 8117288054694580748428) (lf 9372026965513663807564) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 116561924391109) (lf 7453376393276635529224) (lf 116561924391109) (lf 116561924391109)) (node (lf 729169) (lf 135253084520516) (lf 729169) (lf 729169)) (lf 3424597)) (node (node (lf 128104984289447) (lf 1157532865769537548) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724082829) (lf 909805195020648462) (lf 114912724082829) (lf 114912724082829)) (lf 7986896979) (lf 5829873768000938803216))) (node (node (node (lf 25840603766799) (lf 9371846801737359360040) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675520925844) (lf 1157562554194542628) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704470319301) (lf 111055640805398) (lf 134704470319301) (lf 134704470319301)) (lf 115457138711704186634616894)) (node (node (lf 47830836387863) (lf 9371765743541136310324) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091061) (lf 1157560357721391178) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066907) (lf 945847186716180518) (lf 122610245066907) (lf 122610245066907)) (lf 3309863)) (node (node (lf 855771900802187406) (lf 9372026971011221946454) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 44535120453701) (lf 84671790792716) (lf 44535120453701) (lf 44535120453701)) (node (lf 1712289) (lf 137453047332946) (lf 1712289) (lf 1712289)) (lf 3162467)) (node (node (lf 1417261) (lf 17248141326) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 9002758783581515202574) (lf 6375989323) (lf 6375989323)) (lf 16980549845) (lf 9372026932528314974224))))) (node (node (node (node (node (lf 1130630) (lf 6715371531134182948888) (lf 1130630) (lf 1130630)) (node (lf 3020251173) (lf 909815644944941070) (lf 3020251173) (lf 3020251173)) (node (lf 114912858300559) (lf 107761669537806) (lf 114912858300559) (lf 114912858300559)) (lf 69827109511255)) (node (node (lf 1216014783430656015) (lf 9150512894450206359592) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 31339772698647) (lf 11141128230) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 13153894422) (lf 121510330671253) (lf 121510330671253)) (lf 2105473)) (node (node (lf 47832447049751) (lf 8855392017465150701620) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 1157559260223012968) (lf 4228309039) (lf 4228309039)) (node (lf 120410684874907) (lf 127554489745446) (lf 120410684874907) (lf 120410684874907)) (lf 3522857)) (node (node (lf 270365) (lf 9298276037806919712880) (lf 270365) (lf 270365)) (node (lf 57729259970569) (lf 7305649320498383061004) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908901) (lf 137455329034356) (lf 1908901) (lf 1908901)) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 9371720694350722990108) (lf 92918464454791) (lf 92918464454791)) (node (lf 34637770743847) (lf 1157540562887917588) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436448841) (lf 9076842997451894620174) (lf 5436448841) (lf 5436448841)) (lf 66528440393833)) (node (node (lf 7600842271574581174406) (lf 8855274919476792344620) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825639465) (lf 141301337702442) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 9076545766473557393434) (lf 119311441748167) (lf 119311441748167)) (lf 3482023)) (node (node (lf 50029859676187) (lf 9371927876426256826426) (lf 50029859676187) (lf 50029859676187)) (node (lf 96718788214909369626001440) (lf 747672307484508168) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 13288128554) (lf 14832853205) (lf 14832853205)) (lf 3375425)) (node (node (lf 98967590600869) (lf 141296371318792) (lf 98967590600869) (lf 98967590600869)) (node (lf 7969930299079227113608) (lf 108861046964236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8389533773) (lf 3482023))) (node (node (node (lf 13624254603) (lf 7600842271570151194654) (lf 13624254603) (lf 13624254603)) (node (lf 3288703017) (lf 115459526115350) (lf 3288703017) (lf 3288703017)) (node (lf 6107603027) (lf 108861583835156) (lf 6107603027) (lf 6107603027)) (lf 68727732068443)) (node (node (lf 7674638256168252833928) (lf 9298239971626505338924) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638576050203) (lf 17248698450) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901657) (lf 9076680874462378754074) (lf 8120901657) (lf 8120901657)) (lf 3408145)) (node (node (lf 1286173) (lf 9372081006510169096264) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 1044909887320309768) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 1098989367538040874) (lf 14967070927) (lf 14967070927)) (lf 3457353)) (node (node (lf 22542605918217) (lf 1157503178955145228) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263389532298) (lf 6124985643284297842702) (lf 113263389532298) (lf 113263389532298)) (lf 925801) (lf 3277179))) (node (node (node (lf 112711552835723) (lf 9297933724652820332584) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325524299813) (lf 882795697723179044) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327672045637) (lf 1044925280483049494) (lf 64327672045637) (lf 64327672045637)) (lf 139654822838458)) (node (node (lf 117108525703317) (lf 9371846805035894243374) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074909) (lf 1157562556342026308) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 135250937036836) (lf 67626072694811) (lf 67626072694811)) (lf 3490079)) (node (node (lf 17044242358287) (lf 8855419053356566134862) (lf 17044242358287) (lf 17044242358287)) (node (lf 179226167279687) (lf 78074720927756) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827025) (lf 134153707094086) (lf 1827025) (lf 1827025)) (lf 3359067)) (node (node (lf 128104447385737) (lf 1157506477624295438) (lf 128104447385737) (lf 128104447385737)) (node (lf 990906280989769924) (lf 738668407033200654) (lf 990906280989769924) (lf 990906280989769924)) (lf 68727329415253) (lf 6420241635954756255760)))) (node (node (node (node (lf 11208351879) (lf 7600842268271616311320) (lf 11208351879) (lf 11208351879)) (node (lf 4094009381) (lf 1157559254183215118) (lf 4094009381) (lf 4094009381)) (node (lf 122609439694991) (lf 127552879132686) (lf 122609439694991) (lf 122609439694991)) (lf 69826975031351)) (node (node (lf 96216999387271) (lf 9298239969427482083368) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424633159703) (lf 909818394999078950) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 15570108438) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1056881)) (node (node (lf 84628054252200188107210760) (lf 9371846809433940754486) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 1157562559563251828) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 7305793449980110340134) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260715)) (node (node (lf 1319069) (lf 17247322145) (lf 1319069) (lf 1319069)) (node (lf 99135754527527676485861384) (lf 91268860657676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 134155989450916) (lf 9002956971651933814852) (lf 134155989450916) (lf 134155989450916)) (lf 3309929))) (node (node (node (lf 110512261111943) (lf 7822338307344378200092) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154468879) (lf 141297579147286) (lf 3154468879) (lf 3154468879)) (node (lf 5436416017) (lf 84672327663636) (lf 5436416017) (lf 5436416017)) (lf 66528306077753)) (node (node (lf 82208726765350394861289480) (lf 8855337969871575646252) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639157) (lf 141304022384682) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068499) (lf 1098962979258712090) (lf 135804653068499) (lf 135804653068499)) (lf 3178761)) (node (node (lf 3959676955) (lf 9372080998813587701818) (lf 3959676955) (lf 3959676955)) (node (lf 1564833) (lf 84671522357256) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 16375513130) (lf 14832804045) (lf 14832804045)) (lf 3522881)) (node (node (lf 161631833489447) (lf 17248092168) (lf 161631833489447) (lf 161631833489447)) (node (lf 8560262142083443753096) (lf 134149814779916) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 200119438671948) (lf 3252619))) (node (node (node (lf 909811796654784651) (lf 8043618172535514284062) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 7583703057) (lf 738675003700289562) (lf 7583703057) (lf 7583703057)) (node (lf 7718264915) (lf 134150351650836) (lf 7718264915) (lf 7718264915)) (lf 69827243696187)) (node (node (lf 221207) (lf 7600878309163263246382) (lf 221207) (lf 221207)) (node (lf 138001528610971) (lf 16375881844) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 9076897047244492931098) (lf 14564384921) (lf 14564384921)) (lf 3522833)) (node (node (lf 85837127663781805736230924) (lf 9298086866831360507980) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 178125984563269) (lf 111059801817096) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587351) (lf 1126027458379579434) (lf 17114587351) (lf 17114587351)) (lf 3195211)) (node (node (lf 57728185999369) (lf 738678858970333196) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436448843) (lf 7453151216593801478158) (lf 5436448843) (lf 5436448843)) (lf 140753663492272) (lf 3416479))) (node (node (node (lf 112711552966797) (lf 7896026211044618059816) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 1044925280483049505) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 945847186716147734) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 114852675792889672658288700)) (node (node (lf 116558702772373) (lf 9371873826633658515502) (lf 116558702772373) (lf 116558702772373)) (node (lf 8389107741) (lf 1157552660871446598) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 7453376408669798318116) (lf 121510733439179) (lf 121510733439179)) (lf 3227941)) (node (node (lf 52228882882575) (lf 9298276019115222040654) (lf 52228882882575) (lf 52228882882575)) (node (lf 118210990497927) (lf 81373255860236) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810641) (lf 127556905664586) (lf 1810641) (lf 1810641)) (lf 3375457)) (node (node (lf 8560118005452542083208) (lf 738678859104550926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 990904631520952460) (lf 7453223274187839537166) (lf 990904631520952460) (lf 990904631520952460)) (lf 68727597867061) (lf 7379481334988652527632)))) (node (node (node (node (lf 1122313) (lf 9372080980121890029592) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 747686058761961492) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 936862535504150670) (lf 7305793436785970806798) (lf 936862535504150670) (lf 936862535504150670)) (lf 13798732086116386258998)) (node (node (lf 96217938911367) (lf 9372080988917983051816) (lf 96217938911367) (lf 96217938911367)) (node (lf 104465954168998) (lf 1157559255793827878) (lf 104465954168998) (lf 104465954168998)) (node (lf 65427317907539) (lf 909834881834975254) (lf 65427317907539) (lf 65427317907539)) (lf 2105585)) (node (node (lf 119309428007061) (lf 9372026953419035902006) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114325179) (lf 76974940848136) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 7748524314949199642662) (lf 6241869901) (lf 6241869901)) (lf 3391797)) (node (node (lf 29140078370853) (lf 725157614459142152) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 9395585036) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 9002956974950468698186) (lf 62129453998121) (lf 62129453998121)) (lf 3309933))) (node (node (node (lf 110512261243017) (lf 6715371534432717832222) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780697969049742) (lf 17247322134) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948559) (lf 91269397528596) (lf 16174948559) (lf 16174948559)) (lf 136905775554793)) (node (node (lf 79724190736521) (lf 9150503889449974857772) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622761) (lf 13288874054) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101266) (lf 111061009776666) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3178765)) (node (node (lf 120407194837147) (lf 9150512912042392404040) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548449) (lf 91268592222216) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 945863679390810154) (lf 6376087631) (lf 6376087631)) (lf 3227973)) (node (node (lf 100617059360903) (lf 1157533965012746248) (lf 100617059360903) (lf 100617059360903)) (node (lf 181424653697099) (lf 8560172032700990390284) (lf 181424653697099) (lf 181424653697099)) (lf 8523751503) (lf 3424633))) (node (node (node (lf 42334217707533) (lf 7600959365160463040542) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 17248239642) (lf 11879686313) (lf 11879686313)) (node (lf 14363033811) (lf 10334978070) (lf 14363033811) (lf 14363033811)) (lf 13946297033705831219258)) (node (node (lf 3557007381) (lf 7896044228741662457902) (lf 3557007381) (lf 3557007381)) (node (lf 1126004373065261210) (lf 891820489163980868) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564270233) (lf 11006197796) (lf 14564270233) (lf 14564270233)) (lf 3473689)) (node (node (lf 121506572230797) (lf 8855419052257054507084) (lf 121506572230797) (lf 121506572230797)) (node (lf 13758963909) (lf 135249057988616) (lf 13758963909) (lf 13758963909)) (node (lf 17114587295) (lf 115461874925636) (lf 17114587295) (lf 17114587295)) (lf 3277139)) (node (node (lf 101716168335525) (lf 10805673996) (lf 101716168335525) (lf 101716168335525)) (node (lf 5167996941) (lf 9529638926) (lf 5167996941) (lf 5167996941)) (lf 8255348851) (lf 3383707))) (node (node (node (lf 918828892453707914) (lf 9150422822457658785832) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322458773) (lf 1157559255659610148) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785989) (lf 344086) (lf 121510330785989) (lf 121510330785989)) (lf 8523833439)) (node (node (lf 3691192343) (lf 9372026949020989390894) (lf 3691192343) (lf 3691192343)) (node (lf 16980091067) (lf 1157552661139882058) (lf 16980091067) (lf 16980091067)) (node (lf 121510733373595) (lf 11140415526) (lf 121510733373595) (lf 121510733373595)) (lf 3211559)) (node (node (lf 86441664369572614550765582) (lf 9372081013107238862932) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661167575174) (lf 891789696731103244) (lf 117661167575174) (lf 117661167575174)) (node (lf 2105561) (lf 127557442535506) (lf 2105561) (lf 2105561)) (lf 3490145)) (node (node (lf 163830319906859) (lf 88520215838734) (lf 163830319906859) (lf 163830319906859)) (node (lf 5436465227) (lf 7305658328797149446158) (lf 5436465227) (lf 5436465227)) (lf 13724918087124272185396) (lf 9371765723749927010320)))) (node (node (node (node (lf 40134926082057) (lf 8043492070646436053020) (lf 40134926082057) (lf 40134926082057)) (node (lf 103365704188044) (lf 9933168660) (lf 103365704188044) (lf 103365704188044)) (node (lf 1712209) (lf 9002920913168100835342) (lf 1712209) (lf 1712209)) (lf 139654621749430)) (node (node (lf 6420178585566483398790) (lf 7527082324569524437036) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135252682399910) (lf 108862456250410) (lf 135252682399910) (lf 135252682399910)) (node (lf 65426780905495) (lf 1098989367538040854) (lf 65426780905495) (lf 65426780905495)) (lf 3318163)) (node (node (lf 7969822190145161560200) (lf 8855355991966666555450) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819226783) (lf 78074452492296) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 8560235097389424853030) (lf 8389369941) (lf 8389369941)) (lf 3359035)) (node (node (lf 99517413531813) (lf 141296371154952) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147913) (lf 945832893065019404) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551554600) (lf 9224480033421971603530) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3260783))) (node (node (node (lf 900812294652502150) (lf 9371720695450234617886) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 855780697969049742) (lf 2105366) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432081) (lf 945837291111530516) (lf 14027432081) (lf 14027432081)) (lf 2056315)) (node (node (lf 114908697043081) (lf 9298086849239174463532) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622825) (lf 17248632906) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 135250265948186) (lf 8120901719) (lf 8120901719)) (lf 3211535)) (node (node (lf 981871590655615114) (lf 9298239987019668127816) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 2105529) (lf 9127149576) (lf 2105529) (lf 2105529)) (node (lf 6376054815) (lf 945864778902454314) (lf 6376054815) (lf 6376054815)) (lf 3211591)) (node (node (lf 100067236438150) (lf 1157552656710696968) (lf 100067236438150) (lf 100067236438150)) (node (lf 113813212455051) (lf 8560235083095773691916) (lf 113813212455051) (lf 113813212455051)) (lf 201219084517454) (lf 3539321))) (node (node (node (lf 1207006484530167821) (lf 9372026940224896368670) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686377) (lf 1157562553523453978) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 11006148630) (lf 64327135158341) (lf 64327135158341)) (lf 139654890217658)) (node (node (lf 46731190542357) (lf 7600959373956556062766) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124077) (lf 1044942876494856260) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978123) (lf 111061680865316) (lf 67626206978123) (lf 67626206978123)) (lf 3473693)) (node (node (lf 8117414157133615939732) (lf 9298276018015710412876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 8560199052099731406856) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 137452107808836) (lf 729121) (lf 729121)) (lf 3490133)) (node (node (lf 101716168335497) (lf 1157533965281181708) (lf 101716168335497) (lf 101716168335497)) (node (lf 121509793849541) (lf 945833992576483342) (lf 121509793849541) (lf 121509793849541)) (lf 8255332435) (lf 6346391609265000529936))) (node (node (node (lf 43432789811215) (lf 8855355982071061905448) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098979476296204436) (lf 91270269976614) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 117112149942421) (lf 115454224187414) (lf 117112149942421) (lf 117112149942421)) (lf 140204578889919)) (node (node (lf 47832447000599) (lf 8855274923874838855732) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 1157562556744679498) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356811) (lf 107763280150566) (lf 138003676356811) (lf 138003676356811)) (lf 3326247)) (node (node (lf 999903581619609754) (lf 9372081014206750490710) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 48933166964805) (lf 8559982881516640485388) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445732885817342951584) (lf 134155988795496) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195235)) (node (node (lf 26941055131685) (lf 882794047180668942) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214671) (lf 9529802766) (lf 5302214671) (lf 5302214671)) (lf 16443416757) (lf 9298275985030361579536))))) (node (node (node (node (node (lf 9597689991) (lf 7379454317788934766616) (lf 9597689991) (lf 9597689991)) (node (lf 4094009387) (lf 1157536164438687758) (lf 4094009387) (lf 4094009387)) (node (lf 114912858267791) (lf 108861181181966) (lf 114912858267791) (lf 114912858267791)) (lf 69827109511223)) (node (node (lf 1216014783430770703) (lf 8855392010868080934952) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 65424767508519) (lf 17248337958) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 13288128534) (lf 134704470204565) (lf 134704470204565)) (lf 1056895)) (node (node (lf 1253401) (lf 9150666023434607001652) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 1157560359734657128) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855771) (lf 134151559610406) (lf 138003407855771) (lf 138003407855771)) (lf 3162411)) (node (node (lf 270361) (lf 9372063014101892137072) (lf 270361) (lf 270361)) (node (lf 99135754527527676485877828) (lf 7748371178268217606156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2007237) (lf 137455463252086) (lf 2007237) (lf 2007237)) (lf 3178857))) (node (node (node (lf 110510650499207) (lf 9371765730346996776988) (lf 110510650499207) (lf 110510650499207)) (node (lf 25841409253391) (lf 1157552657516003348) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965261) (lf 693635708220522516) (lf 7583965261) (lf 7583965261)) (lf 66528440295513)) (node (node (lf 7600842271574514024582) (lf 9297996777246626889772) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639541) (lf 141302814277674) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 9224119719063502241818) (lf 135804250415315) (lf 135804250415315)) (lf 3514795)) (node (node (lf 3959660571) (lf 9150666026733141884986) (lf 3959660571) (lf 3959660571)) (node (lf 1564861) (lf 9126985736) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 13556596778) (lf 14832853197) (lf 14832853197)) (lf 3408193)) (node (node (lf 1368103) (lf 9127075848) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 111060070252556) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8389533741) (lf 3178869))) (node (node (node (lf 10403045515) (lf 8855220868584682405918) (lf 10403045515) (lf 10403045515)) (node (lf 3288702993) (lf 141302814277654) (lf 3288702993) (lf 3288702993)) (node (lf 7718215763) (lf 111060607123476) (lf 7718215763) (lf 7718215763)) (lf 68727732068411)) (node (node (lf 188437) (lf 9372026947921477763116) (lf 188437) (lf 188437)) (node (lf 67623924883483) (lf 15570108449) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384981) (lf 9224254827052323602458) (lf 14564384981) (lf 14564384981)) (lf 3440913)) (node (node (lf 15944730714125) (lf 7822347340931912024140) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1125974681820938248) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 1126010965704917034) (lf 17114587355) (lf 17114587355)) (lf 3490121)) (node (node (lf 57727112241189) (lf 1157506477490077708) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860459298954) (lf 666610812995141646) (lf 119860459298954) (lf 119860459298954)) (lf 925777) (lf 3342715))) (node (node (node (lf 95118293082253) (lf 7379481348182792060968) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987297813) (lf 1157532867380150308) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995510293) (lf 91262283989014) (lf 51132995510293) (lf 51132995510293)) (lf 2072701)) (node (node (lf 117110136316053) (lf 8855355985369596788782) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107765) (lf 909835987185123398) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 137449960325156) (lf 67626072629275) (lf 67626072629275)) (lf 3522847)) (node (node (lf 34636696870927) (lf 9150666037728258162766) (lf 34636696870927) (lf 34636696870927)) (node (lf 179226167328839) (lf 7305550241306580729868) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105567) (lf 135253218738246) (lf 2105567) (lf 2105567)) (lf 3490139)) (node (node (lf 6789194545579406164104) (lf 141296773808142) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8117504253868195217548) (lf 90169483231246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329415221) (lf 6862963493724590800912)))) (node (node (node (node (lf 13355835527) (lf 9371765728147973521432) (lf 13355835527) (lf 13355835527)) (node (lf 3020201997) (lf 1157560353694859278) (lf 3020201997) (lf 3020201997)) (node (lf 122609439662223) (lf 134149948997646) (lf 122609439662223) (lf 122609439662223)) (lf 13798732086666477846614)) (node (node (lf 113809185431687) (lf 9372026945722454507560) (lf 113809185431687) (lf 113809185431687)) (node (lf 11437512784544570728470) (lf 1157536166049300518) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 9003002018649834291348) (lf 16375513110) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105599)) (node (node (lf 84628054252200188107194376) (lf 9371864823832450269238) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 1157562559697469558) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 7748515307749944885286) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309867)) (node (node (lf 1319065) (lf 141302814277665) (lf 1319065) (lf 1319065)) (node (lf 114912455614661) (lf 7748380185467472363532) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 9224317900536851087428) (lf 1908841) (lf 1908841)) (lf 3342697))) (node (node (node (lf 92919001391241) (lf 9371927859933582409756) (lf 92919001391241) (lf 92919001391241)) (node (lf 3154436111) (lf 141298250317846) (lf 3154436111) (lf 3154436111)) (node (lf 7583965201) (lf 90169885884436) (lf 7583965201) (lf 7583965201)) (lf 113643749955258445950812216)) (node (node (lf 82209907429036952849072140) (lf 7600977387255553949740) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 13154656324) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 1125984577425588250) (lf 135804116164807) (lf 135804116164807)) (lf 3211529)) (node (node (lf 6107160603) (lf 8855355999663247949896) (lf 6107160603) (lf 6107160603)) (node (lf 2105535) (lf 90169080578056) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 16509747242) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 161631833538599) (lf 882794046778015752) (lf 161631833538599) (lf 161631833538599)) (node (lf 1663051) (lf 135249326424076) (lf 1663051) (lf 1663051)) (lf 200119438671916) (lf 3277175))) (node (node (node (lf 1155085) (lf 8855274911780210950174) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 1157515274522755098) (lf 11879702701) (lf 11879702701)) (node (lf 12470512453668972429395) (lf 135249863294996) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 69827243499579)) (node (node (lf 679959) (lf 7896026214343152943150) (lf 679959) (lf 679959)) (node (lf 104466222637210) (lf 17248977012) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368585) (lf 91270471270436) (lf 14564368585) (lf 14564368585)) (lf 3375385)) (node (node (lf 86322065875085) (lf 8855392030659290234956) (lf 86322065875085) (lf 86322065875085)) (node (lf 178126521434181) (lf 115457848393736) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967038111) (lf 1126034055449444394) (lf 14967038111) (lf 14967038111)) (lf 3244363)) (node (node (lf 89464347826477860678582280) (lf 1157515273583230988) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5167996997) (lf 738668406630432782) (lf 5167996997) (lf 5167996997)) (lf 140753663295664) (lf 3441021))) (node (node (node (lf 774704907479523466) (lf 9371765736944066543656) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 101716973625493) (lf 1157552658589745188) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530437) (lf 1044926379994693654) (lf 119311307530437) (lf 119311307530437)) (lf 1153060609204125884)) (node (node (lf 116560313385109) (lf 8855419035764380090414) (lf 116560313385109) (lf 116560313385109)) (node (lf 12685107381) (lf 1157559257941311558) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139091) (lf 9002902910864219226148) (lf 138003542139091) (lf 138003542139091)) (lf 3309861)) (node (node (lf 52231030431767) (lf 9372081009808703979598) (lf 52231030431767) (lf 52231030431767)) (node (lf 118211393151111) (lf 693631310174011404) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105565) (lf 134153975529546) (lf 2105565) (lf 2105565)) (lf 3408225)) (node (node (lf 8560118009301034123400) (lf 1157515273717448718) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 990906280989720716) (lf 8560027918612425900046) (lf 990906280989720716) (lf 990906280989720716)) (lf 66528305913909) (lf 7600842263873569800208)))) (node (node (node (node (lf 22541666230281) (lf 6346391615862070296604) (lf 22541666230281) (lf 22541666230281)) (node (lf 103365905588388) (lf 1157516373631746068) (lf 103365905588388) (lf 103365905588388)) (node (lf 999913480378728590) (lf 7748524301755060109326) (lf 999913480378728590) (lf 999913480378728590)) (lf 136905775308983)) (node (node (lf 113810124955783) (lf 7600842279266732589100) (lf 113810124955783) (lf 113810124955783)) (node (lf 135252682408119) (lf 1318954) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426781003847) (lf 1044943972181000214) (lf 65426781003847) (lf 65426781003847)) (lf 3187075)) (node (node (lf 972865490711117960) (lf 9372062982216054931510) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819292335) (lf 7305541231908302716936) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 8560181054193896308774) (lf 8389369947) (lf 8389369947)) (lf 3424565)) (node (node (lf 160531650773029) (lf 1157503178686709768) (lf 160531650773029) (lf 160531650773029)) (node (lf 128107132035271) (lf 882782497342308364) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 9224317903835385970762) (lf 66527500509225) (lf 66527500509225)) (lf 3342701))) (node (node (node (lf 756688309946753158) (lf 7895963155152276619294) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 104465417232550) (lf 270358) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027448465) (lf 8560036929110215540756) (lf 14027448465) (lf 14027448465)) (lf 9445854497302812360920)) (node (node (lf 97316511015053) (lf 9298077842039919706156) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622745) (lf 13288611910) (lf 12416622745) (lf 12416622745)) (node (lf 1108004270019068102) (lf 115459056353306) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3244301)) (node (node (lf 120407060603019) (lf 9298086864632337252424) (lf 120407060603019) (lf 120407060603019)) (node (lf 2105533) (lf 7305658325498614562824) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 1044942872669356074) (lf 8523604059) (lf 8523604059)) (lf 3293509)) (node (node (lf 100067236446375) (lf 1157536164036034568) (lf 100067236446375) (lf 100067236446375)) (node (lf 181425459003467) (lf 9224254819355742208012) (lf 181425459003467) (lf 181425459003467)) (lf 8523751471) (lf 3449251))) (node (node (node (lf 42334217805837) (lf 9298077834343338311710) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 909815645750247450) (lf 11879686289) (lf 11879686289)) (node (lf 14631469267) (lf 891797393312530454) (lf 14631469267) (lf 14631469267)) (lf 13946306040905085960250)) (node (node (lf 5704491029) (lf 8855274920576303972398) (lf 5704491029) (lf 5704491029)) (node (lf 137451571470490) (lf 1157533969039278148) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711884953) (lf 891802890870800420) (lf 16711884953) (lf 16711884953)) (lf 3490073)) (node (node (lf 103914386137229) (lf 9150666036628746534988) (lf 103914386137229) (lf 103914386137229)) (node (lf 14295834821) (lf 137448081276936) (lf 14295834821) (lf 14295834821)) (node (lf 778321) (lf 127556503011396) (lf 778321) (lf 778321)) (lf 3293523)) (node (node (lf 92919941079177) (lf 9396297740) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167947789) (lf 882783596853772302) (lf 5167947789) (lf 5167947789)) (lf 7852679251) (lf 3506559))) (node (node (node (lf 918828892453732493) (lf 7527172394363048755240) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 846777897163456660) (lf 1157560355171254308) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 134705007206611) (lf 107756703268886) (lf 134705007206611) (lf 134705007206611)) (lf 8523800671)) (node (node (lf 5838675991) (lf 9298276001523035996206) (lf 5838675991) (lf 5838675991)) (node (lf 12685058221) (lf 1157559258209747018) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 882796790993469478) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 105014032031887) (lf 9150666042126304673878) (lf 105014032031887) (lf 105014032031887)) (node (lf 117661570228358) (lf 1044912086343401484) (lf 117661570228358) (lf 117661570228358)) (node (lf 1777825) (lf 134154512400466) (lf 1777825) (lf 1777825)) (lf 3514795)) (node (node (lf 163831125213227) (lf 141296773971982) (lf 163831125213227) (lf 163831125213227)) (node (lf 5302214727) (lf 7453232281387094294542) (lf 5302214727) (lf 5302214727)) (lf 13724936101522781667380) (lf 7600959357463881646096)))) (node (node (node (node (lf 1188989886728896521) (lf 9371657643955939688476) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 846773498580074636) (lf 17248190484) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465229) (lf 9076707889463073259534) (lf 5436465229) (lf 5436465229)) (lf 1144050661371592886)) (node (node (lf 7600770206283894702214) (lf 9371765739143089799212) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825655861) (lf 141300532297770) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 90170288537626) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3350935)) (node (node (lf 1269787) (lf 8855364999165921312826) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 7453124191697502322696) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 9076743931454231822374) (lf 6241820701) (lf 6241820701)) (lf 3440955)) (node (node (lf 11611218085) (lf 1157515273314795528) (lf 11611218085) (lf 11611218085)) (node (lf 114912455598217) (lf 1098955282677317644) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361843598065704) (lf 9224416987425234813010) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3285391))) (node (node (node (lf 900812294652559497) (lf 6715398556030482104350) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 104465350049934) (lf 108856349040662) (lf 104465350049934) (lf 104465350049934)) (node (lf 16174948553) (lf 1098959680723828756) (lf 16174948553) (lf 16174948553)) (lf 69827377979507)) (node (node (lf 7674566190327676371080) (lf 9371873825534146887724) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622809) (lf 14093533217) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 137449289236506) (lf 5973385289) (lf 5973385289)) (lf 3244303)) (node (node (lf 981886983952629915) (lf 9372026963314640552008) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1450145) (lf 882780298319052808) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 1126008766681628714) (lf 8523604047) (lf 8523604047)) (lf 3227975)) (node (node (lf 1384489) (lf 1157559253780561928) (lf 1384489) (lf 1384489)) (node (lf 120410282221707) (lf 9002956940865608237068) (lf 120410282221707) (lf 120410282221707)) (lf 201219084517422) (lf 3187075))) (node (node (node (lf 95117487743115) (lf 9372080983420424912926) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686353) (lf 747687708901818404) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 882795691481792534) (lf 46734814781461) (lf 46734814781461)) (lf 1144052860663316666)) (node (node (lf 46732801155093) (lf 8855337970971087274030) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124061) (lf 1157552660737228868) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905995) (lf 115459727441956) (lf 52232909905995) (lf 52232909905995)) (lf 3490077)) (node (node (lf 8117414157133615939724) (lf 9372062994310682837068) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468220762757857351) (lf 8560235080896750436360) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 111063962566726) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539285)) (node (node (lf 128105521160359) (lf 1157552656979132428) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713566560397) (lf 1044913185855029262) (lf 112713566560397) (lf 112713566560397)) (lf 2007157) (lf 6715326490739862650896))) (node (node (node (lf 43433863553039) (lf 9298077839840896450600) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675319459988) (lf 141298384584742) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134704470319253) (lf 127550328487958) (lf 134704470319253) (lf 134704470319253)) (lf 1153061709118619870)) (node (node (lf 3691241495) (lf 7822338320538517733428) (lf 3691241495) (lf 3691241495)) (node (lf 4228341815) (lf 1157552661676752978) (lf 4228341815) (lf 4228341815)) (node (lf 122610245001371) (lf 108862791794726) (lf 122610245001371) (lf 122610245001371)) (lf 3424553)) (node (node (lf 8191210140627843104910) (lf 9150666044325327929434) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259987013) (lf 6125057699778824273932) (lf 57729259987013) (lf 57729259987013)) (node (lf 2900082) (lf 135255500439656) (lf 2900082) (lf 2900082)) (lf 3228003)) (node (node (lf 3288703019) (lf 1157532865903755278) (lf 3288703019) (lf 3288703019)) (node (lf 6375989319) (lf 882783596853936142) (lf 6375989319) (lf 6375989319)) (lf 1135043461982617780) (lf 9372080975723843518480))))) (node (node (node (node (node (lf 11208302727) (lf 7895963151853741735960) (lf 11208302727) (lf 11208302727)) (node (lf 3020251149) (lf 1044923633766301710) (lf 3020251149) (lf 3020251149)) (node (lf 122609439695047) (lf 111060204470286) (lf 122609439695047) (lf 122609439695047)) (lf 66528440148023)) (node (node (lf 87420906365067) (lf 8855419032465845207080) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638307581975) (lf 1157532867514368038) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406084) (lf 13556596758) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1056893)) (node (node (lf 13745439023113) (lf 9372026952319524274228) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 1157562558757945448) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 135251071254566) (lf 138003407790235) (lf 138003407790235)) (lf 3195179)) (node (node (lf 270353) (lf 9372081028500401651824) (lf 270353) (lf 270353)) (node (lf 99135164195684672269221896) (lf 8560027917512914272268) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2007205) (lf 7748542345840383574084) (lf 2007205) (lf 2007205)) (lf 3211625))) (node (node (node (lf 92919001325703) (lf 8043618171436002656284) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154468903) (lf 1157559254585868308) (lf 3154468903) (lf 3154468903)) (node (lf 5436448785) (lf 9932292116) (lf 5436448785) (lf 5436448785)) (lf 66528440295481)) (node (node (lf 1187857) (lf 9371783753541599313964) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 141303619682346) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 10335109146) (lf 135804250415303) (lf 135804250415303)) (lf 3547567)) (node (node (lf 6107144219) (lf 9298239979323086733370) (lf 6107144219) (lf 6107144219)) (node (lf 1564857) (lf 909801896485765128) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 14093533226) (lf 16980353243) (lf 16980353243)) (lf 3440961)) (node (node (lf 30239724216359) (lf 10805641224) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262138234951729288) (lf 115458116829196) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7583932461) (lf 3277173))) (node (node (node (lf 13624270987) (lf 7600878300367170224158) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 141303619682326) (lf 3288670225) (lf 3288670225)) (node (lf 6107619411) (lf 115458653700116) (lf 6107619411) (lf 6107619411)) (lf 68727731871803)) (node (node (lf 221205) (lf 9372080991117006307372) (lf 221205) (lf 221205)) (node (lf 11585104751533025091610) (lf 15570575464) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 8560235090792355086362) (lf 14564384969) (lf 14564384969)) (lf 3457297)) (node (node (lf 85837127663781805736280084) (lf 8855365009061525962828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 46734412161093) (lf 107761266884616) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 1044950569250865194) (lf 14967070879) (lf 14967070879)) (lf 3539273)) (node (node (lf 57727112241161) (lf 141296639590412) (lf 57727112241161) (lf 57727112241161)) (node (lf 119860593516682) (lf 81373390077966) (lf 119860593516682) (lf 119860593516682)) (lf 925745) (lf 3375485))) (node (node (node (lf 112710479126669) (lf 8855220874082240544808) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363464596172608667668) (lf 1157533966891794468) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 64327135043605) (lf 11140382742) (lf 64327135043605) (lf 64327135043605)) (lf 8389615733)) (node (node (lf 117110136348821) (lf 9298077843139431333934) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 1157536168196784198) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961290) (lf 7305793448880598712356) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178789)) (node (node (lf 52228882915343) (lf 9298239990318203011150) (lf 52228882915343) (lf 52228882915343)) (node (lf 118211393167559) (lf 6124985642184786214924) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 137452242026566) (lf 1826977) (lf 1826977)) (lf 3539291)) (node (node (lf 8560118009301034123428) (lf 725164211931660302) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 936861435992506508) (lf 7231862345302922264590) (lf 936861435992506508) (lf 936861435992506508)) (lf 64329148440629) (lf 8855211853688846254096)))) (node (node (node (node (lf 13356032135) (lf 7822338305145354944536) (lf 13356032135) (lf 13356032135)) (node (lf 97318390243469) (lf 1157562552718147598) (lf 97318390243469) (lf 97318390243469)) (node (lf 999913480378728646) (lf 135249460641806) (lf 999913480378728646) (lf 999913480378728646)) (lf 13798732086666477846582)) (node (node (lf 113811198713999) (lf 9298275998224501112872) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669479) (lf 1044926383820439590) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 16509747222) (lf 1761367) (lf 1761367)) (lf 2105597)) (node (node (lf 101715094446217) (lf 9371900852629469298742) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325103) (lf 5460866824533992112136) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 8560172046994641551398) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326251)) (node (node (lf 1319057) (lf 141303619682337) (lf 1319057) (lf 1319057)) (node (lf 119310502125765) (lf 8560036924712169029644) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642313) (lf 9224416979728653418564) (lf 66528037642313) (lf 66528037642313)) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 9372026939125384740892) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524477583) (lf 141298384551958) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 7305649324896429572116) (lf 14027448525) (lf 14027448525)) (lf 113643749955258445145505848)) (node (node (lf 82209907429036952849072136) (lf 8043699245025388494892) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639129) (lf 17248583748) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 107762474844186) (lf 135804653068487) (lf 135804653068487)) (lf 3293449)) (node (node (lf 50031738740763) (lf 9298077857433082495048) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 7748371176069194350600) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 16778215466) (lf 14832803997) (lf 14832803997)) (lf 3178821)) (node (node (lf 100617059377319) (lf 1157532865501102088) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 137448349712396) (lf 50033081294923) (lf 50033081294923)) (lf 200118633070636) (lf 3375481))) (node (node (node (lf 24740957921293) (lf 9297996769550045495326) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702673) (lf 141297579278362) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 137448886583316) (lf 120410953392339) (lf 120410953392339)) (lf 67627683373115)) (node (node (lf 679963) (lf 9371765740242601426990) (lf 679963) (lf 679963)) (node (lf 137451705696443) (lf 17248993398) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885013) (lf 7231871364596804927524) (lf 16711885013) (lf 16711885013)) (lf 3408153)) (node (node (lf 103914386186389) (lf 8855401037858544992332) (lf 103914386186389) (lf 103914386186389)) (node (lf 178126521466949) (lf 127552476479496) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587343) (lf 108864805060676) (lf 17114587343) (lf 17114587343)) (lf 3293515)) (node (node (lf 89464347826477860678565896) (lf 141296639754252) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 42336231399437) (lf 747675606019391502) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011328954544) (lf 3506557))) (node (node (node (lf 918820095555379338) (lf 7379535391378320605224) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702591025301) (lf 1098968476816801825) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771155) (lf 1107976775717404694) (lf 134704738771155) (lf 134704738771155)) (lf 2089087)) (node (node (lf 116560313417877) (lf 9150666020136072118318) (lf 116560313417877) (lf 116560313417877)) (node (lf 12685107373) (lf 1157562556476244038) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439131) (lf 9002956954059747770404) (lf 121510733439131) (lf 121510733439131)) (lf 3326245)) (node (node (lf 86441664369572614550798358) (lf 9298239993616737894484) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117661570236615) (lf 76968632696844) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810593) (lf 135253487173706) (lf 1810593) (lf 1810593)) (lf 3440993)) (node (node (lf 8560118009301034107016) (lf 747686058359308302) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1695823) (lf 91268994875406) (lf 1695823) (lf 1695823)) (lf 68727329169461) (lf 8855220860888101011472)))) (node (node (node (node (lf 40133852274697) (lf 6862900449926877265948) (lf 40133852274697) (lf 40133852274697)) (node (lf 96768634421388) (lf 9932382228) (lf 96768634421388) (lf 96768634421388)) (node (lf 999913480378695822) (lf 8560181040999756775438) (lf 999913480378695822) (lf 999913480378695822)) (lf 140204310192311)) (node (node (lf 113811198697607) (lf 8855220876281263800364) (lf 113811198697607) (lf 113811198697607)) (node (lf 135252279746726) (lf 2105386) (lf 135252279746726) (lf 135252279746726)) (node (lf 47834326425623) (lf 945866977925742614) (lf 47834326425623) (lf 47834326425623)) (lf 3219847)) (node (node (lf 972878685320454292) (lf 9372080996614564446262) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819292319) (lf 8559919828922833928200) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 9002902911963730853926) (lf 6241869853) (lf 6241869853)) (lf 3506485)) (node (node (lf 160532187643941) (lf 1157506477221642248) (lf 160532187643941) (lf 160532187643941)) (node (lf 128107668906183) (lf 891789696731267084) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361844068098120) (lf 9076843030437243453514) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3211631))) (node (node (node (lf 900803498022609030) (lf 7527046288075924013086) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 96768768655502) (lf 1318934) (lf 96768768655502) (lf 96768768655502)) (node (lf 14027432137) (lf 9224119715764967358484) (lf 14027432137) (lf 14027432137)) (lf 9445854497302812229816)) (node (node (lf 114908697059469) (lf 9371864818334892130348) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622837) (lf 13557309514) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101254) (lf 127553684439066) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3293453)) (node (node (lf 120409073868939) (lf 9371873840927309676616) (lf 120409073868939) (lf 120409073868939)) (node (lf 1515697) (lf 7748380183268449107976) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 1098986069003108394) (lf 6376087583) (lf 6376087583)) (lf 3342661)) (node (node (lf 95668787273862) (lf 1157540562082611208) (lf 95668787273862) (lf 95668787273862)) (node (lf 181425459019851) (lf 8560181039900245147660) (lf 181425459019851) (lf 181425459019851)) (lf 7583948847) (lf 3473785))) (node (node (node (lf 1206988891270283277) (lf 9371927861033094037534) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16174686381) (lf 1157552657918656538) (lf 16174686381) (lf 16174686381)) (node (lf 14631485651) (lf 1044919782924828694) (lf 14631485651) (lf 14631485651)) (lf 140204713140443)) (node (node (lf 5704687637) (lf 9297996778346138517550) (lf 5704687637) (lf 5704687637)) (node (lf 137451705688218) (lf 1157536168062566468) (lf 137451705688218) (lf 137451705688218)) (node (lf 1794139) (lf 107763145932836) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 121506572181645) (lf 9298239989218691383372) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295867589) (lf 7453367386077380771848) (lf 14295867589) (lf 14295867589)) (node (lf 761937) (lf 134153572876356) (lf 761937) (lf 761937)) (lf 3391829)) (node (node (lf 128104447402149) (lf 882794047046451212) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 891790796242731022) (lf 114912724082885) (lf 114912724082885)) (lf 8255365235) (lf 7526956208386795044880))) (node (node (node (lf 1171471) (lf 7600959370658021179432) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 1125990077601628196) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 121510330785941) (lf 108856349114390) (lf 121510330785941) (lf 121510330785941)) (lf 8523800639)) (node (node (lf 30238650343447) (lf 9372080992216517935150) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058205) (lf 1107996569813041226) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 891803990382428198) (lf 138003676356819) (lf 138003676356819)) (lf 3260711)) (node (node (lf 122606218076303) (lf 9298239994716249522262) (lf 122606218076303) (lf 122606218076303)) (node (lf 1646665) (lf 693631311247785996) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 135254024044626) (lf 2105553) (lf 2105553)) (lf 3539297)) (node (node (lf 163831125229611) (lf 10805690382) (lf 163831125229611) (lf 163831125229611)) (node (lf 43435743043599) (lf 7748380186566983991310) (lf 43435743043599) (lf 43435743043599)) (lf 136905641074869) (lf 9298077826646756917264)))) (node (node (node (node (lf 1188989886728962057) (lf 6862963500321660567580) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1433647) (lf 1157532866306408468) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 9224281842053018107918) (lf 5436465225) (lf 5436465225)) (lf 136356019486902)) (node (node (lf 7600842263877932630150) (lf 7527109346167288709164) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655849) (lf 111061479538730) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215052822) (lf 91269800181786) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3416479)) (node (node (lf 2080612379) (lf 9371873833230728282170) (lf 2080612379) (lf 2080612379)) (node (lf 516145) (lf 6124985639985762959368) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 9003056034351061729318) (lf 8389369933) (lf 8389369933)) (lf 3506491)) (node (node (lf 12148088997) (lf 747686057956655112) (lf 12148088997) (lf 12148088997)) (node (lf 119310502109321) (lf 1125976880844193804) (lf 119310502109321) (lf 119310502109321)) (lf 15638012073) (lf 3309935))) (node (node (node (lf 9597722763) (lf 6862972508620426952734) (lf 9597722763) (lf 9597722763)) (node (lf 3288719401) (lf 111061479538710) (lf 3288719401) (lf 3288719401)) (node (lf 14027399313) (lf 1125981278890704916) (lf 14027399313) (lf 14027399313)) (lf 69827377979483)) (node (node (lf 7674638256168252850316) (lf 8855392013067104190508) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 14094180434) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 7453367395972985421850) (lf 8120901717) (lf 8120901717)) (lf 3293455)) (node (node (lf 981886983818403978) (lf 9298276015816687157320) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 2105521) (lf 909801896485928968) (lf 2105521) (lf 2105521)) (node (lf 6375989279) (lf 945866977925742634) (lf 6375989279) (lf 6375989279)) (lf 3293511)) (node (node (lf 26940786663461) (lf 1157560353292206088) (lf 26940786663461) (lf 26940786663461)) (node (lf 119860593524939) (lf 9224317869750525509644) (lf 119860593524939) (lf 119860593524939)) (lf 201218144714798) (lf 3219847))) (node (node (node (lf 95118293049483) (lf 6641602578033813061672) (lf 95118293049483) (lf 95118293049483)) (node (lf 8855234388183685070992) (lf 1157516374705487908) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64327135158293) (lf 891802890870751254) (lf 64327135158293) (lf 64327135158293)) (lf 1144052860663316666)) (node (node (lf 46732801187861) (lf 9150485876150976970798) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107771) (lf 1157559257807093828) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694859) (lf 127554355527716) (lf 67626072694859) (lf 67626072694859)) (lf 3522845)) (node (node (lf 8117414157133615890572) (lf 9372081008709192351820) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1468220762757857351) (lf 6051171644292049518604) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 115462009143366) (lf 1827037) (lf 1827037)) (lf 3359063)) (node (node (lf 128104447402121) (lf 1157559254048997388) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793849485) (lf 84671925010446) (lf 121509793849485) (lf 121509793849485)) (lf 68727597867123) (lf 7379409277394614468624))) (node (node (node (lf 43433863667727) (lf 9371864816135868874792) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 11140382753) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 134148203560982) (lf 119311307415701) (lf 119311307415701)) (lf 1153061709118423230)) (node (node (lf 5838725143) (lf 8855355988668131672116) (lf 5838725143) (lf 5838725143)) (node (lf 4228341807) (lf 1157559258746617938) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356763) (lf 111061815083046) (lf 138003676356763) (lf 138003676356763)) (lf 3457321)) (node (node (lf 999903581619609742) (lf 9298239996915272777818) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 40136939708425) (lf 90169349013516) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007273) (lf 137454523727976) (lf 2007273) (lf 2007273)) (lf 3260771)) (node (node (lf 33538124898341) (lf 891801246435426318) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302181903) (lf 945833992576647182) (lf 5302181903) (lf 5302181903)) (lf 2023543) (lf 7526974227183351070744))))))
set_option maxRecDepth 524288 in
private def p29416 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16042c28b0290931a3c34689170d2224544878693122605b4485858f0aee15cc2b6833b0b4624341f183ed008601342d2889d00d201ac3f9882510920a9c154886d101a000c0138e2c82db1a3434989130d1e245c74c868d0d26244c488886d02da004c34789170ae60cec2d2889d1d161fcc00a8eac922305b4009868d0d22245434989130d1e245c2bb85730ada0cec2d28eaf113a3a2c3f9835307c60fb41d583a300860134035858d104a24440a485eb11f238dc12949118d1a1a4448a84bb12220dac00141498d1e1a3448b82eb0a421a4c489842d0496061c34889150d060d040a448498d1e1a3448b82eb0a421a4c489842d0496061c34889150d060d042f484bf029318c43d887b30d3e1a8436b86c50ede0524056855d023a059c03b8e6b109105b63468691122a1a4c48985770ae60cfc19d8e8f0b1a1644436816d075616240f7416d8d1a1a4c489868f122e3a64346869312261a4448a8e8f0b2221b401887f3006620340158ea11d3e15dc2b6816d1d513a56024800282db1a343498913085a1a4448a84c3030a013405886c30d8a1b1c34f86a10d461b5c36887290ee2042c0b6882500c2000a0b6c68f0d1a245c341856506820cb429082eb0aba0524191816d023a05ec4244e8f8d1a1a4448a869312261a3c48b85770ae615b41a0833b0b4a168c44e890d1d5e3aac74d83ed009a01a403587f3104a061c125852105d63a54361869f0dae05240a580d11d1e3a5a757c68d0d2224542b9833b05523a84756ce2d10193aae3468691122a243c34789170bd23aac4dd857f13793aae3468691122a243c25f868f122e17a434186310f661a8436286931226168c48685a5113a15dc2b68e9f1d2a3aa61a983ec9d2b013403487f3030e3a52753c3631d4b0d34751cdcf0e713a8615382a910da00cc4064e9f8492092c43680310fe53a762b9833b1c593a6e346869312261a3c48b83511d33168c4864e97823a1a3434889150d26244c34789170d0615dc2b9856d06820cd4068848d02b617744128631028a1ecc2d285a30d42227448686c507da01a43f9824b1d2b10b40584e938f623a463e587c89d1f130c08b880c9d1b36cc0fa4e8b8aee0d0419f80690185392e2348e4b0f613a261a787370dde0662743c6ed1d0b1da439a4e838f6a1f32740c02b000528a65148623144939fe2c78ac89cfb15f43978e7b8f7a1de273cc57306820cec08b4aef87ea2bba73bc2cf0281384602080029bcb0f3c6f246ab8f7a1aaa37dc6fb1c220d8a73ac33f065a003c00682329ce701140014e7184ca0662737c529026a0572129c25303360792732c4371cc91db63b6814a908f211c03e883c9cdb159420b4e6b865a15940be4e69808201c24ecc18b0a522762733c71304d539961a883a293b3150c2bd49d793ae27641a145cf8d26173a731c725064536c62be8db103e539862e185be90a70ee41f4484190a601f403d884090a7214c03c88da9cbf1b7416386a50e3d39761b480029cb701040364e598d4e1dda72bc1af0525395635087b28edb157436b87cb0ed90a7617e829c9ca7062c298806b02b9392e3e587568ee71a943b9855c8fa31f4c3e8429d85b20a741918e4b04cd39463e587129c9f07b400783a89c9b0c8c725c7130f961c92531ca6514c60d0a724c48504ed391e4e689cb0685084e12982f50336084a53bca7714f20d0a722c18d1c5a15cc1a14e438f6a1c52720c19b05ea09da71fc58907c505e60c481789c7b0d441d54e3b952e2a541a14a7b94f629f41a14e39861a0b3271bc00f000538d607480ef09a238b2719c3b31c6337840fa4e2f831a134c08c4e2d831a046235dc6bb0f7e1d2a379c57d0de606a2715c0850d7a1cf2714cdab0e9538961758e249c4f021437a86bd8f561af238dc7d30e35389634385210646052c39287cb0dad388e343868b0b59388623d84548ed71eac3e047638aba1d8c3e9876a90e71c143c7c7bd0f1d21c634a878f0b5521be349868f0d1a25b42da89668e7f1a4c348887310de163c43847098ed21cfa34cc6990e11387e11281f68de337dc378469d8d3a1c3a70ec70f06961a7439b4e1b876e37840fb4e199bae0d8270bc1ad1c2b1a7437d4e138df60d94708c69d0e81383e3df86ba9c1b1cfc3b486f89bd337a42be474d8f561d32377c69d0ddd382e19a832d059a196a704c2031c0f0664702cdf70e091d563b487548ea71e743a94e03844e07ca700c57d0de71bcc3df877a9bff08b40d64dfd86fa0d826fdca53019628ea6fcc6910d1a0cec19682930c3537de3de86e69beb1ef43594df388f603ba6f8c69b076937be6d7874c9bdb02cc0028deb807e027a6f4c7811bcf1d3c1db4de5876a378e6e8834a9bc31c343a7c7690e9d1a6e3a7857d0d361e026efc03f1bbb00340014ddb876e37661b28dd78e761d2a6eac3cd1ba70ed41a78dd18e92373e3de872e9b9b1a4434684ad0c31372e01f80b3013d1a5e38386970de606a26e4c28b0355371e01f8dc5800a000a6e1c03f000537061e6834e9b7f15f41b28dbd8ef61cee3df873a8e131c240fa4dbb8afa36c40fb4db98f561c226dbc6991b6b1df42be4db38afa36c63848daf8f561df26d6c7071b571efc3794a33844e28ca6d4cac30baa2b326d3c22703ed369611381ac9b47089c5524da1867e0cec0d781e69b3f15dc2b983670741) (q (ReplayFast.packedGroup 6 0xd0419f836d00120dac4b480c1127a1fe400b807b132921e634686930aca0cb41a0817f10b6000402f881110f222dc07c8979078615dc2b2836d082d22de068868d0d221a4c4c2805f10220aa42618185009a1a3c4c38a47021217a42f586cf12e2241c34f80e70dae3a5c41747258d1a1a4c2b2832d068205fc42d868f130e1a444c285730962113c28189710bd229645058163148d1c6634686930aca0cb41a0817f10b61a3c4c38691130a15dc2b985370a7e14ec4c0896912f20db42588411089e140c1dc897110f217a452c816714151b0e34686930aee0cfc1a080c10ff215cc2b284210856109c4b4893d10fe10441ee83a28d4f1a3c3468693130e1a444c285e90bd625c4072890686031a9c38c405f867e0cec19a832d1c8a0134349868d0d1e261c34889850ae60d0419d811701a2017c001802700523a0c0108005111a1684071885b0ff20a9c4c68a451412091c0b481631c4a295c0a6882e80bf0d0419d8573022e0344347868d0d26261c2b2832d007e05fc42d8301105e018402f88b710fd0c060c08041009a1a3c3468693130e1a444c28683066a14841758e970dae1a7c39286c3118a3afc44682a704860c8c1828301029238e44944ebf8d1a1a4c019802d127a1fe41228ebe8d871a3c3468693130e14840c0804d1d2e1b5c34f86c3007e004c19f8335065a017403187f910fe109c0588241048e23cc446823303aa085275fc6930d1a10ac0c186c30ae60cec0588013002e3af6716881093d315dc2b683bd00860f8a1dec6930d1a15dc2b68341067e0cd41f283bd008e01241dd8981017e057473589690ff220bc42d807b024627a275dc5770ada1b5c74b804d07d93ae65768a470d261a342b9856515fe12c475bc49712f13ad6154862d021a1ee43ba86d49b473aac544837d1b462a42544ca89044e2a72755ca99044e2a1a214c04708513a762c98eaa95d72bac1fa8af29d2f0bac0a5441d8d261a34212841d12d1203674b880d15aa0e0456e40e38d261a34071858f1d39038e349868d01c624f2745c5911d153ace35186c69d0715cc2b2834106760cb4716800502fd1d9e353876682e31b840b846b39d061d6234ac7490d2a1acc02d4eb1821a1f2c0a547a98f7e1ea2757c87f12b2161c4244e9f808239aa74bc80d07063a5a4acc6930d1e1a344ac8e9f130d3aa602180029d3b16544464e999b86105243cc5851d5215fc74e80e11d3221fc19f833b10f2161c0f74ead95c20f3457c48798aee15cc1d585a31c91038e2c8887881c31a4434780e301c217f2755c01913753a66347868d0aee15cc1a0833f06763a6400680c11c5a1ff4409857f0d1e1a3434889890d26261c2bb85730756250c2c7801713753a66347868d0d22262434989870aee15cc1d1857f1d32250a754c87f0d221a342b9856506760cb400380090526052430d8ea9159e12dc72a4ea98d261a443468ea90b462612754c009000e1a4c348868d0ae6159419d832d0526052430d85a3159e12dc750c60712f13956348868f0d1a2624303897a8edf15743188e550edd3a7675080050012001c347868d1d3a1a4c4c385770aca0cfc196823b082e3aa2750ce9d06763a841398e349d43000443f8eab00de3a82755c68f0d1a1a4c4c3857706820cfc060808b011a3aa647b85b712d93a86347868d0d26261c19f8335043a3a7e2d388c69d3b0cfc19d8335065a3a7407580ef04e63914000887f067e0cd4010806f1d3d3a76000887f067e0cd42fd80e91d3a008403785871d3f08744acc6930d1a256274dc33f06760cd419680071c893a662c7880d15ba3a5e1bf8aea9c931a4c34885a10d1a2614408888d127a165400d89ba92b3168c45bc5a9118921fe349868f0d1a25644af887f0b4a212445b489d8aee0d0419f833b004622740f2427586760cd47248274922721fc346868f12be1a4c4ac833f066a08744894e8f85260522745c01513753a1e19d81ef03ce399e00380029c9f058c504495d9b7a15f248ac00b1b8521fe348868d12ba1a4c4ac890f0b2221fc0ce89149c6f15dc2b9833f067600ac7274def801e07b248ac68d0d262564347895f1227169445b490f8b062b22486c57d1bde0eca485c34b11f33a1c0ca47cb8dae1f2c367489d80160302424c33f066a0852412c6930d222c0c53981e30b4120364d989af06fa26ea3f9c7b70e871e8c3a147038046000a214c00b00050e2e19f833b1b8a07b20a4c6930d1e1a3448b8913113a1a3434889150d1e245c19f8335029217ac47c81a1042905b6353870282931a343488915029220341548693122605b4485858f098210a434789170d0615dc2b686310b461edc48686a30e861fcc1c5890f068a0fb23f9c68d029220340b6890b0026005c74587f282932124346869312261a4448a816d1216163c260868f122e1a0c19f83351c6e3a3c73c80d101ca038c47c882505ca0a9431881490f62087434f81911ccd3a3e424868d0d22245434789170bd6244447c4e378d1a1a4c489868f122e22762d2889c9223039473c490f809a1a3434989130d2224540b6890b0b1e13042148683055218c43d986a102920614362882500ca1fcc12580b082930134346869312261a4448a816d1216163c260868f122e05242d187f300d22432424c68d0d26244c348891502da242c2c7868f122e243c2f4884910db) (ReplayFast.packedGroup 6 0x15cc1a0833f06760cd419681171c8a1a9c0728a4712e209cc75784bf005a0a9c4468027000616144f4402d86820cec2b981170d4e008c4e3833f065a0cd4722868d0d221a4c4c286830c6200b43fc804f043a2312045c6cf0d1e1a3434989870d2226142f581711022022c25f84c112e224f4011857306820cfc19d8335065a045c7228a471d5e121401483bd000500b6016802f01c5022e34686910d262614152868f130e17ac34187b10c5a17fc36781711022022c73c414992f2181c0a4408b8d1e1a3434989870d2226142f5826100460cec1968a470bfa3abc242847d077a022c00181491d360a4a0b8c2a50306130c06c810882d3048449440e79452289a055c6d30f461bfa049c1851d61022e34686910d2626142b98565149212cc75040658e4e0c8a02fc341007e3a7a011c0230057000c0208dfa80471a34349805f102200ac011800b011623cc0328a33145d019634686930056017c40880230112216c005833b065a1d6a011c68d0d221a4c4c285770aca0d0419f833b065a03040038025004605fc07185a110b61d6c522402b8d1a1a4c19f832d0ff205a40328013000a0024003802b127a10ac049858d015608ec47940ab8d1a1a4c2b2832d068205fc42d8691130a017c40882a9098606140268683048201e405889e50d8a0db435085ff0f6618ba049c6930d1a0194003833f065a00143fc8169005624f4215823311e600242bb8e6d07fa368a032c1690d1a1a4c3fc805f10220dac032893d002e024c4ca89b30d261a342bb8565082e0ffc4b4409380020cfc19d800b048e0e2a032c16901ce1a3434987f900ca1a444c2805f10220aa426181850d1e261c341856d06820cec19a8e370b1a1a9403b800b015625a4210830311e6024c42d853f02e60c7c12288c504a6241c2f580d90c6220bc3d7815b0d5204740b841738d1a1a44349898500be204415484c3030a0134341833b065a02b436286a30d420c140b943038d1a1a44349898500be204415484c3030a0134341833b065a090405686c50d461a8418181738f66052431785ff053102ae352800b00ee05a471b858d0d1a1a4c02f88110ff20dac0738691130a0aa42618185009a1a3c4c386830ae6025404b885b11e60c1c12086a3015a02ac2aa8427020e21fc0b98e650dc225c435485e90f5e18c2351c68d0d221a4c4c282a90986061434789870d060cec36286c70d421a8c3d987290c620c8c2f582e9120e094c46246a582d20dac2b9857707461b0c73683fd82d21a3434987f90d22261402f881109860614026868f130e1a0c4b486a511e601f41208a01015a0ff41fa86c7140a1a8c1ee877110fe147c2ae46a5867e0cb420ec1b104750dae19f833b001e07b4123c58303c905a634686930ff2000402f8811030a01344468015048e05a4724836b0d421b1405880ab084201dc4b48e5d0d850dae12380150d1a1a4434989850552130c0c286830aee15cc36886fd0f66042c19083a90b1a073431781a50bfe0db2190c0010d261a342b28341065a39740068969132a05fc03d885a82d31a3434987f9111a091c02f8811002a1a444c282a909860614026856506820cec19680050012001c0bf885b02d202c436286a10da21d6c08541698d1a1a4c2bb85650842105c4b440e7943a019634686910d26261402f88110552130c026868f130e0cd406880e706420bac174882f118a0534729806510fe1fe421386a5002e005449e888d0b3e38da073c0d10d1a1a44349898500be204415484c3009a1a3c4c3868306820dac2ab85210a36147c417897110fe0534073806b00ce241c46287f90bd6091420e8e6b10b605a4318858d0d4a005c00a893d1c6e2232352c185021a02c436887b50d8905a60c287b30f721a8435286c50e4e1b54056832302d2042220ec68f0d1a1a4c4c38691130a039c48385eb102215cc00680050016399420e893d0afe005c4de436b8d1a1a44349898500be204415484c30d060dac0068005001610742c6876d0c5e18c42ff85dd06da22da3b6c0d10d1a1a44349898500be204415484c3030a013434789870aca0d0419d832d0f621ee434f86a50dae1b5474b8109105e05340bd885b0eb703dc747471992e2039c483441d8aee15cc19f833b03da0ea4724436d8d261a342b9856506760cb425b829912f203ec0a4436b81a21a343488693130a017c40884c3030a013434185770ae615b42b28341065a05fc42d871906da1d6c07c897906d61044258896914562904227847b13020f8c43f83af083a28143b6895900f620bc03287f89483017c347868d0d26261c348898512e203ac2f4814d14b2058c5054a2b8aee15b475788798b0a0f8a3adc0d10d1a1a44349898500be204415484c3030a013434789870d0615b42b28a41021222dc36785dd0d3e1b5c3e48e970cd620bc31d814d0a1e28ac272898086db1a343498565065a0d040bf885b01a21a444c2805f10220aa426181850d1e261c341887907ba0db44bc80f913ca042436786d10d3e1a8475d8727105e05340358067145623143fc8165048a0c8a1b6c68d0d261594196834102fe216c0688691130a017c40882a909861a0c2b9836b096212dc22085ff06da177423e862d1c9625c2392c6a50eb50db62b2868d0d26017c408832d068205fc42d836b000215dc3928e6d078d0dae349868d0aee))) (q (q (ReplayFast.packedGroup 6 0x1fe4408802710fe01444c88015111a3abc4ef85eb120e084c4ac40278aee008c013856d07d100b634686930d1e261c29082eb002600b44b8808701162044348898509860aa408b80d9120e17ec347868d0d26261c29082eb002600b44b8808701162044348898509860aa408b80d101b2241c19d833504f1045e0c182748117021c013868f0d1a1a4c4c382eb0a42060c0118691130a15dc2b9856d06820cfc19d8335022e03940688907028e1b64350871502e6064410e8170810f009c01186930d1a15dc2b9856d0aca0d0419d832d023a05ec42d81231302142c0a58811022e1a9c515847b13be2b7c57a83e5079e21fa016c0270d1e1a34349898705d6148434889850d0615cc2b6856506820cec19685e9097e00b408e817b10b6048c4c0850f0a1618ec220866b0f9a1a843ac826b08d100b634686910d26261425f868f130e17a401382eb0a42060c01185770ae615b41a0833b063e204408b80d1028e1b64350875908d60d141f2887f1d5e0f544ef40278d1e1a34349898705d6148434889850ae60d0419d8087023a022c009802d12e20c7c4088027022d0c7e25f81830552036c13ac10d0f96051a013c68d0d221a4c4c2802d12e212fc34789870bd2022c0438049023a0bac290818302861a0c0688147000603ac36b802700521a7c44680e30f620a9c318402d8116021c349868d04ea26042818049005a008c2bb85730ada0c7c24383ed1d5d0c7e349868d0ae615941a0833b065a000c002800902fe12c442d897901f2204408b86a7090a3ae2045c6930d1a021c08e808b063e25c2045c68d0d221a4c4c2833f065a0cd419d8e4510220aa426185770682008c06187f90d1e261c175852103061a0c2b985e901b6022c0a3869f0db21b3c3d886a1021a18c43ac80170b1a11ac49e834507550c7e3468693067e0cb419a833b005a391440885770682008c06187f9010e09d44c08503009215cc2b28003068e0c8400a888d06d612c418f897901f2216a190c68d0d2615dc19f83410046030c3fc857313220c840288e6512250d1e3468693067e0cb419a833b1c8a20442bb83410046030c3fc85730aca24f4724801706d626dc2588eb713650c1e397834e84eb135c0438049028604fc13a8306863f1594196834102fe1a4c348868d0ae63a0c006800b102212c430c836c860f0cd419682ce84eb135c347868d0cb1021e3468693004615dc2b9856d06820cec04382751022045c3538a591d5e0c0e2c283ec84eb00b43468693065a15941a0817b01e2216a0a5c68d0d260cb42b2802d068205ec42d868f130e1a444c286830ae615b426182a901f225e422784b30a1a17fc31d814b0bba17ac24389070b1209d20a5c2eb0a4219ac749862c810f032c016c023138e1a343498023066a0cfc016821d118a0834516402d810e00b434f87570d1e1a3434989870a42008c34889850aee15cc2b683410676052c1f6834506a225c42f484bf08d609ae06880db022e20420a5c87f0046271c01186930d1a0cfc19a805504322312043c68f0d1a1a4c4c380230d2226142bb856d127a021c4b885e90b120fb443f834712b22b7c2fe819b0295091e2bb856d067e0cd4024821902e30fa40b4c95910fd021e3468693010e03440a5819f120e036473c881082971a4c3468691130a038c2d08a44810f052c0c8802d0d3e1c4c36b868f0d1a1a4c4c382eb0a42060c0118691130a15dc1a0833f066a0cb474b8147023a05cc48381710ff202fc002824703aa078c1c58087059a05a442d42478d261a4401d80e30b4203945124233808e000a0b8c6930d1a029c0278171118905ce2f582a504d505c60cd89110079052e016869f0dae1a3c3468693130e14840c180230d2226142bb8341067e030c3fc808b12e205cc2ee85eb120e052c74b804f118a066c119893d1c9203940b8423380461a343498577067e0d0406187f90d1e261c2908183005a1a7c36b81730bba1a444c285eb120e052c74b80511226022c4b885730b0638f20a5c6930d1a022c4b88577067e0d0401180c30ff21b5c2b9856d067603440a5811b091a08cc40841738d261a34016869f011625c42bb833f0682008c06187f90f921b5c347898705d614843418573067619ac0b980d10236204406c89070296160c1d5823386a221fc02889591322066c00a888c82971a343498341067615cc068811b102203644838577067e008c06187f9127a39240a5819b009e23120b9c63b0d1a1a4c2bb833f0682008c06187f90d1e261c1758521030615b42b28e97028e014408e891307da0d4449e8171090a11ec2868aff09c626020b8c68d0d2615dc19f83410046030c3fc85730676046c4cb80171021022e34686930aee0cfc1a0802301861fe43ab86d70d1e261c29081830d2226142b685e9097e022c74b846b00a20d141f6891281171a4c346857306820cec06880db0115052e34686930aee0cfc1a0802301861fe4347898705d614840c185730676052c4c880d1002e022e08d8810805b1a3c3468693130e060c0118691130a1a0c2bb85730ada0d0419f86cf0f62022c483802d1022130c154810b0212004c06880db018625c43fc8015002e223449e81730336231411983ab02e21232119c3510b5221fa0b9c683067e0cec19a827f03de05c62ee858d0c6100b634686930116241c3d88691130a) (ReplayFast.packedGroup 6 0x43412483930daa2b743ba87b90e0218bc2e880e70afa06943c08779039a1da43de87350dce0d2c2d381948157048c5818a6d0d1e1a3419d83350839019e1de81b306e200ac0d9868f0d1a15dc2b28003109225644af83bb082900ae055868d0d1e15dc19f834100ce03043fe8187005603441de835b0ae6159419d832d023205fc409885d002e00544a1889301620d9c4b6831f00f6279407b8e57122d02c6347868d0d22262426182a9024625ec07c853b148e042436687d30ebe127c3118583148902ae19f8067065a08e44ca868d0d1e23dc11589a280cf00ac06881910d1e1a3434889890046004c058824900ce00c4017889310261644153811b030a130c055810c80cf048c347868d0d222624011833f065a042c2c8889303aa019c54980df1415019e346868f01621a444c48023021616444498033102607543fe8187077a0e4c0338249002600ac068833f065a18ac314810d0da21ed436280af047623dc0a4c22d045629f208dc2a7039d042e1de80b1073606cc19f832d01ce075411c81b681cf2824347868d067e0cb407340b183661a3c34686911312008c19f832d1286163c2c18a09016200e40ea80e79522037e116836881630d042bb833f017e160c011868f0d1a1a444c489430b1e06cc001805f148900ae0c883bd02461a3c34686911312008c1a08577067e00ac3fe80c10162250c2c788250b12160c08d40b182461a3c34686911312008c1c9839b0062046c4498591160500ae1de81230d1e1a34348898900460d042b9856d066a00ac058815f1062039c1c9839b091a046c4b98b03144e277c06f8591009e2424449819b118d039e347868d066a15b41a0802b0162057c4188023014e06cc3488989128600e42c781e3029205c2058c013004610b41258187077a0d6c347868d0d22262402680b10d961b1c39687a30eee1d1c36980e71286163c260838881cf004c1de81230d1e1a34348898900461a0c1a085730ada15941968393073612344b984bf01ce046c5058b0315be164423288930aba00cc40982a902d6042a08dc68f0d1a1a444c481230ae615b4246897301ce117c1908ad915ba188c6e68ae081cf289c50f80e708b63734511402b836600ac346868f06820cec2b9811b1026048c2b6833502be0b9c41880db12e6162424643bd867e0cb42bb8565082e08e418f42e7938a265c05489e28127048c347868d068215b419d833501a2057c13f883101b22422033c01302461a3c34686911312008c1a085770ae615b419f85590aae10b421287fd12be02fc018802f00d2019c02688931026231c41882a705ce024c06d83bc883b289413f826512110926011868f0d1a0924125889300621ff2190c1230d1e1a342b9856d068a119c19043fd93da1a3c3468849118e080c4fa43bd81a20c8624689728367159419681b3000e00242bb833f082e08ec18f41b38d1e1a340d98943068215dc2b98565067e0cec19680c10ffa0c84007811902fe204c42e8017132a01e41b4c23b11ed0c861908577067e06cc34986910aca0cb42d08417083a0c7e347868d12da0c7c01143218d1a1a3c2bb833f068203043fe81b312860c842c4880c83670da4347868d036625b21b6c7750d9106ce347868d00461a442b98565067e0cb42db88f704763a6c0d9800f1026245c30d836c86d315dc2b28369082d02b6125842d015905ae0bf816b10b90e2e348868d0c310db625b821286d71ff47458892863f16dc47b405f8d1e1a3402f8041007e21747278a56824715dc2b68eaf063e16140918ea907c50c7e347868d068215dc19f858706d6003400480c10ffa15fc18f436b8d1e1a343488989004615dc2b985850afe0e8473f8942868f245c30e82128643008c347868d0aee15cc19f833b03de0ea44498e9d12850c7e347868d0d22262401183410ae60cfc19d800f0012079c08c88931d16204a181c20314d909d62b683ec84271a3c3468e55042625ea016c02d000509ae3e787750db9084e07d8a48824715dc2b683028117022c4168829025e2072045c08b10a2048c49141738b86295a0b8c9dd14ae0514512414b88120f1a094ca5315a20b1454b402d867e0cd410c802c824304bc52d41178d1e1a3432f407d8d1e1a342b685650cb6143a016c02d008e15b42bb8170805b091c19f832d005a012c0b483bb047215b419a834102ba008c347868d00fa20c42d2882280fb0d042bb833f017e008c347868d022e16943fe88f712da013c03e89c2822f008c34688bd0b6e2262070c3930071022e094812110ad00b619a833f0431009e16281f480471a4c34685770ada0d0419f83350046009c417815f02ba00b408b80e11d5e022c0048003008a0ef405f8393006d022e19a80230ada0d043468693004e20bc0ae808b0293091c001408b8d1a1a443498985066a008c2b68341004e20bc0af80d10116045c0708811030a00b4009868309863ad42ff85730aca0cec1968007053212dc0a4402d822e008c2b6802d0aee0c0a08bc08b159900b634686930aee0cfc1a0802301861fe4045857306763abc4de802d111a005475e402d805a05a2045c335004615b41a0868d0d26009c417815f0d1e261c34889850bd217ac38c4087808a3772016c023066a0cfc0ce821c804f008c347868d0d26261c34889850aee0d0419f833b066a0cb401680c31c8a)) (q (ReplayFast.packedGroup 6 0x1f60c0807c849716e4125463180921b32317c6890c61060e344862e828f060c0a346798d0a19e2316c6890c5919ae343866a8dbf1cb436f47218eea1d12371c7750dc51ae639086b88d631c8435846b78ed21ada357c7690d5d1dc63ce87a68e531eac3c846b58f561ad2356c7bf0f0d15f63df86ac8abb1ef43d245358f7a1e1228ac7810af9139e3b8855c86471ca419141878d0e14d431f851509cd05be0c0816e815f061c0574117831e045a06dc18f01b502b60c380ac8f5b133473247a3831639ba129c2b304a51e661598e408f2f05c443740c3831e030a05ec18f017903060c780c082b7062c0ad40bf831e02fa0acc18b02b105760c5815c82ff06240bf417b831205ea2e6c6930b99172e34985ca8b931a4c2e44115831a0452336c68f0cd918e634886388d031a3434046378d2218da31ac6910c6905f60c4817c8cff1a3433f467d8d1a19f2393c1cd06461c9c37ec7b50df91cae191855d1cb21caa3c1c2030e7d1c8e19182c70e361c8a3bfc0cd18b51df639183228ef70c8c396872a8ef300341ba4777807e02cc038476d816603823b3c1c503551d963b28d850bb635da3b2c5d90bae35e220cc57d1b5e1e62209c5c31a2908f620c8563082508de11b832904791d7e1e6834a8eb7174c56646a78afe1a9a3acc3610eaf1cec3744747879a2b5239fc6a103291cd63bc857c8e5f2b0c0668a3a8e2b1a6c1db84d70e2a115a38cc65909ae37a238ac48f1b7d1c4e6eb83b6860f1ce43de83068e1f3a941b047019d460d2a37fc37d0df7116c1a646e782c20212372c37d06911b0639086c08d7f1da435f46e186fa1ce46e783488dbb126c1b246d98aee15cc1aa83a08daf04a420ec41d07791b56347868d11a223ac474864115a11b4e0b8836a8da3188c308436b8d260dac36885950b2224c2368c6930d2225942c989328d9f071c0d546cd8a060f1a365c68f0d1a140432c46c98f3a1eb2363c79d0f851096004800288431a44210436b8d261a441b5442188421094434858f10c91b161b286c38e761c1a354c66700291a9e3338aec8d4b0f346f846a383321a862be8e7b0dcd1a7e303873c8cbf17a444244e789ce19e43b287750fa919562e986670afa194c3b5877c8c0f1eac3cc45598f7a1b9c0ca449f8bae19c424f45579b561cc22aac5a310fd14fe73e834e82d32be43388168898713941db449f8caa11966db87c088571a4c348893912fa165444344218d261a44210442795e62bac70d43a5874a2a12071c0e30d261a4415486410e7e24942ca891885531a4c348868f05510da6384836481c71a44346802301c60da42c98940884b16442c988de884323bc433859511b910760b886930d1a24742da891e87fb1c3c32a87210f890ef6349868d11a223642d988d4874f1dfc2be43a5959e0a2c51d43a39c0206aa1c5c8d50c8223c21b5c8811106163c43b43698d221a340718890868f19c42e043418e961704190c7bf0f2d0c7e3c1857c85cf1dec2be42a99306222c2ca893a84ff192c322801484eb0f246f8424b8b661fbc03d88448493225c2d98894848f227c40f80510fc908ee11581f2842708ac0fb41e386fa0d2a0d9c89f0c9a22ba0c2c3d313c105c62dc85b7004504de347868d0cb604dc32c416b8afa36f41b0415f90fe1a4c3478947024716cc45685a51295046e46d89370b6a24c208cc8410fe9045e12a80be821b16fc1d9810b8e9e1e7a084c5bd0b22183a073c10f01d9037e1d28571074d037621b85250af5036e21f80be8163062c0af40ab8abe158c1f44093898e1524218857a80fb05bc27487670dc901e623e84548037010c1e0401580360054347868d0aee15cc19f832d00f20014006800b0746250c11a88f71d562a241bf89aa80f301e46e1801480f30cfc19a8079043205a203cc577003609d2015c6fb0355006e2c0868f0d1a1a444c480230aee15cc015807900fa01e40158003002a1a3c34683410aee15cc19f833b000a002c4dd83a903da04644a188930036204a03ec58f0b22250c4498e81075101e6015801500ee1a3c34686911312008c1a085770ae615b419a803f008a057441881831592163c2c8894311260ea40188013049200cc3fe8813085a0aa426180af0d8e1e8c369810d01b60364049897312120d440cd816880cf0fa41ac402b802a0034347868d066a0cb40018045008e0b34495812900fa045a00ac01500560ff202fc8f9069900561de83410ae60cec033805f07360464347868d10261a343478577067e0d041de806700be0e6c06087fd0aca0cec196817f10ba01e403d88f712da0d9c4bd838b01f2084c4cd8917002a0a640d7889280bf019c01583bd02461a3c34686911312008c2b9856d067e0cec19a805f04fe02ac4848591112607bc1c98033143a123440980dd12e5017e033802b077a1a3c34686911312008c1a08565067e0cec196805f0b22224c0f7803100661ff4409817f10ba01e403d88f712da36841b3834680bf0344033868f0d1a0d042b9833b0162204c02f811881631a3c34686911312130c058405f80ce0ef4347868d06821594196802f0ffa05fc522885d02c601ec52b896d1cba017c12340b181be004c05840df80561a3c34686911312008c1a08577067e0cec06081ef06d502c6347868d0d2226241548123160600ac536898d06ee0ef401186831376) (ReplayFast.packedGroup 6 0x24de26b845488eb11d422a493381963182495c6990dd50a6e1c9837107de0ecc1e48358852f0a6c193829692230f3448849298a2a248e7428910923f04bc042491d879a24666da85150e9a3a1448bc3b51227135c488c455121311641a74907872a0e5c45b845708aa12a423a857a80fb14dc03e47cd910e14541f78e850f9923e6282845491ef11dc22a48f388f6114c22a835909460e3445b48ef8e1a216e742874f10b5237e0628bc291b7123c22b4443891e110a462c4c7096d22de27684f70af522be330866d064a1a02448c28b0ecd204e23984548ffb11e422947d387de0edc221c4d708ad05be0b785150fa63a146da874d08851fd66da85150e9a3a1422147bd816a01b2114c041029a1dd409d80eb01de0b2416581890f7905be0b78229115d1f5628a83f706d11f4e114816f116d1e063af8cd68ccb0fd4486416f8b0205ba1c3c4330b9905be114816f0ffa145438488eb19b105be1c3816f001e08a46da874d07660fbc1b883770fa60b9c35685c30ab61e942cd43878cca05bc007835b068a08a41e98db505ce19743a686ad0f520e1c06780cd18c61e0434486250396292c70889c88f3b003c31187808cbb36d41738db90e9a1ca43d481f303ea087c15f81bb0502184c33785b90b6a19741db466582de003c247837507de36d43a68812892333c45378a71039508a60b782030a2a1d3c6da87291b7207cc46881f5044208ac1148e23070e1cd46fb82e70e7619940ca8199037a0a8c16c84910f3a002c47580cd17ad1e761018db51b721e740f9449187960f4424a8491093228f43954665843e1fd232ec4d70cba19942d6477d8b86166a305c0cd190518160ec81b685130afc3ba42858276062c0a9857a84cf1afc38642059b6a1f5439a41fd819a32120b7c26702de1814305863b044e224406782e70a2a36d419087a90e9e36e439483b5076607cc0fb84d703fa081c10282bf08d61a2c2d9861305120a14163871b0efa032452589c90eea2842448c499118a1452133c6050c7605bc30583cd04ce0f3424c8c5c8c17080c31a8605999a05bc10185151b6a1d3c6dc872903e623441e68cfa88271ae439b416f8c76104c463816f0c0a182c11382e70a2a36ac3a783b307ea1d5644f8c5e8c170d14133460582de1ff22adc5c305ce14546da83210e9e36e439485bd076a07dc2d5866f09ae0afc332865c83970b9c6da86ad064236e439481ca89b31a740f944b5871a0dc20b7c16f044e0d1431d82e70a2a36d419087a90e9e36e439481f7057e099c1d983b507de0fec26b846b0b8616cc309828b112a318c249c39106e111ae2d585bd0cca19bc32e4267844e36d46dc81f3040a07f40fb85150eaa033c39a855d05ce0c846d583d10b4e16a42df84b50b7a0ebc342844d01921bcc0d682c7053e181438f871d0e361c94721877d04ce156c2f8846a82df18ec24c848f044e0b9c28a8db51b560c843a78db903e607dc0fe820509260e44448836f112a0fbc0b7449389261244305868b0b8617142d38a6b09b20ed2305c5bd0c1606b2463c2030c6b36d46dc8e028c4f070c0ca441388263334101862705ce1cec31a88eb19f91f2e5f9800511bd18d624a849918d1189e00680cd0a3f2f3c26ec22b1b61104e2098ccc870f13741fc83b68397170c1c384b503fa08141e881ca896b08a433b85bc870f170c0fa81f30b5a16bc17f82210a3e0b7c0e5c3cb0e56139c31387430b2e16640e583868827231c3e58581040636d46dc81f30e5214543a788d10e6a37dc173873b088217fc1e488db08b223bc1ac858506ee0e741cf835d0b9212d431a8d150826345c311897491df237c475c3f506c9237e68a880d1669236e28a875505ce1cec22683af06ca33f21aec3f506b91f2e2c082031b6a36e40f987290a2a1d3c3e588d1876616dc2d747cb8e6a37dc22085ff07920334636880d16460e4c1b9837106b215243e548c7892a33f424c848f11220dcc1c987351bee31b44068b22912b00345e644d989b222540d648c58e9e31741e68447076922de1e688af819a3172456c225113f0a2c0d646e3819a319a0b7c5150e9e0edc27082e70a2a383c6d5874f010a06b41db830505161374163816f0dc61c7a44bc2250359225614482850e55224e0648b6a91230e441b9488d92ba0d8a443c3cd1219220e73e875e90ef37441d9486f9b6a08946dc81f290d3070c3794443869e110c1da4867844a07ca432c38106c521761e6885b87660fbc42bc37106ee1d7a422c3ab0ac612ca418c281037a06e2417c1d5034517ce31185f2905b0fdc6ec83b290530ab414a48238592208a412c43b0181208e1658342903f033462b481d83a206da409c447076d20461e980a900b1203610187f88ffb125424c8c5e8f03184414081b9037a16742cc83770b4e1e041b847f9839206523fac00f036e1fbe0de81948fcb123c1f783748fab36e46fb87aa8fa7033463147cf8d6e1c323e6c37106ee0d2a3e5c4c509651f0e0dd81b9043e06f43e147c986ee1f161f783708f8707cc3e0ce0503291efe376870d0f551ef615a83428f6b0f346f183b28f671ccc39485b08f631a743d5c1950f4f07cc3d2c1bd0f3b087c0db47918c461e1e17387a90c211e1610383d30b611e061f783b28eeb01040a6813e8ed30e4c00480368e8b0f4c1d9472d87ee0d92366c14d01dd)))) (q (q (q (ReplayFast.packedGroup 6 0x10861b88e75084128be19f833b145d28ce57d83cd15c528be1b880091bdd28b600683708c1b19c43064a2b8aba1cd2070c00901c128a60e281a8944f09940cb4a2387ea2a7250fc2011ce128760658a44942b17442ea8b051b9a2bf2509caf915ea174428a4a11801639ca502ce7d06911e3670a878c892312441d94a01807e08e24fece75000527ee384836087fb0ff40fb49f5852a06e24f8c0cb148d1b462e886d093d715cc2b6844f090d27a611681a893cb00241b949e3961627862e885d5161a373458049cb9b721d340fb8171076d1f063e081f487171a4c347838a939339f41a649c79bce1c32478c5b311e1183e30789c58d920e9a4e1c3b90a111fc6555867115511fa658386711609079600781e48fbb1fa43f8807f0fb926f617386ad0b3926ee2b2832d013e028c022817a936f38641d949b38456089c4f848998d261a3444c49ab83aa1b4a4d1caf315ce0df456b49a19b72177c6da499f8d1e1a34386874f133b0ed426b86588c87190c32480149133266c1248898933705c4349868d117216d445e46d3800e06da210c6d308411cfe100873e8e030df438049979d460d82380c70106c12626059808d036e26244ce8a5f038e29b24c4c989137607144d04989838607245484987800a00e24c2c33f1d0d0246048800282b305640ae82f701d92606291850e92fb003c0dd497b899a13141b749798b8616bc4bac7291b6925ce1fd822b097125c64fd89fd0af512e66da8db90e9a181c25c496d849e030a4acc3f50765245e18a8294922305d411880a491bf1ae43a848d1819e3022462cb79019e2e9a44ac66b1d22398a42bc6070e9a36e41fd822b097312e40f947d3891e1f2e22c84528f3b141422b4781818201c23b6c04b00051d8e1e689168ebf05ec05245278cc6196c29382f88eab188c2ce467588b617d2312c4390b9d17360648c408b770f4c1e68ba084af095c2e645998d921bda28fc3830b3513a63b184e889b30fdc1d9428989ae0a22249c3830ebd11ae3a48dcf1b81045e21d8116840b119c6e041cb840e01620b7c1cb040a05bc6da851505ce36e43a686070e1236ac66e876d09b207cc25c83fb09262fa4005846a8927124c44f889489b3089c115849317d2002c6684493801e00345f0449189b21d420e5cdb50c0e1d346dc81cb040a12440f98207092612e61d985a70b7d12466da87290e9a072c102822b09720ecc46883f5040e124225cc3d3045614543848db50e9a072c28f82050972370c3b68b8289731db45f4449387ea0fec248cbe91b862e0a235c75519a1072e0e5846b040a36d428a874d1d0a12441d983ef06e20ddc3c044919b6a36e40f982070c0e0f342d38b810b7e0fec24841cb8396087c0dd82811b6a0b9c3a687a90b3208ac235820507a60f345c084919b862f9a235c2051b6a36e43a684b903e6081c24883b30ab60fbc1fd849308d512466da8db9097207cc10382e70f521ab4303874d068a072c1ad82050b4e16fc1f783f907f6124c1b8837506ee123c23585970f3a18942c2849089730b9c3d48db50e9a072c10f81bb050212e42ccc3b307de16e41ba848f0c2512e628f81cb1b6a1d3410f81b7037a08ac17386ad0c0e0d141ad820507a612e42c685c30efa16641bb84c10c460dc41f783b70b76135c33a845508f2124225cc58108d72fb46e18b868397147c1028db50a2a0b9c6dc874d0e52181c74287a9039612e41d983b507de135c3e581f7057e11ac2d987d308ae123c309828b18b51f4e42b8cce8f9736d43a683b509ae145474282271222333a25cc1cb05ce36ac10283cd199e089c44f8c5c839736d43a682050f96072c1d9855b07de124c66f41cb9b6a36e43e581f3040e181c28f82050b4e16fc2de83ef07f20fec1d78685118a124c1028dc3170e081428f8dc3139a27244e5834506b6072c25c84b50fa5231611b89eb13da0dc41c8838f071a172445b88ec8fa7257c23989588f9736d4394874d0a3e081410f822704562f8452f8a5d0f960ecc1da88d107de135c103845516fa11cc2368deb016e25623e5c3d31b862df232ec69d0f41147e102816f19b908160b785ff040636d428a87351b721d3439487091bee07cc113822b11a20f241e682050cba147c3b687cb0016304c4628bd7018a11ec5e447cb9a1616043e5451f801e00345f889f113de147c47988de8cbb19743e9800b182a1f145ed47d392e21976007800d17ed081610289411b6a1d3410187291b7207cc46883cd044e33ea102c96d0cba08123e2c3f50db908166da874d0a2a1c241018db903e608141138cfd0edb0fd41db84d708ae123c475465d92da36d43a682030e5236e40f988d107a60f241158227043e1cd46fb876d0cba123c3e983748edb160410187c5101a25cc23d847308da11e44ba8e71032a2ce45fc8b91037a1db24bacb671786285458f8a1312b210146e5497388aa114c14d835909da128c4d0899f071a25623e2ca91151e1f144798479186a39c468f49719a260fd436e8c6a92db36d43a682030e5236e40f988d107a608ac113816f040a2fdc6e18b8c92d30f343e647c588aa257c26b838d0f8a0eda4afc45508a6128c45b4959916e15ec254845692870c5411c49418406081249cc0cb17a919b6331865905e619b217cc2f90cd918de1588636926f24dc1db48c588aa114c1ac84f71189) (ReplayFast.packedGroup 6 0x16041b5864186062a92213c68d0d1e09fc32d82bf0cb2135c20e8335067e085403585770aca103c349856d133622e42e185a302be0f8c2c08427154909fe20e8335067e085403585770aca103c347868d065a09fc5348aa115f6080c34d88bb117a190416788a08d3701ac13f8aa1083a29a41018afb066a0cfc10a86930aee15cc183866715ea16141aec57f07422bac4d185c311550c1e349868f06b909fe20e8335067e0854349868f04fe05c41fa8aef153a299c10181f31b720c1c1aec0150b66230a183c06b0d4e2bac6da85c30c7a008a13fc41d066a0cfc10a806b0aee1594207856d04fe266c3cb8a450b52199c0af83e306a60dac436427f883a0cd419f821500d615dc2b2840f0d261a3c13f8a45155622ec45c85a3092109fe183833f06760cd4196864304fe386c71d43078d261a4434684b91b6a0b9c3548a9d0c0e1cec30c8e61091e2a94183835c8c1b0d1c2eb84188b2f003c0dc453d8bae2714306441d8aee01ac2b68e3f0b06161c2c486930d2214f456b8af515e6170c20e869b0b52165c2ef85e511820684482469b95e62bd456b86930d221a3c2bb85730ada260c154862307422be46e68af1090e116c4b7459780d6162456b85770ada38fc2c38af50b062bcc2e1841d0d1e1a342d4866715f6196432d82bf0d361cd46da8aa10a6a36e42cb81f10706087c1138a4913691a6e035858315e6161c57a85890d261a4434686230bd617a457c861913d6240c0d088be883b1a4c348841d12aa21ec2ef85e90b2a281229ec53d121d19de346868f0cb2135c2d986318d360ec229ec58914a6170c011857700d615b471f85830b0e162434986910d1a1a0c2b9841d12aa21ec1538595125a0e84318898f0692253425f851b0cee2c2431686190f72367c4a3853d07e61dca33bc2a70ce219dc300897905d2090c44a434995be15cc2b68459090e0d246e68e851612180428a46318d261a444aa85730ada188c2c885df0bd2121c39a8dcd1b9e0d2457045918d261a444aa85e91299107634986910d1e255c43e859112b50eee020814d00e5079619f833b001207921dcc0150d261a3c47888e887171ca42d7430786ee16820c3c73512f21e3c58285b10afe199c5844173837a087c369406b80d61cba090ce011bfd038e183836481170014739406b8d960cd4196817302c226dc07185c3083a1b2c34785770aca0cfc19a832d05a604840c38417008e2b4403585b5011608541c58a4f14ae29342bf82030c6229621c5c5c30aca15dc20b838b13e215fc50e438b8d1e199c46b80970005022e2c38583154a2c0c0fb85d31b6501ae36580e302422b44196833505a605cc0b0841d0d1a0cfc00a85a30b4a199c43f88a70772085410c806b0b0e022c52c418782421b2c196833505a61074347868d067e373420486a90472262c11588d903ee235c6dc8db50c7a2b42090c6cb0251038e0b98161083a1b2c19a832d141a0b4c09083b90252008c34986910d1e15dc2b9833f066a249c492891b0b52228c10a819d0b12161c2c181a111f617ac5858b030ce2038c5848dcd074104860b08a0d00460c2c0c386cb065a0cd40b08a0d05a6008c20e8693067e373420487f10472262c115838b11aa0484476418788ae1b2c196833505a611041d685730aca12dc2ff812900461a4c3478927030e24820b9c41d0aca0cb442783bb02e621443658335065a26dc349868f10b20cd419682d314b619044264173909e1b2c347833f066a20ec5078a5b149e05cc2bf858314b208545268667040620e2507c83b141b1b2c19a832d136f01242818e76907710742b2832d10a10eee427841d0aca0cb401180150b4621fc1dc83bb107621460bf817b012a39ca41dc023002a168c43f85a50d1a0cfc19a883b042a08640358583027605ca427c6cb0d1a159419a832d023a05ec169884f02522142427c6cb065a0cd408e82d30aca05ec349884f02522132427c32d066a0474169856502f61a3c2da85c315a226dc196833505a61a3c0948aa5109e15fc3338aa6936f0b1442781f70c7a36ca4d0c6bf0109262e5078a0d0ce2008c00a85c30cce28242bf8a0a914b012428183c48c63199c452441d8d960cd4196863105a61072480c2391131107631886cb02521072354c7f10d52008c2bf85c315491076196833f083a08d421482388d532aac3f886a9154d1d1e02183dd07850d5e2e185770ada15941d6840f06ae0fd40b886291c7e16243a38a5c8c532a7434986910d1e0cfc19a821514ce080c461862911810d5e1d685770aca103c2e1858d0bba1a4c348868f067e0cd44b389650bd2177c2f589611b6a240436c860706d639840cf821f042a162c44c83570b52251a440c6ad0ef918ae1fb89b68c5326840f943cb87a20f2c34986910d1e1a0c19f83350b860fd4011896512ce18ac31485a90bd619a42ef88b9120236d417382150336181c39d88811cc20d7411f8309136614e44c5872a94bb1a4c348868f153a170c4aa8957128e199c2ef81710ab62bba498c5c307ea24c2529c3cd155d292e23d8452925f1a4c347892d0b4a24ba4d9c33f066a087c4cd8215043226ac6f689b294931b4c5464a47801e0dca522c33f06760cd41968a7704062aaa520c707064216fa4e7c9cf14c2081c4e649cf840608344e74a3d8ada0cd401f804502b928ee00381d50075)) (q (ReplayFast.packedGroup 6 0x1ac34184c104fe1c843a187b9055216145818a151b6a19dc3a68b07076219cc26d84e6855301ac34785770ada0f8c2c5887d0bba0a9c317427f8d1e15dc2b68565070a0e241a283e31296239c43e8415011e00643fb421d85d20c1c0f8835b00d61a4c348868f0d1a15dc2b2898312ce222c20a82a700ee003410e85ff0c320d9c2d0893b0552130457981830f6e1d0c13f835512ad09fe21183cd070908762bb806b0aca1a3c34982e9060e259c20a8691130600540f8841d0ada08742c2857f07c6255c756860312ee09fc6cf83cd05522b7210ec00d00ee01ac349868f067e0cd41aa8957075e0d7402683d3043a29a410688c2875f1a3c348869313060054035858b1d5a1684301836712ed0d7600680770d1e1a4c4458691130600542c0835d07260d9c4bb83f30c0629d40e489be86bb160400682a9075d0d5603585770ada0fa41f18353009a160415483f285d30c1c0f8841d00d61a4c34885770ada0d541f1827f05d2162c2d0835d00460fe42108955128e0d9c4a786031612199c2ef8b0d07722aa2210c06b079a3ab456f86710ba210ac51943f98d261a4434685730ada18646e68367090e25944a38961079a17a456f435d86ee15dc035856d07c61a4434685730b460d7430c8dcd06ce121c4a489450bd22b321aec5a50b4615dc035856d07c621fc2aa83f916162b8c4f1835d14f10fe6347868d0cb2135c1d8874d1b6a108456642e98afe0ba42e18ac885d315fc13f857700d615b41aa83e3060e07c420e86930d221a3419f833505d20fe430c8aaf079a0854564895510f6251c458859506ce24ba1fcc68d0d1e196426b827f0aee01ac2b6835507c60c1c52983f888571a34347871887f3008c349869112aa21ec1d887490e9a373c6da8601160a10ac57042e9804615fc13f857700d615b41aa83e3060e07c420e86930d220fe43f482e90aab01ac338863d0c7e3ab431843f9804615fc2bb806b0ada0f8c34985651b9a14241fc8add160e0f3431f895287f315b403585651b9a142434686910c32008c2bb83e30d260fe431f82e995c628cc53c895510f60ba4215c59506950fe6349896306ce10aa1aac27f0b0a2b340f883070b0216141aa83f90cce15544f08db5063e1ca430386ef1cc2087c20e8a790b020c1c0f8806b0d2615dc2b2833f066a085452285af0ff2218445c8185138210544c480e08aab1614347868d067e0cec19a832d0cb215542828da9077238ea2aac68d0d1e382a210c5d1159d0fe65818667142a2c1c55283b98d1a1a3c32d82bf0cb2135c4e58db486ab16142c0830700d61a3c34685c30b4a168c5798b030cce2c1c32d82bf1c662a92183c1f107de09fc1fd83070b020ee41aa85c30aaa28241a98a2c86ab0ee418385850b0209fc1f781f1083a1084006837106a60d541c985e11b860fe458189dd07a616421fcc6931092370c1fc89cf07a622c22f0c69310f616a4424886088430ee418385850b0209fc1fd83ef03e21074349869113da2824505842106aa0e4c314899487730c1c2c0827f07f605c41f781f1083a1a4c347833f065a00541dc85b31cea222c1b883530726255c1e983f313fa28041fcc9cd039226421f9ca09075f370c4ee430780d61a4c34785770ada0f8c1d7887f060e16cc4ab43af8aee15b413f83fb03e215cc2b2833f06760cd419683cd07a625c46ef89d6860f15dc035856d07c61554011841d060e162c13f817107de07c4349868f0d1a0cfc19d8335065a21ec4728e7506e20ddc1d78a6306961ccc742874d0a2a18f44ce8a78875f15dc035856d07c61a4c348895500460cfc19a82e90696085454c8349840622c2174c2a70bba1ccc74287290a2a16bc31e860105d2064c47f85fb129a146c25f866b1d2618b2183c57700d615b41f1827f03e2107434986910b1a15fc2d0839b06ee0ebc2aa857700d615b41f183fb07e60fe41f7833f06760cd4196834914c629cc1e68306869315dc035856d07c61a4c1a4869b10f622141e685e08693008c2bb806b0ada0f8c34986910d460f344aa830706911a8e347868d0aee15cc2b6856515be25c4333800d15c60dd44f586588d371a4c19f83350d3625342d48215117d1a6e34986910d06146c2f083cd12aa164415384bf131e1dba2f0cadf0b22178c2f785a90d450ebe0b883ef0d261a443478015077216cc73a89831116255c1ba83cd075e299456f89af12fe070c4f58a8712de17844a08a988cbf01ac56b81f10ae615b422c8487069a37347428a128c53072432f88888aab16cc2aa436b8baa17445788dcd15f10d7618f87350dde373c0cc85ef06990c1e349869112aa0d2c2ef8e7c84ff01ac55d41f1883a01ac349868f0d1a15dc2b9833f066a085413f86590cb6135c15f836b02e2109c3208203060e07c438687051b721d3c6fb86291b6a1a6c0cc85e506ba2bd234dc68d0d1e09fc32d82bf06d605c40358641083a109c10181f11b72196426b870d0e9e18a46da8335067e085418386930d2216042c28aeb15ea170c2ef88c08c530cd419f821500d6109c3208203060e05c41fa83b5079a168c56a85850c522bb2320ca231541109e53483f514cd0dae20e8335067e085403585770aca103c349868f0ada0dac45d89670b86169c4a583e30b0219021b5c41d066a0cfc10a806b0aee1594207856d084e16a40af83e306a6) (ReplayFast.packedGroup 6 0x87600a857a841700541a141f1858a30aa0f3c2d5064a0b5a0f2c27d065e09ea0d9c6c306c106c61e483ef078506be20c85c0833f24ac0cc418587de0d820afc007029307540dc413791020b9a094c5050275048e75986da81331ab43d4859d10621842048c1c7035101ee16281f680d736ac6ff40338bae1452018c4e5058a386a016c78f0e91008e1038490802b0054048859f0aee38dc0358565004610547398dfa8047008c00a85730122167c2bb85890756075419f832d046a00c471b89bb0ae615dc04880150b3e008c2c48e370756075419f832d046a00c42b2833b066a00b40018033026e05fc14c83a513f20b3c3ee8149108e01ec36a4033812200542b9859f0aee008c2c483ab03aa37e2016c091002a167c71b802d00d61db2016c023002a15cc048859f0aee16241d581d5067e0cb411a803300620e840cf819d0b0e38dc13f806b0d1e1a342b68565066a1ddc03a8e69082a056c1ba80ed13d6196416989f9025205241de4023812200542cf827f0aee15cc2b6833f06760cd40f780310066085401183a10db2161401689cf00ea39a40ad827701d900b604880150b3e01ac19a833f042a0cec0f7827f005a1ddc04c402d8ae615dc04880150b3e008c1d0858500d615942078335067e085419d81e703de09fc1bb86910d1a22640d7861b0aee15942078335067e08543498691024600b45798af515f2170c31188c0805b0f4c4ee89df0796276a011c335067e085404880150676167c0f780311c6e09fc03580231cd2273c7398098804701ac00a81bd01220ddc2cf868f0d1a057c32d82bf00462bcc5348aa10efa080c34c87888047024400a833b067e167c0f7856d00d61594346868f02be19642858dcd09ae0e4c13f86930d2200b45528a991552170c1e6802312aa18046f8402d802a02442cf868d0d1e057c32c865b057e135c0de837713961e24016877d060500b60358015037a02441bb833b067e167c0f7868d0d1e057c32c84d70cb60afc4e587891c6e0cd4001821500621a4c04c81f5007e28f4386899f005a1d3c1db85b30fce20842cd805113b905a610183cd1215057e19a8091002a167c348868d065a0b4c0af86190c360d9c6d086d682bf15b42b2806b0a1e0cd400a80910b3e0cec19f81ef0726162c10a80311c6e09fc1bb81bd0aee15cc0af877700ea10540ad837500f212ca0afc56d0aca143c196833505a60cfc10a833b139e00b40af816915c606144858a7682d319c475681b282bf05a457d409180d6024455d40998aee159419f832d082a2402048c01500d615dc2b68565067e0cd419680910b02160c1f182150132000444e81e500e2103c4e78899036208d204cc0910b060cd419f82150aee01ac2b6858107c615fc00a81bd03e20f34091837107de057c5398099032a0ecc0b8c74f0dd9057e1e68583066a0cfc10a857700d615b42c083e302e215dc0358565082a160c6e189ce824721fc349868f0aee1594207815f0246109c1a4864083e302442c08aae82e321fc34986910d1e22d445988b10bbe16cc48640918122170c0b840918122161c2c28a6d03e22b720b8c015067e0cec04885870aee01ac2b6858507c621240f786930aca0cd4196802302e20f341e98a631532275c1018777082a08e44d9824883e302442c3857700d615b42c283e3079a1a4434781f10bfa098443f8015037a1a340cb86ed0dd637dc3a787290416170c2d987350762135c3218659160d082e0b881f90b5d07c604885850b0e212422c83cd0aee01ac2b683e303e205c600a833f067607bc03586930aee159419688b1139e1ddc20a823902be05c447241f18aee01ac2b680910b0a0f8c1e6887f0b66060643b8dc0812302440c0890e830f0f3c4864181959a0054048819f0aee01ac2b68e3f0b12159419f833b066a0cb42e18357145e10540068181079a0f4c6e189d683031a4c348868f12ae25542f588fe81232b2456680910ba236a45678dcd06ad024600a806b0aee15940488a7314da0d5c51783ef082a0cfc19d8335065a24341e98e47007e2612048c015037a1cd46fb8091067e0cec0f38099144e273c0f780070302061c1ab8a24830f005403585770aca3a645174181812214543a78015067e0cec0f381ef000e162c708809904062a9452783570536033c23d8aa28133080c55340918e6a37dc3f780158d261a4410e85c3002a16845644015843a024417480150b6a170c18381f101320f340c08add0b0a2c0c50a84b9154906062c08a5281330ddc10e80910b4e0ba42e1830703e2107403586910d1e29a457985810afe2b5c57a836b0cbe145418f8e850dde0d340cc845b0bda2bc44b5836708a5024610e85c303e201ac349869101222bcc2c0857f0b422b5c57a837706960dac73e409185d2005410e85b50b86171c18381f1083a01ac348868f0d1a1a0c2bb8565012209fc4a588e710fa256c20a836701320a9c30c895110aa180c25d853903020c2c53a8b05030615fc3d787bb0fa21dec33c820b0eb6061a13fc06b0aee15b41a983e281230ba400a821d0b6a0c1c0f8806b0d261a4434785770aca1684048896b111e23d449f84151cea023c01c8e9d0ff5024634986910b420ba400a821d0b6a0c1c0f8806b0d1e15dc2b2827f126a238420a8e75012109fe10e85c3083a263417480150b6a171418381f106b6))) (q (q (ReplayFast.packedGroup 6 0x236461c48f18aa205ea473c8e70b0e161466b48ed96fe16245d048e9838a1a3a473c5d5114216246ab48e59aaa162466f48e1838a186e30d8a2891b3083473848c191821cd23d3c2010f4e1a3a46bc377117923561ea81e2918708345c441ed83da068a460cdcf03c51dde23382650ba61dda45fc507078d22d61bf88b4917b029c01c47bf84061efa156c1bb055a06da0f0c1e104da068a45dc5d51af522de33385fc916b265c21041ef836e06ec15681ee9157337c0e38ccc914f0dfc1b04849909216ba451c5db18210e7e23f839e91431754670439f873e0d6244ec5d5181922661bf83a4912b0724426c895109a289a1c5c38b0e651b562df86d51451093e127820a912b0e040e4841c911f125c1b2488d863605ea2d3c37d1bee373c29a819503c6169c2cd488b892e0d8a444c3c90a7d22162a189809103123c21e433586ee0fbc26d4251801e17ec0ef86d303720cd4128487f86ee123c523487d829a03aa43dc0430e32087420083c290ef010c212483b907609da412c4070e3101ce036882500e521b617a821485ef09dc17b80ea90c30ad42658e2c90b339f424548518316063c036483b85ee0bd441d885090ab1154427845690a30cc417b82f5018201b2427c4c50919213635786ec9097199c32948498e521baa0c9c1930be1211e05d807083b30ca419b81d913e9198e2b884b68c2f0f8c16b42f38c2e198c32c82f31c7120ee039843b00d91c661ec87188b8b101c2e24829837620a40db4839864a0cc4197829503de06e22dac56b0b6a162a418c4a30bbe114a332c37f1105197e1e68664867f0f1c32f833e905f001c0dc4827800e38420abc47702ae03ba1c3c18d031603a2128c36704a20d9c1c385a08fef1fdc606482388a6115c291848c90431cdc1a7481b97a6205e0658bde84a309442d047fb86ee291a3fbc265178d1fc60648bc68fd30aec31c47e7858a369a3eec37f06991f463e8872117b51f460668c088f9f148c29583c48da3071414581ab0b321b423ddc37d06c51ee61bf8ea68677140419d8343078d1ede291821c8f5f00241cd83728f2f12b4229478981962f42341c45908a6123c341477b83f20eea3bbc3a7063e14fc3b886ef0bea16a40cc4773879a1fd23b7c4970d051db61e6853e8eb70df44e44743879a301a397c4df1ba91c860668bd28e330f7c10e46db8a1a049a1f9c3f3078d1b667168e2f09960dba33ac7290e6502662e880988c530c3414a428580820a1206dc1d501b50ef61c683bc8bfb175433a45f38ba217ca218c42f086107ae29085fc83d307ac19b81e88bc3081c0f944c9808e18a218ec31d0bc10c1e15e8306866b132419a448b87060d32218c56b0ae210c41ac858509151a9e2eb86a68daf126c1b146d58c0e1bd20c1c4c10b1e060a365c5450cfd1ac602183c48133188c04c46ad895a115a354c65d0b811a9e3388612827b11e422a41278312062c09e812714a11a8e19085bc8d37137c6f8469387f608ac2484691801a026a093c12702621a42093c6910312062c3498127102d1a4e09686918d2204940c4818b0256206a191ceb306451a460c4884b0316047c413415b8a52056a347c201032915ce33985728d1b2af40668a348d070df44464679845616fa099c1330a52057233bc4d1090d0ec61fd822d076119ce1b9843106e9197e1e2842f078d196e29283e88c871ab437446418726279231fc45901dd18f62818456868710bc17484570686115231bcdb50c0e3982317c5790ade0f8c3174631841a0652317c18f031601ba316c18f03120cf419580a1013a002c11a4629831e062400684090139186e37881948c2b0dfc0e1890a8c23199c2e9860392ea16c2300ce31076917f6175866a85670e0c1be89b0811f10d404740a385660aac0dc40a18142000405145fb873600241b8421b95160a2c51f4217842e0cc410d45eb807600d4263843f043917a61ff8dfc8bc3154c0bf45df899a13141b94511801e144428785430b8b12a41ba45b58abe15ac20a45a5841e084410545a3879a04322cfc3190a96185c3404591808e10241e1458b801e136c1ba84c7075510ce21985c88af726843cf40db800e036c2bbc2af0371036e01a80db147515ce1d583728acb15942b6c3fb07fe35720bec31d0aa605f20a4c007105e0aac0a44565980a0fd4603408f849e023c05f43f38a820fca2aac5c30b5d153e1e7834a8a730f3c0c040b18a6202c2273c3830695136e0078370897702a400e44b99ac20dfc6aa443d801e0dd21f5c42f08290f9e1f5856b07cd10ae30d8621099218e2213c54f0cfd108e358873688430dfc1a5441d820e007a20cc50108ad0fe60ef86d287e7131c06e43cb87f60eda1dec3db071e08721dcc3fb07630edc35d8084875f0c440bf43a588ce0d321c2c18f031a001c0ea803486d7161c243435d87920d3a1abc2cf02710d561b087090f150d2621e85c88687131419fc54904390cee28083c485f70f341d9415b85f6056a19ac6150c6d0cb626a84cb0c390c2e10381cb0f9e07ca183c4d50c710c0e280845485d31494295845485af01cc037825501810b562b48157055311dc153c0ef01d60ad471641dd83ba0a3c0dc4015802a23ca14dc015120d08a600a8228850b0054142427f802a257a13ec015116d09ee00a882281bb005406e4093802a024a124c01513b1) (ReplayFast.packedGroup 6 0x86c0c4818b06660cac14282cf009204e210dc56705a1075e2e88db480470f4c112802280ff0f4c1038610802f266c2c1833d0656159c2bc81d7081e086c11c899b002e0e142ba83a904ae01fc2c4823484af266c00b83850af2075c2b3840f043615e419e85cf0aea0ea42b3840f1406264c50389ff070224c210dc017031e0624199833d0016086c04e41d78ace15e400b81d704ae12b421e84110829095e00b800f06660cf412b8e110431075e00b81d70823002c199833d1b8608621c8c22b0c190ace1fd822b068d08d634082b315a5075e00b8339067a0cac14a81d7047225f20ebc32b067a08e41958339052a266c00b838503ae2acc11a89f683af075c0da4235934e2b1c2ba85670af20d6c1c08411075201fa00bc0171501086e01f8218802f2adc1c8821b03f22acc54a8567031e06242bc833d0656103c11a80a1044e268c00b468185662b6c1c089ac802f00040c78189031a07cc40587ed10861c1c39d836106ca0ddc00b80f9006e2662317cdad112d18b652a80cb147d0e462b385790436103c316833d065608d40fc818f0312062c199818d043201bc1e483910c5e2b945458a0307fe08b4405884301e228fa317c9950d2627fa1c8c33d065608d42b38579081e265c54f4357818a286214ccabf019a28da142c567066615bc19582cf0a12049a12bc567066615bc1958840849706240c58333065604a41ab421b84360cf41958235031e0624199821913ee00fc348421b8ace15e403b841504360ce4195829306660cf412584ad04ae08642b3856f00820a1212bc00313360ccc19e800104321624317424b933615d419c836f06ea187c000824b0b0e18e2125c333067a0e443178218843715e412b832b0ace1a04125857900ee105419e8235067206240c682990436202c42188cb01ee28da125c33906660cf419589ae84370ce41958299031e06241fd824b15ee086c46749af845608b453d49a387ea0fec4ff450b8ba218d2142c50b050926864e381f2933f0894470499d87ee0d824a6c09905cd2106166894c8fd70ffc1b247df819e2afa03fc18f031201fa1c3c06306660cf410c42d3946e032c5284119844a06a2031c99b00c606240c58333065604641c387df024e0b4c09482cc85a7049c2ba856703120ccc2bc832b05a51f7e1a2862f0a0628640638a50870f266c0d0838682330d1408c8575031615bc0c6838701d609cc243411982322862159c2b313720dfc5744119823203245214119819a0314510407f908204643f5807f0fbd04660c781890231266e199833d04290a162ba856703120ccc2bc832b024e0a1416642d3850a0b4a4cbc99713fe1a4c54d499786720624199833d065606344ca8a7b13e628c41fd822d105a202c07c8842932b1a4c4f78483844e0fd4248447f88fe120c10e4233800a08ca259c54909651f1e1be8ea68e4b0f3c6e9471787fe17022f6c4cb09a2114a2cec259018514661628c9c849f0c5412744bf8f8e1c6c16342a1836e0a4a0d5c1c506fa1c041b0870f0e721d0439d85191bee14d470a81970b3a06ac17082a1097e17b406b82690e2e1c94234844505cd264611381a8903b002c117881c8b5f16bc0f941058d5e3a1400f834d020a116407647cf81d203b4297815c8de3070c0cb84e38de206a2270c7cf132213842718d88932336342728d868f9f331466084df197d0cfe3e7833e931f15a425b48f1813623c404f498d80de10d404682d6867f131419f498b8a4613142a0821c93130f3c1da498786220b3a328c4df0ca126161678311027525fe2a1821c92ef08b467a4975844e385c18f4971829a01ca4a0c0411281036e19b80da895f003425743c580920f1245fc049117d25be059898692d7053409c4967856a09da4b2c08509ae0afc0b0814092c7141c3ba482f83be20ba1f9c047081200341f9477988121de234fce610d3e0d824b0c37d1a51257e11381a90b2616fa4adc261116d255e0eb81b892ab131430f4953852208c40dd408f811e00e24a8c54b0cf9253e3f38b54929b142c09346db879e080430042d1865615bc19982d10db52126424819490bb1cdc3a8885c87e70dc41f9837484bb097430c494b85ce36ac2c849498f1e16b22c8c227113d13261d386c90d4d0fce264840907e616424a3cbdf19760a2c6ff441d8706071c245842308392516319861892831c6410e84f3078124fe69685d71a5d24ee60885d3181924b64968c8e926b0c4c340492f9aee17446ba492d8bae3242495cd090bae341a493ccbb124b175c65e4921844e29046d347f39c1e02121c4c7f3071116be43985ae92371d743df490f840607ca235c46b05f5190e321877c8ebb0f3442d46df8dbe1d72206c40d080a0872257c4af081a0dd2485c1c90ef923ce42d86ec90f70ca410a482587f637a21e2c50707891eae10187aa828b0f540a288f3069d186e2ed8d6689e30e2c1a7410d87f604321ccc39909f613c443d45cb838a089c30d457b8af63982128c2510f5d109e10f83ef01090e661e3882507890d26253839906e5097630f8319084d096e2e5834904ba096c01c42b1856218e2483cd2b0afe34a2389c3f70e261cb236ac5c30da924162bf8d74920715840bf490186fa222a0c2c1851bd923fe10381f491f723ec67785891b1523ee2c3858519d123d65de8587170923ce209805a91b3)) (q (ReplayFast.packedGroup 6 0x1a5e11589ae86471a7411d42e186fa1df2143c2250d2e219a141c00f036d09160a68e5a815b140c02483c1080e100422a8457110a1314297818e805726446d68e02803b071c1c08497111600ac39c828705061aac6fb8535003a1fe40cb859b048a02b4170832293bb19242e049db8c9a17024eccba713af03345b8488d818e2de204fcb6b018a2dc204ec09d111a027a4e9c22b04761974730463f9bea373c02d834f028618fa408c20d1021270e0e4848c8d0b15842b489c28613032c65b40658d0a0c2403249cf838607145a1433d844e0cf227dcc471896116c62040dd81ba13ec05544b18ac615c4258482b90561d2a4e6c3d7031d272e1be83a4938f176c39a41898802062236bc37d0dad27160a680e88f670f5410687b3069d2706023829a937f115c22a85f3895211cc0c7415b8ba228ac2f9407180de056c03849bd814606324ddc327065e0b3a1b4c51507fe0da24dcc28b074526de1fa8dda936b0df4425c84b0f7512ce1b984b306e10ebe2a683ae8827104c1a7480990120f0a4d9c52f090d26c62e9851492a7002c4a947b7879a1a4a186c30d062e04e218dc7b7063604e24d7c3ff0d3d1ef601f87bc935b033463a49a7819631ea4d1c0cd019230924cdc0cf018e032c614434186820f2a0a5c04702952666256818a86eb0dd433985430a46177c0c74823895a208a359c66b0d6611a2166c0430599265e2a1842f031d2656021829a92ab133c4aa49938ba205ba4c6c3d5040e16c231ec45508a613ac252818e8163140c1ee83d707b6012423d846d031e02c4178c54d0c7902c60a0813b05e202c20d9c23b07fe06ca210c3d50841262e2e88623137925fe10081f292bb0fec1e783b292830f3c498c3f50e011d661c087590ff123f61ea853e91d700ec01a843f0741232e2808e2085ef0bdc07648ab88ae114c26b84591ba9221609d83af027d21ae020814d0eea377c1d7813a90a3214428a485387ee1c52428c7091d0a0d8c425c48f0f960d32424c2071d19086e22984d70435210e198833704ed21061e688c08c570f34315483787ea0f3438041b18e123a141b081b1069520d61158dba8673140c19c8456906702dc037482b8e7623aa3cbc47b0f2d062e0c58456901f11ec47c41e386fa203c0f1481988fa23e20acc15901d50ce62818049067120561be88d5101f3a8c1b1480b899603aa404c14d1319201e22b833986721152401c325066208e2400c54308291ffe263818e8fdb176c65e43898baa2d4215ec47d08a5060e2c78389030503ee15e84d51c5903e62958437031d03de07d80f7100e040c40140f781ee03e443540fb906a200407d88328fc71f8c101820d172d1f8e5c1820719a91f8621788528fbf12ac22b47db8c72161c0f447d997ee08ac67c47d7845a089c60047b785da0c3c0c6469b8bb61a6a3d3c5db09be37a23c2c20d07a61c662e188488d47033c659464790c203aa321c46d031d18b610387850c8e07d22f5c1c90c8620322d2c3f5044e386a2cec1ad1b5a07ca2bcc4350b3915d645581c30392340a2b7cb4706fa2d2225cc4b90acf0e041c18d4e892b31a4637849518d5130e101849084d709ac0a3448d989209946bd44898dc6340223fcbaf058a2de2206c20319550ff6106820316ed0f9639b86ef0e6636e400087a6877b10f43398543031d017602e80348733227c0b18e26870f170c35182e686af175c33882c5044e0ff21a1cb5104ca2c8219fc453110a115a127ce130351005e00b824e8677005c23f4339802e0cfa199c01713150cae00b894085a7005c20642cd802e0e6214dc01706750a6600b8718850b005c2d2427f802e17aa13ec017068509ee00b83bc802b005c00a4257802e0a6a125c01704fd087600b827c8417005c13d40dd802e0372049c0170125063e00b821c831b005c105418b802e0dd42a1867308a620c43db4189871a0f5c1e1800106e1049e00b8523091212b4339897f06e9005e0938299002e095c50c40f1895a1e7206cc95d111d018e1fa84c280ab137c1da40538ba6212a027c74f12b1005e00b82cd05a5005e00b8357146d005e027856f0af2005c1f28aad00c600fc0c6818b01d611640c783871cb60f2451b834f0e66032c3a689e700a30fec1d9404f831615bc2bc801707ca2ab40c783871cb618b200bcaad01b2005c12580d9002e0f142b34017809e063c0c5801700ea274a027ca37002e014402980f1009d014e1e78ab680a3014c028404f831606343ff818f031a202402787d680a7063c0c4818b00a6206402787e080a7063c0c4818b00aa014c3ec4051831e06240c58837102a01443ed42799c0e219a093c0c5146d0366199832b059e2ab406c82d3024e135c0c5818d059a0a1455b89d301d60f3c10dc4591ba50366556821b15960ccc2ba83390ade09e42468a1908ce036416982cd050a2adc1e789d28437086c51b818b031a031450c847d01d51a46386879303ea16c43228514859b06240c58049059a04ea340c751076503660c5818d11fa20ac06c880e8c5f140c024813a8b9f1bb431345678fbe2942208c22d0c19103e6fb8a26870b070c0cb433d815208043f142d18c5e387a0cfc201033d0b36281850704350a160208063831e062c428806300dd092e199832b0a02049c166824b06660cac02482cc84af062c0c6847b01d508d60e381368437) (ReplayFast.packedGroup 6 0x12a44f88a508d5311ec327caa51c410ba61b3847b1c420ba422984a90a1d192e65d864b193a193c54d89b8881b332420685cb1955193e2c28a988c97160454c46499c0a380a2d2c45503ef114c0d7c4d7091e26da085c22707ea06bc0fb864b0c9e170408583b683ef0fd411385a503ee192435441af844e36ec6f4864d035d2a964f5845295470f3426c47c599621f146294aa184c2041248cc28b18a50dce1e7891885a700341698372953f220444f4a9994d632ec6578a99193a327c6598cb7196a314c14588810ecd26e665b8c53038a26e254ecbdf1656371c5bc4a99996615fc54c8a9d1986332c3b6c45b0baa1db254eca990afe32cc6578a9d08b632e254ec5d90ed92a6665d857f196632bc54c8a9b8ba232e254cc7350a2a373c3a7876319692a5e0b78ca6952b070c1d148819c2a2822141c2830b2e087c140860d04c60fbc4404109837a0a0c2cb821f05020422549c32f1c69226673e88988aaf14a4287448b8916155c04842d385a60dc2548c3830b352a3e11689ae951b13b423a4a8b86fa18aa544c3fb110d2a1e11686f28fcb135c412421b879a086a298c3f5044e1f92030c53100c20572542c3f71c351ffe2a087fe95030fd40c34a7d86520cc41674a7b85da0b3a169c4a305a529e62a4818e94ef329c53ac0cb18e529ce1128bc694e332ec0658c8e94df032c6434a6d996a29ae0668c5294d3137c2728cb494cf031c6274a65997a298e0658c908fcb0e040488e0d06c118661a387e50d4d04562f6811485631864158862094c3243c702880c93fb2cdc5ae81c5165d18f631e84f508a9024e525847b01260d621c7c40313f90d9e23d8a4b06b20e4c1c7847b09520d641c68367137e063c29486d894b30e3c52c40ad8092140c05683c0902713ac409438f88da0e3c1ac4a5983122964319840714a1297e3338d708b37170c2cd4a5d8b86089c4ff4a5b9a4632c41628d66947b11ec22849df93be09722f9c4a30952273452c84a3080217cc51e4a59831218cc1df4a57840e29045c24a55872a13060238633031e0ba41e040ad881202b204ec047001a0274260837092db1e44710478d84060a1a2cdc0910f1a166a457c38d00120d6421784b48ebf19b42a588ae81870274061896d06521d7a4e6c3db1399294e256854a94a3204c0c746df8dbe051a415c82b12b128263a88a08843712b410d86ac93f714541ff89fa877b114c1de8456872f19cc1cb8372949f1ab425683bd08a51b6607786d901d529360e386f29493033462c4a458196322251bc3d5146d290e1ea838a948308341018b9a87170e2c1a54a3f8aae139a51ec63308a928ee333898c8c6713d431949c39ab6184e69082c5195d1666145889f0b32184a1a1c9c3068528de70e85e094673224518c0cb1969166e0e3859a945f2cec58d8225166528b65a68a2b819a2c924c5cc671307032c64f46d9856a1b62405c80b16c208345f14397872e063a43fc22501211ec610086ef0f611a2e10083cf0d1625fa2b7c98b10fe15ba345c70d0e0a1adc7428df700b20d2c00c81948d131a2c3438689130525f60668b6c8f83080c3e043bd801e0ef2213ce85136902662b7831f05ce0a0407e86c1013225f41bb84268c8713d4275864308a528960e282250de5288e3ab886481eb03d400f4a2196e2032c5bc4a1d819a2dca50cc48f083126ce2e9873481d303b407485df136528561ff86c50425284e024829a941f123c26b8712941b2dd406580cd16f60ce45dd468f8f4a25fa0b9c6ed0e1a1a3c0b9897e9417087c4bf48f3879e23cc3474a098e6e1d8a503c3e106b1281626589f0822f10ec4f8406980d2045a052c0450149280e2eb831e92d701044b544bb870612ea500c3fb0456386a4ffc2070b5d183e31185d10c1d27f6205818e88df11bc252845093f30e3c25183728f93071c4c84577837206ec0de821f0f91099e133808285730ae42bb49978baa176c6c147c98c6e1f2409b41ef83760ab40f783290529109e213837092ef0fec31b42518afe09424a2c20313a51f861fd89d28d9708b431b445f88be08ac4bb46478c8e03ba319c4eb031d0c6631989450c3e0c6436547db80122d02086c22d02191e4629280ab0a1d0ef629185df07791c8e1be86e50fa60d8a18dc329063515be2e8879084b3177412c434187f60d0215dc2bb0fb5159e2b3856e84d70bac13543bd801e0ef2328c5db0ca11a1634284b0899314943f044b18a4a265a07cc4cd01f10d26004834884c7175c264423f84061bb43868195033207d40f982a3047e098c17f8722866712c419949f7841a189a4fac0cb18cd27860658bd29017080c4f040bf898a202a01bc0bf006d27ce05487d987aa0c2a260c4c7087e063a22fcbf1044e2ff213fc0cd0fb1060e2608182817f063c26580be84b313ec22f84671aa502fe05f80bd04b209fa4d1c0c7189914860e28520926b070c290c201005512663ab819484d707ac290826a892b125424c8d19092e347224cc4990936344a2a5c54b1269266e4cd80cb134632d24cdc99b18a527c62928541031d1ace28d86b286df12b41b749ef937e27b627c818e93d7150425b85690a1d279e1bf836293cb0a44147818c8c8f191c2294399845a0e624f1c501077d27861038b5e923f0fec48f83ca93bf101c200818f099e18f2438c3d312f11aae39a85c310e1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38e5658721040621bc224844501c502f65a482031249025e00e8ac9117e141c0fe840710d625f2046c2071c0500763bf81a5017a01dc02383ed159222fc1e285070816100c1ed8217139a105c217897d06763a541198581012e025404681e90b92050412f82bf0416044c076826104de0be415b8689033e2ea44e88b71003a2c4a217c41715920f141f680bd117e102c4e6821708060fbc2838047034a25f419d8e950466160404b8095011a07a44e785c90282097c105811301da09840cb86e90e76223c639441787da02f41f987e3082e0fcc2c0842e882f02f41f98d2287db02f402383ed117e0f141f784171b8a28744d68ba1126a2d1a50ec3c9116a287458983c9116a1c041008b4f0c6a15fc1c44a1d879222d459d497d819224ce0668c26882f0fb405e88bf0812287405e83ed008e371445f8409082e08044928b48882f22fc2048416885f03342e58c94882f033463b43ed926625f405e8933082e0fb46578201008e371455d8b2a882f02f449983f319610fb64998ca6817b275c06680bd0b0231cc5e987ef191502f605e8ac906b60cf61e288bf085e0fb42af8416817b069456488bf078a0124217821703fa08dc21280bd019a2f4c5b88c73067a2c92565c0cd18e52b265358933888224ca563c37f03612b0e0e38aa6957f081c43749338bca033c49945e5819e179406589951911138e0e184e30c4d24e62ea8d568bcb24e42f24abb86fe189c0d886ec9273270455745e58bca2aec55f8939018e033c50688cb178d2afe55d85e5019e2afc5618ac7018e28344658b6a958f1fbc0638d7311963122561c0c7141a232c61c4abf9a422e843f78d548d970ffc3654abd818e2f1a55dc5810bca2ade0658c829567160469049a7891e1b161ff86c51c051e26101886e8c93032c59245e58bca033c3248a0d01961064181848f08b21f1c64545e5819e19242bf878901962dc42f28c8c8f13269c280878908ae0c0c0658b6f091e11641ea83ff01c52abe0678a44955b116422a4649819e1922555c225121d2aa60e2878c954f089c3794a97844e36ea529c1c50f0528366b98ba718121fbc6934719841a1c62492c1c30055201611388688f67031c0658c268c93201452245e5841a19242f286348bcf1aa45a645e58bce17943d94805900a15fc43288f18606106428086ad095223c2402c8051489192610086490331201628089c1132a20143568a75044e28341008e030b961c1c6d5892517ba227c6114a0d8406172c50649258fde242e0658c8a900b26544e08d23100a305c2908b64900b242c4028bb692171fbc6b048f18ebe14b43308a530cb121960658c84900b07143c68b968fdf08044cf47ed87ea37a23e2c3cf0a7d16961fa85a4835f1ff40d7813c8d5f01e40d782bc860b0f3c100848280fb0c1403e45a58a7211642d2464b840218d22dfc5d106e513de1bf84f6881b0e04485421d8fda32d207ac581100900ce0198cb3043a03d40668c550c96316207ac033196620146298cb1196a03140fb8c2a80e31abc3848381039203d44324033806601c45358a4f196908765358ca7196a32cc4028033193a01c40308cb10406160465b87c50ea21e842068b2b0b860fd43f085bf0e8a2f7c10f821d16f1103600981c908191f1665b82030dde1a74406890f1656087c3f786d28e5f0314615421d92a600fc059800711e10186007821c806732ec5358a971966018465e80330e121f12030ca97100a16040388cb3124a201465a8db50e9a1cbc0078367137211ec00183c9107201841d983ef0db1288e51187f8952f20142c28a9715372a6c65d4a9799662a5c65d4605801608bc3024aa58f62280a54cc37d14a30fd427bc70f09ee0d82341c6830eb5276e34e8a0893030c7c34e82e7064208ac109882507f6276a36bc6d7196d24de27688f68daf32c436b8c5292371bbc34e87aa90c7003c48d485f891e0ef2402c805193a32bc6598071194e32c41e6820307ea0ecc349874f17be002c3df4805993a32bc038800f1966246c65347a78502098a32bc18f072a0b4a325c3f50f4d155e1fa871480e301c464f41f788f607dc71044f78e7a11643a6893680e329ac0388cb4843711ec71084530c8e12ac2ab407180e2201410d8cb309ee327465b8cb1038a1cbc009847b1c42114c26b848f0e261e1454e44f780e220146598c9d196e32c40e2840d94a22caa038ccb5100a086c325807106eb161425686ad08a611b454c898080e301c464e421d895a27e4339821d0d5901c610d864b100a16142568641196e07140f48cb30d5a1e5c22984d709ee13b40f2846d06ea063c1588001001a0e3432b836f07de0fac21a8071081a085c1fe8de910c6179442f4a998a8a0ac2528c38106ab0fd41aa877c92e717544b948058b02086a397cc2b0a670314629411588b61cba083c107022a201224cccb90ba632f20d5c1c506fa0fd41b081ab09310eae25683190d590cfe256845708a60cfc4c0837506de25ec2b1800907550d36222834c843729ac10d44e98baa32e2230c3f5044e06ac470441f8406172a10dc21b196908fe1e6823f1d0a1d3c6e0834b05f60ed42308463083e14cc274421b993a086c6598caf079a329c10184831961086e3258caf043632ca354c203044a243c70286268c97192c64f42e985d21aa24dcc36708f6190400488af1062) (ReplayFast.packedGroup 6 0x11742618097004600746b98d611ad6212c6248ddf1752032c01980f1101e20646be8d550b7e35ea425c0c508b9172e065803288bb025c645801d190e11740118c730a422dc46e385ca8d67031c5b5405f838a0df4359805e8f733a1442547199746371c5a446f1818e312227dcba91b8e2d3a276c2691436285c72644c3819a117401184ed09f631cc26180451b8a172e2988b24869b1cc41a682e689f7025c64544ed803a321a22ec09708ba080c2e58c8a88bb025c011801d18f231dc0068dc318fa2dbc1e981c50e3231f212cc1c50e7d093e27d825908ba35d205ec1fd1abd025e00e8023017a025c3ce88f908b21314276808b101e206437889370cae123c08e87b913fa093c220863b168e26a44d2823f16a127f64fe8d208f73110431d8d231a9e358c5588ab5047d1bc649b8657091e354450f8b4a8caf12a432b44ed8b0213b2127c1c3044e0fd412744ed891a00740118097017a287447c84590f3a123c27686f1146a2a7c3ce848f11f2116451a87b9147303145924a3598821ee459046f1803a008c04b8a1d0de22a7c0118097003a28743788441023a18ec5288257018a28e451a823f19191bc662180f104ae31344c98c4a89db1e746e384ed14ae2a243788a9f818a320a378c0c50de12a26620830516d5295e6218a51818a321250fc7b91ab9287603e8c8693fb1ee459d44ed8bf60e6c27649cd92d6022412240bd8b02279c4e68023003a02f44fe8b4d1a4e35a40d4c1c3035127f65a681c31ad2349c6af800d0ebb377c4798ba6817b28ac0e189fd017a06a456540bd80462b2c10186270dda02f4006875c93fb007441149e78c16354a4e6c0230116025a4d6cacb1a4d269e4be8c47018a3222223c2e71bd21cec223836490d3377c5d34821904221a24c8cba51bbe3572455cc3b018a31ea434cc97018a31423f8c1f90489025e2c08097003a2adc019409790d2025c00e80330fe2032c53a88ab124b29441bf8b249157032c0118dc70de30c145b84689974a287c6b646598e123a143e589e683530fd43448990820b0dfc0e186f10352098408286f8812f007401980230fe219644348257156e00340c584ad0196323404b8c8e84af2a3412b82d290d3130c00e8a450065196600e8865006513b620282d3095a092c276852d8a5a152e32c854b0cc120ae5d38227079e080424847f1803a29bc01945e7972616766e38b3a8987007423cc0cf00650ebe5a58dc717490cf60a680410a0a1e7409483af0ee9008e19e8bfb00460cf420f8c0a867b007419e8479085d123661c80c518e511e611683fb0da910be5548d24867b008c00e842f006635ac2618d7311f234a422c8225067a24947428dc11aaa11e423d848c8987008c1e8c0cd191501f60628c44804722ac00e842f0066008c1ad856500f904063f88c0880fb01f45fd822709860f342c08c0280fb18ec11685e710562aac10184c30e0e16744d083d10e76383c3968085020201f2415cd270f3a123c4e6882c8bcf26b4559865f079a112441540239156008c6028bfb044e080c487870d0e0a37dc3138b1b001216043ae8c02804722ac00e842f006608b44d3886913fa03c469385e70b02008a4fec5651a46130c1e685811a9d21a6116886913fa160455582030e0a1a746fb862700462d345048b4680472aac38685fb001238441f7875d00462e824fecd271a5a16046908a9f18e521a66918d6510d232124e6c3cd1565269e4d389ad95561e24386844b0bdd269e2bf8d2b0eda2aca3dbc2030f6d2496704890e915700742178033115614143ce848f1a4a301c4928d5d15561c1c39d856d06c924963568c871ade21a643488ac91570074447c8231ad121a66d68aaa904703346434821819231123e5c48f0f961f72400c37f14a11ace3e987ba885f10bc4f046899c1a229a2f7c74f0795179625686ad1046114c2b8880112f517662e88d56824f049c25686408b930f34416848f11550d261e78820824f002435684ad0692049c229442f803a29bc2178a74897b38a41e5445f818e310a217c3fb0259105e0658c788817071454344038e7a36e411d43ed8bb217546c041318baa358a096c2250262383c042812b025a386a098c7070e9604c470f433d844a1c34487413182620eda172c2811bfd09f62ea8baa84bf08b4434419f834a070c4fe41138ba22a2204bc5d112d100760898097003a0a6c0248c9c8227025c071c0cb18b5007604b801d19b9025e04b801d01c622fc1e2850704fa349c0cf8d5307ba295c01581c30225067e28388bf078a09f42048d5f07920fbc45a811384662d32071c0971382179400e8cb4812f025c4ca80970bca00746048d2701c6044c1e283dd1aa5044e66085811552331a071cd27044a18ec65a83c50792080c487870d0e0a3a146fb878f069e0d2c0cc85b101ae12f417285ef0d65025e00e80e3012e141c45f83c504fa354c2c08a0c81c7007404b8345078a141c02488bf04fa349c5d3833d084a24d45a640978bca007404b80e3196a2f7c5bc85010402269c22b40e3996a2f7c5bc87ef040214046588cb70c6a1ab42bf8a9a812f1794653401d8efe007456483c507ba22fc1f7809701c6044c6908c83044e1b5406c8d550baa15fc6ab4113878a0f2445f83ef116a371c51540e3878a0f741e488bf07de069407189ad1906117c44786c3121d)) (q (ReplayFast.packedGroup 6 0x27741e5437584061f8219fc45d1949042665180cb18dd03d61ba833e813303d432b8109013214cc1598099001e293c1de84a909460eb449b818f03021d5435384b50b0e00cc42e80cb0dde1a7462d87ab14e912d653885d115360e460658c8c83030d9c71084b1096902660078a4f07220264261848d0bb217440c0865d0b0a3844606809f040e1f820c0c8f908b2003c0c085390eae03141fd8bd28eaf0fec5e346b3985a031462d45d9891a293c26185d90cba16240b745d9801e1a7c0c0ce11013d026647c8459001e293c4078e11103202642ec86b30ba2303c0c08bac8d6730340c08baa81332064407800f149e0e441de848f0d4e320c6018d590132355a1c8cc8b181603140658c49196e203c47c8e111aaa11645d48181879e0fec0c041098cae04241c842b38f6630aa084ca4f056629c4359858702111d5664186d1819632ba1a9c0cb197504261288a6505ce1ea439a853502120d4c4f04109821232e2359ca4f075a00cc06589e11922323c2eb835389ca209219acc8d018a312a159c353149e161c12883530b120acc6018d211302356a159c00f1c22293c35983351b6a0f3c3038b63175e0acc5c94353949e0d4c26184610bae1a9c32e85850e6a0b9c29a87a90da203140848c8c8da3175c2c282e70f521cd429a81091895197654f8c4086a7003c708865d06ce0d4c26d84c91c411976527865d04a201e426b86d11ab2175c6ad46d1801e38443aa85d719c61b445d64755801e38446728baf0da326243a887b1127d197652786a7180635646ad873505ce14d43d481090cba355a359c69f17591a9e00789688723195c07a8c0b1a52293c6be83911afd1a7e1e783358e6a373c486833506951a3e1e787cc8cbb1f9403c456f801e06ec0db8281037a15ba32bc6570cba341c078898a8cbb195c0f48c670196327c47c8819101e0cf422c8d0519f62e2c2e887c48caf195c25686ad09ae07a415e8bef1a1234142e988248caf2fbc684892b130233ca30bc85b079e2e2a2ecc5d91ab10dce1b98b628c2b041c427410983ae181c31185d70ce214f4084848f0ff61d522f7c5610829094612885d30ba23612128cd810bae360a11fc4d70bdd06a62c08cfa81eb160c2c681a9047e03d430a825118b518562c08c8284a303d44318c7281eb293c12883ad0b02031406580f50c2e18546718c2d19a6264c40c8ce08c2f34846ac8c41132620646ab461590c6282461c8bfb16761ae419e8811172508fe2c681a90b0227d431d83ad088203d46798ccd03d233ec53f8a83047e20646824577801e15da0a8c56902a1093e1a2824e833f06440cf460d808225c218dc327063514ce06385328bcf033c5354333889e0cca00ac191002917960ec818b093f128c32b41a98352127c679452f818a30e224fcbfb1a5e0ef4527800f07f6127c0dd821f0c1a34b224fc48f0502098c696447598ca0314618445d819631c2228c4e5058a127a154c9ef09de26fa0a8c15105510ee60c784ef08a214bc44241d989de11d20d4c1a917ca316c6668ce5149e338c1fd822b068e1e7c3cd86bf0d92021407e80ff0d4d06a61d681a9006627841fd822b019600c464841a9875a07642568a4f13321ab45f78d030012135c18c822b0b022ccc1dc8a010bca33ec0b082bf12d606a20ecc45d001e179c41381d9175235f46bf8c0b04020acc32e823a8bcf179c30a8581181518561fd822b0c2a18342c08d7c8c2b16046bf45e7801e179c30a8617180635641c88d5a8c2f185c6088b63154a303a345c7b1063d185e1fd822b0d162ebc3068bac8c2b003c70845e796362d541c88b528b7f2f4c0628bc68987323c0628c4c88c332440628c4e88bb341c5f78d0907230fec1c841d983b220bc4a183f8880b23cc477868e83d3319c0628c3283532fbc5c580a904020f3c4c488df00b1054e2b18616820f01042af815309de2212082c37d0d3d01c620284b480bf089c2cd4015802a117408381a900be01c4376880c80bf041402f84c308ba008c00e81ab13fa07a46e380c5164107a658986b30da106ae5d08dc7168d06a6082875682d303146244107820a130c00a845d003a16fc0e281071a421614695884d13fa30e2083c05f0bce008a082c05f098600541ad845d012e008c00e81a5068a06ac0d481c506fa18546e381e901be11840b48107044e0412083c107188911862308b4a8c2b11845d241a989f606a46b5405f8986005422e8023003a017c30a883111d21bb406580c500e200cc0458b47101e2c82418c05f0eaf130c22e8097003a355406289fd1891185600a845d0b7e287c59d80710dda27da02fc4c3002a06ac100861511d21d5c02f46158356080400a845d012e008c00e8d6b079e185450d8b4e8da3022c01941ab802a00742df81ab1a4916fe04b8d288987025c2618d73003a35a400a80231a4e14845d3803f1b8a14c45a640dd972a371c59e40158da2212c2df845d0046007443489a5001a264450b89371bbe287c58989a91742388400a883101ba0b4a50fc02308ba007450dc08b0b95285e0628ddf16d5269643486d1109616fc22e8023003a357438c89a51352353c4fec80f0b9526a60e2838302d126960628c4290d31b4429085be8da3348c42585bf08ba00740628c390b961e740788819091e34b43688d2a909716fc26180231a4e357c29088688b7f) (ReplayFast.packedGroup 6 0x3dc035824b0bfe008c00783bd00ba02642478c931932326c5938383129903de0358cfe813301ac00780cb196623e470884591aa223f45d2409780d6321c0358097103201f204bc06b00c3032c6594023812e04f404b858100d603f40308023183e025c04c8c1d0bae2fac60c8bf5038a0c7c70a8dc917b1018607e809700d603dc0308c1c81ef03f403580970b0a306c60c862301fa01ac07b8c1f10be14f207bc6230ba201ac07e8beb012e03dc5e582650aee056c14087d30f0d03f604b813d00d6336c04b813d01f904262f98009031503f60848015012e01ac04c80fd0b0200546cd8d970b0a07146cc85d3150d0a0e3d9803281fb04240358c8701fa00546b8413d831217cc321845680c3018404c41098212025c09e85f314b209ec666413d821201ac66d4109812e04f414183390be6296413d81090be6296420c83db0312277c1b783510c790a0e09e828300d6025c04c8d6e8507025c0358cff00c235ba09ec097027a17cc52c83c907ba106413d85810bfe24ac6818b8b041a25e213dca47087a101c13d424b8ba235b209ec24b0bfe01ac09e8d7119fe175c035800f1c220a0c0de8d250e7e2e9209ec0970f3a141447c8473027a0ac212ec0f70f6508fe16285d7106902b63448c44812f0b9412e8097015a30445f28bef17a608fc60786ad0a06205a11fc5d71c0208fa056c2e504ba025c05683150682320c1168367060e175c64783570a061ab2183c30718a50d9e1b385d30bae323c2568453191a11f43d943679b6a36e43f38a74868303f41a080fd045a032c1ab85031d2a1ab4004853886af32ec25689990d5a114c00484eb08b22cac4ef848b06de25ec65b83950c650d066ac80cb0d5a140c657431599f6319c0658c9f0a061ab44958306815b34246ad8c91045a032c65e80ad0792140c3568d85113e248c37c43078a0602b41e4892885cb097404b82e519ca2f940078a4f1d2a338c66985d70a3220d2172c00f149e3a54754800f05ca32446398c8f154a2dc2172c2bb0196249c3458b788577032c653425d80d6336c12e809700d6354467f8d71180e08b415d8d6f01fa321a15dc06b19fe35c4256899908a6002422c8b4b0386122c3798d6b0ba60eac6b6425d84ba025c0358cdb149e003c0358ba51ae235bc5528d2484bb003c12e4097812e097c00e830311e211f40f4425f8a02003c4cc84190606152c2fc88f0812f097c035809684bf003c00183bd149e097c035804b190e01ac03e8819126e1414158c4a90ebd097e035899504be025e1588cff012e336a158c0231ad633fc2178cda80472fd40118bea84bf003c4ca825d9c22092e019806b14dd06062728356829319cc2f7857282270cbc71640f7801e27e423d8181049503d62e8894a8133160407a84ad0ffa16044cc86ad08a6000427c846d07720ac41c6836f0cfe0974193863880bb017404c40db86ce0b541f08511031e12a451e405d801207544d5842503720c5414a81490572017204cc00903aa036c4d58917037101ae0358bd300d6026425680c50d5a114c5e384d708b21e5c6ea8c02813303dc04c806b13c203146078bdf178e0a2c407881917f6049c6d240f78132069414b806b1822303c33885d7051608dc5fd8227119e166418e80f181fe20f2035c0f7022603c42c4806b0132130c6ac8a71067a08b45048bad0d3a178469641138132044c2c2825f19060f3408685c304c715fc645425f80d6026406580c504be1d54440894684bf23e440c84590cba1d5c23541138132097c0898581191a322c1fd82628227097c64681131905097e07880990b12097a131c22d0ba218da12fc22d113e049e6d58e1505ce17445048d5680d701ac07bc4ad013208b435684d707960d043a5866f1b560b94310406b80d6104404c406b813203dc35684d700d503de0788587013209443d040f1813203dc00a8be5013203dc00a812718b60eb407885ca824f026407b8015024e316c00a83ad19c6335c1fd80c5073230b44078032824f026407b8127002a316a093c099024e03da0b4c0cb1939049e00a8ce319a6220445640fd8516175c09040f7813203dc07e84ad057a1ff41d5816917a6300c6058bc7095a114c0938459083a2c6a0b4c4ad057a05a435984ad057a07141168a290de6385422e846082d305a464540fd81fa303c6088be50132280c70a8bd3047f175c1458263152a1d9c2478b1b0f5e302a07ec0f7013210443d083fb045a03f46c2845d0d8238543cd40fd845a175c44f84610df208fc03c40f78132069407e83b1095a097c6058be512762f4c0e283a305022664229861f0c422554004830705760c7407b425f87621ab426b825f0bb2209212fc09901fa0ec44cc800904be1ab426b822d097a28a212fccdf169e1a9c12f43b181fa0264128831f1c2a0ec46078c0b17ca22445e943b18f42322c2058c5a81fb026435484ad0f5e03f45f28b1b17f624ec40240fd8d5212b43d7809901fa316c6488c8d164a174c12f40fd8d5a135c04c806b87960ec43a580fd00d51aa604c86a904a202643d48c0f18222f941458263152a123c3d78b1a8f5302643d0c31f0d8238541fd822d0f3737fc07e80848d532f4c208cc91191e0fec20846a79afe174c6bd46579a56174c69745d999c2174c67243978ad2158425183968a73338c5a986a91a5911761fd87510f42))) (q (q (ReplayFast.packedGroup 6 0x8941038a370b5e164c143408f80ba00cc01b80091c22023c07080f5024e275c3bf85fb07de0f3c1d987491bea0e6c004820111e601640de88bc824f17ec1f78cd7174200541008d5b09be089c4d040f5811e002470880f5024e052422584451ba905261e787f4824f00247088b7f175200545d785db144a05245b140f59aaa335c5d088e9002a37dc4e38d5a81c300dc02e80331596023a04cccd3002a34ba047c0091c22008c6a98cdd174e349c2908d730bf60fbc4154037811e162402e8033011e008c24480090006011470883930046291c26d85850a920fbc10b809901ea16142c083930026008c1ad818b082a10cc1f5841b0ae210c44578435006e03843b485ff0fd203941e982071152226c45888b3054a060a07acb931a5617541e9890c813333745d381271a4d023e07a809900ba002400181810312179c70880450dc626ac0478587043e0ddc51b818b975625cc5b141898012000c2c18191195e33ec6aa80451356300c473821f12ed060607a809900ba348467980090b0e329c7088b931a56175434f40f580ba00cc0a480f482fb0f3c20240f581ea002402e80331c2202640be8cfb17de33340b98b8a82fb182c0be818110c62f920c0c77f02e70f3c0b9417d90c62dfa07acacb013301740048023196a34046a980991356087c7088ba7011e03d469340998046026466e417384021a4a01bc3930012008c320803706e1059e1e9869a806f15242598571006d052e10081f482930114212408f80120dc44d581d5011d00de2658569006d049e0b9810d8e9e1d12084c5c313fd03d61bb8a3681e3089403d40db879a030e2e1810c8133218c693409787da24ba02ec0cf148a008e011800d13320172038c203004d018651f86ce80bb01746478023001a032c0b3405d80ba31cc0308097190e01c46338023001a026464885810bae25a46414099804600346e1825716e23234103850a80bb030c011800d01320a2c113889f0dea1bdc30386c90c320264061806100e20174532817d0291030e011800d1ce60aea04cc0610b0201c467d8061012e33fc02e892b004600340658c9f0a2a384430b405d812e008c04c80c300ba095c125894a80bb160402e817d024e164202ec023001a062c24f893700b9030e011800d0316127c49b852e8133008c006818b093e24dc0f44097804600341cb84090ef20dc42548a5480c3008c0068e73013201c403080970186161406d825101e2252c6298c8703023242078c25101e1036e6838c9f19fe114468440c380c201c44c580150186162462d40c380e2018404c898b002a1614061858919c5030e00a858901ea338204ccc7300e233cc696828b1a52018404c8d2f0b0a19c43078d2a813300542c48cd2812f008c006804708120624084814b1d5213d4061406180e2008c006806118ce320c6398e73191e314c04b8c8d0ba2075c28a8a970e9a3a141628c9101321d8c643409798a6025c6438c8f08a2324400a80da80c3008c0068e7300c10526128894a81e332ec0358d8480c30aec078822714e2025c44f8e150eaa282403040f180e2260a04ec4d7131102660118047081214041e3409787e6008a038c0f10b020274011800d00e239cc6294071829203c40118071001a27e404e82a9012e02643974165852a05d40a040f181e205920bec023001a17920bcc3830bd505960a4809d0046249c1f98cb3195e003434f8dc316f1056e10388708293027412f8023001a05244fc8071055216240194071801a01c20a4c09d02b605940a441679ce632ea0adc25f0046160c0ad803282cb008c0068e7304be008c0068cb3196e32bc2e183cd1b862de4103869f07162a6c1bb8a8d05a5056e3ce850511f214b424f4149813a329c078c0870045027604e80f1019631cc6438c8f08a23242078c25d013a032c53a8c87191e320c07888630b06316a078cc83191603c464685d10ade087c1e6855a81e3320c43180db8b0e316a04ec11d004610243bc84a3095202742b584c08133008c00689f91372162406d809901e103de2e88d2a81e307bc41c822f046226f43e7402381e2008c0a48bde81e3008c4f040978be609ec52c402381ee008a035c2c5152d008e011817902b608dc011809708820d6c08e81e700d617fc25680f118ce31cc648822d0fce0b14469883f05a21c1c0b381651b5612844f48761053e0c04146406b812e01aa0adc02302b605e60a48c5282b7025c527806b804631cc647823f1921008e04b806b0292008c2ff8a4f019632bc64f822d06ad03c60be8179062e1882011c14906a6025c0118149052e08dc15880cb193e056c145822d063a03c446642b1812e25440a48023052e08dc065815b997a327c145822d0ce2233a09ec46711f9008e011814900bb032c3974023801e062c011800f00d601740a485c509460264251813c82930ce4035413d801e01ac754813d11ee063c20084db086e0efa09ec4eb089e056204cc2b91c59025e04c88f100d701ac603809701ef162401140978046160c035809701ee35446b78d6b045a12b4229899908b200242458b4a81fb175c6b840f780d6321c04b802300d6349414589750b0e092a04bc09700d633fc03583bd095a35ba04bc09700d6026467f85ff0046017407e848f01ed03f60078149087903de0358d6b1ada35c4311853c8133161c0114097812e) (ReplayFast.packedGroup 6 0x1f7c1c782990781026e07b8317004635946918cd901fa002c04d85d11ac616140118d4f1236282204dc0fd062e008c07b8d231aca05bc04d40f78666371c1108b9301fa06e469680f70b0a34841e78cd3075a002c508803312b21d4406581ba84430ccc0dc80fd075a038c50880331b8e0d1c2dd8203002606941fa89591c6612443a482c30582087c1108df70f1e0fe40ca81990aaa388c1518ac50e4d0d1e6e3858506de2eb42e88baa86670d1c59d831701fa0ccc4008d20868f038c1a3839286c312e41b0438d871a08041cb8b4f12822d1a1c9c00b062e03f46e18392872f0fd440087591aa90e4e027838d962620045d0434781c603f40dc83ad062e0d1c2e88a11006607dc4d14347922a0d1c1b7c00b009d0d1e0d78baa837303f40dc83ad142229d4019433381fa0c5c0fb848c837303f404d891502de14541998bac81370c5c011809b0372359c2eb8d648373026c07e825103720d1c6e3858506de175c6be8d5912822eb21b7cd7f175e25046ad434781fa0c5c052c251014a175c5a98801035e3562052c1af014909ee5d783431ab506e604d857f04a102965aa88011ab5026e07e83170046029466c80231a46002c18f869d0136004c3d887188137008c6b28d231ace1144658800b1b86026c5058ba2814b03f41d681b9014a09ec01940a5837203f46da860707ea1fb426b80a5043e0d1c2e08d2d0c9a36ea0dcc317004603f46c283f50a2a1c240dc424b8dae32ba0dccd670dba324207ec31701fa10a42ee8023071a35bc1258d251b6a36e400582031b862e940f987a50e7d03f607e8d6d062e008c6b1831713820944011836f0016360c6c08d2b0f0606f464681b909361e9a1b7c0e319d903f607e836f072616146a88d25062e008c6ae857f1ad60df410185c30bd6290c1d7425786fe1e7412b88f8872703f41b7831700460e360718cea86df270418b40fd86de15fc2148317004635746b78d6b06fa03f4428436f885216146a8436780460d4e0718cd8862f0c5c1f983531912032c1abca1100650d4e18b83f3142211e21a8c0cf103d0d2610185b086871ec41e7868086831ec41a4402d8aaa00b44ac404f87a6013c3df433387a6013a18bc317036210a40058d271abe35a41fa80e1122a2e9a18ec3f50e890c5e0fe831703ba060218bc42910450c1e10187c285f70bec3a787be83bb112422589b6829f254c022800b0c0a07740c6820b029d0ae66e38ba6829f053c09f42ad832a0d0c0cc41db819e29220ddcc730f622dc2073c0cd060e31ca01dc2b90146076c01d80e7099a23aa086c2cf05da2a4a04dc00b037620a418b809a814b002c0dd82ad0c52043204dc0450016029404d8579036d0c1e5928b71060e322a18ac97d11550c1e0e4873e8603033464842e580162442169cba70f62349a168cd790ba635d215dcd731aa623545d342b1870217aa154cd731182354a152c37d06fe2d6a08dc2a511ba238c2d9811a854b087c08d85b90b6e24f214bcc2f018a317a14ac0071d5100260048e94851b086c174428b8ba61fb2143c5d3028107be23d81ef1be509ee27287ec83130dfc0c4423f88b623f20c0c3f5088d05a62b485610a11038e0718cd282830dfc42840e3847e038c0a081b103022f9466b8c5b0d6605a43ce833d091e2dfc1e7882c847f050411f80e302820fd41d681b103022f941158cd718b6032c019827b000e38445bf83cf12ba20b43a580ff0fe5038e0a081b103020a1c04580e2850f335c13dc801165908fe672810b1999050666d81b1047e038c024850317ca0ffc1158457091e28541b282bf0e7a050435e86e684bf0d3c1b283c907de0f0211fc0e3008e37140d88503047e2cb41bf825d88ae115412bc48f08b23a9a11fc18119ad08d60248e66846322fc1e283ef079222d2117c37f13f5084e19984b70a9a04ea0c0c181036207dc35941818302336a06dcdb90e9a036a0f7c87d056a20ea0c0c18119a61acc2c0858519be07bc1038b7f19c2084c67288cb0e8e33741f788a101b2316a0f7c5850b8633840f48ce51196337445084dd03dd084e66f85c30ba636d430381d703df10a45f241e99366199c4a441818b020d6c1d6818083af0ffc33c41b18efe33720c5c63308e218f20c1c5150e123a1439141818302336a0b5c38102d50606666818119b2337c6698227003a33942ed81830702166a0c4c1b10a29060e59682330d962f920c0ccdb01c60ce466e4165870208d200dc3ef003502c6281845508ae1314024847301620592071c0e3193905961c783c0824f0584040410d808a059207ac74f123d038608687be81b70f2c1fd822b12ca084a04cc6bb0105023e1ea80e080bb00dc011888e806f023c2c4805d0066023c2c080370012008c7088003008a026406d80f50bb6049c0c08015040230444cf8d7e83030d14473412796fe00545d740f5804600dc047858100ba00cc0048e110006011406d80990b020f4439a8df701ea23a43bf40f596fe28945b140db941a337204cc02319a6349c04c8d2917f6176c205408f811e00dc02e8009000603d4093818103063844022858301b60f441e78a5c81b72ea406d8b62830701743b9858709d1060607a8009000632bc70880451742300c55f819111cd049e02e8037011e2b2c07ac0090006160c0118cb51aa635cc7088045174e349c60483cf01c3)) (q (ReplayFast.packedGroup 6 0xd6c2b28853035d05ae2c0835b0aca05ac0d7cd6b128a34920b7c0a5046a06e40b7803100660d6c2b282e70e76031c1b2848f14961c54622416f814a001c6da8db91d5205bc1fe823b194d05be1a18a7482d70fdc6da844710ae349a0a1c6a31ad103663fb8198814b050c1d68031014a2c6c1ad856501b205ac27b8c0282d705bc06c8143014a00c40b581af1276155a0b5c80f0b7d050e0528c0702de0ce406cc7d1014b00c40b7816b01b208840a180a502e61abc32e40a5968e2a2c1e6865f169e20b4247879d08ae0c6405241438442099c0b981431a41099e5a38b51079a197c41685d3091e1e745aa422187ee0f041fb8173077e354a06cc16b006205bc1ad80d905a20d341338d510ada0c443c5857f0441099e2818457091e1fac39c873d1b9e36e413383c6869b2d2c28183ff08ae2cec247820308060d92168c0d902d600c4168836106de0e6c1ff834c875f35a42ed8d70869b0dfc453873b069a0ee21cdcd5b0bb6354a1b7c3ff07960d861ad83bd13f6159c2bf8b4e85a303640b5816f00620b44018835b073615fc25c8361075e1ce40e485350ef90b461ad839b0afe2d3c4a28b3a81b305ac0b78031078a036416883b306dd0f6e6b685d31ae10dbe1ff83ca85a32d445a58b550a06174c46d836881b30364117c99705a103661b780d9045e354a06cc3ff06de145406c8709114e320a1b7cb4d077a0dba1e2c3c514262d2c12b8d50878b0d6c1cd83c507720f2c2ea81431a550f2e28a8db50e1236e445383c7868634821e2cb4716a22d345a5845b0baa22241e243c1969a0efe0ee8446877b2d342ed8b548773050c693416b8b0a05aa1cdc3ef117e15b21afc0c5191505ae0b5839b00620d7c0fb8853066b11842e98334873705ac1af816f00621e74247880f0e5a1cf442b848c873328e4590416b82de0d7c018839b07320ecc1ff816a8767050c32b43b19a5623645c9416b82d616041d7c1431a510e6e0b7833916950e665098b4b028634921cbc20117490dbe1b4849716490d7e018835f02860dbc1c085811a510dbe6958d270baa27ea1afcb51169a175418f8b3b0d3a0d0a199c2bd141e01e2188c37f0e123a143e5835e84cf140c55687dc8317062c40341ef884219d44c6416f82de00c45958a7702862f7a0b9c3f706fe1ed20b7c16f13c104ae11583ff142a0d940958e2a82df00c453b86490287080c11d81b3026e1c1400c8558826f0ffc11582670475047e0678b4c81cf174c53240a98702072409b40498bda38b2018c04900623362028c87700b9012601181b10063039c024836f01ce05bc1cc83af009202a46ae8d23180a359c2b6822b006232c40a6804103de353c02883c907760b5c0fc8563072e135c44240a9852a010c64280cb196202060a68503027e04ec02bc311021901260738d23174608041d78399180a01246ae839702e60e6a024c0e71a462e8c1008c0504761c3435b87071c1e08ac1cc805701522d2473380490665015e02b80810286058408f862f19610ebe0738a56875721f44b386cc8737135c7108d4e8733039c05e43979aba15b411589a0872701040f7405180a21d246e789090c8d0e3e23e864683df05342c281ee871b0f243bd437580862022178c13b05e2221214dc21510da2a4a145c337108638d213dc4d3075105be0b782c119b105be14580e7180a05bc6a7827b0f6e357213dc1fd1abe0a6c181899508b22e8c1ea827a86df209c199c865196109ee1f2834e82df1604073816f1aba35841458375180905be073828b180a05bc6af8a131196117c658416f8b0a080c6b185d509b9039e13d80e70afe05bc1458023066635cc6a9820310c635a411585c314c216bc5a683d5068f21dc5d3433382de0a2c1b7834682fb0f54199416f8b0a039e13d816f075a0a2c007802301ce0e346a9817d174e322470885ca871b008c1ba85811ae5039e0b7828b01ce0dbe06688631905039e2c0800f02de0eb402e80cd0bce323470885d501cd05be01183471ad23224011816f14610d5e0668c8c868f208c0b785e68687080c11d43418f3a185447c433384560422161c6cd09a22712160c02303610a2e6918023135909ee01187d0844335ac6a88b4b0b86072428f41b98bce28ca0b7c00f1d29053e28388bf02761544442404f862e013c4e0814f18e6349424681f701963484019880101162cea0a7c16f062e026c02780e3001606e41108dc303ee053c51042218372245404f414f8a0a022c0a7838c8373038c1b7816f862e013c4e0800b02de370c5d2416f81360c5c02789c1190e038c100816f0b9627043ce85050116053c2478b4b144635aa027c04f0372002c6e18b92837306e4110804f062e12346978d210d5e2a042e98d2a8443013c18b81b9091a38842c284d703b334ac1458d2e8373013c00581b9000506ee2148ba48373011c692416f837203140b741b9885231120b7c429190d013e071804f02de0c5c00581d91b8606ec0dc8ba1100228840458b12813b0d043d884590ea2027422a41b987ea1abc1a181b91aad076618b800b03b2371c11080c50cba20045904221924a320a0ecc09f07ea0d0c32e41bb87ea09ea027c16f062e07dc18b816f01c6002c48a804f035e03142308c4b0373174c2ab404f809e2dc20b7c16f085229ba0b7c42906ad03f6350863081ef011c28181d908de) (ReplayFast.packedGroup 6 0x2ac3314075800a00a4075802f00920cbc710847b0c8e04cc0a8804b14961294255818f00ea0d6421f80930142087c26b85850b02043c1ed80ef07a605aa087c3671b6a36e44874075800a00a40178049065e388423d86470266135c0258a4b094a16142c083c9022e1324050821f00ea03be1ed8657076a1d44076c69d121d03ae00280290096292c2478585005e11ec011821b04a203ac1bb896d06b103ae6da82e71b721cec1b18d2314b623fc5d1402f805200146e3847b0116012c2c2802305d203bc2298e210bb2123c255879105ce143c1ac873b0a520ddc1b180eb005e03b2077c0050b0a11ec2c080290096371c04580330046114c710848f0956135c3c8850f06b214a41bb80ef01d6043c0178277064a05ec07683630e7a1d0439d8db90e9a385417383db076e0fbc050821f145235fc2e9807b1a9103b610b81e714b61f8c1238ba2809711ec40983390466012402583dd01261d1a025c32f02b2057415a80ee805300140768029022615ac2b1857100960e4c2878e20809700140d2847b004600441538003009604d422a4113805203b4002858102260e4c1464113800a11ec0cf80eb0046069408980110005044e02581351c4100a607680050b0a1604154847b0046292c2478029073a0d6450383c91c42135c03a893b07b61c4c07fc2591acd01d639a8df71be235ac0e28631174900a600280ed0052044c525807501fd044e2c2847b1c2221f41d586cd029a0084198886d1cb503fe07680051496044c00240758b0a11ec25284ab1c4227c40c783590a52055c075884310da00bc03a402988f6008c0148a4b05d203fc710835909de1ffa089c02313d6388207fc0ab131e0fa2014c47b08a6388425284ab0cb6063c1ac84ef0a52012c0758029000503b600285810046069407f811301da158c2b884b7149503b619c88130b0a11ec0cf82f701da056419b886d00860f743c0419f88f6008c13d8a4b06a20d62089c339102611ec011863d1c42191c008857100063aa40ac81130f4503fe00285850b020aa423d8023057218f41288a4b033e0b9c39d83611ac2071407f419f88f60ae41ee87471d52092471040ff833e03fa1b0c48f0672204c23d836306ca0ddc1f783590e8e05641a8ca051c410ae61ce83d706b101262c2847b00920bda12cc5d31ac509262a1839f067609241ac802901d50016002819106c1067e3c48c0b04b22d8a002c0051a4e2b2c002c2a90b02067c0028585045e1e246b9825905723022002c585045e294c3c48c0b000a39cc1a8419f8b020aa41b78585045e067c3c1436f8b0a0aa411787351bee080c3138a2a86cf273c39a8df70c622e4a035c06b19690d862c481b086ab35843e48b48869b302c5fd8ac316350d0e2328d271aea35a465a82c514d2014a18cc58905510c5e2ea823e8623008c259429781c60a5a172c04505c9013e02780308137026c0184037875a00da185c19100610c1e18b803085f714942868e950a110bce103869085a7116c6ea42a986ce06c20a9c55f02a50a2635282891b750a8e2ba8b2c813302641db422d8bc221cc4c64221845a2a420efc3f71bd107763ef888483af385405241c98ac612da0d9c38103920d520b7c54702fd03fe07e8b96814b1cdc3a089b4806300c405280e281b7036c6da40e18cce1aaa052c0a5000e038407f816f1806088460381b317f5073655e8bde836702740ee41819426206a0b7c0ff0fa105b63788cb681b71af406d41378b9a354a07fc16d01c205bc22080a5002600c41ad81a50aca04dc0d980ff02de02940e6882702da06020e6c031014a05bc070816d06b6159409b81b30882004c0d280ff055106ce2e48d24826f001c6908203026d05b6070816f0062029414a8441002606940ef82a905a603fe10183ff0456251411d81b30e0e1c141bd873b1c1e0c846fb8365010a075c2e08199032a03fc29d85c70c120a8c24e81cd02da1d82169c29517260ffc1ea87011a520b4c2bf865685a720bc2808a13083215fc17984b485530aa4168c20309b90aa65c983690fa623f20efc0071a42080c1ff8137928a06cc09b8d5506ee029c0ef803884c717a4694418180620604019425b87aa18420c0c0cb10a6321a0b7c0e1014a001c018818102de096c6a98d271ad20fdc17d425b80620294070818102de033422584490e26321a0b7c00704b6354c6938295174e0f540b782d30e6e1e541a7898d0bc6241212dc60b0baa033422484451d4e0df41318c8c83030384052803104b606046a98d6907ee221a0c0c25b019a060212dc00704b6354c6938295174e0f5415481df07f2087c51b88d70615096e11a85e68303060464340e1814a038416885811816001c018835b04b6159411e85c31036209c405821711710b4607080a50443001c74a881a83bb2d8c413881a835f224c5d3416b9756174c5d740e1844205ac0528581000e00c41ad82350aca07744138585035e0b4432b80e104061f845d442d18f3a141447c880f091e11cc396866d0e72167c6fb8307076107760038e11046a16040b781dd035d08861688221006200cc065826703ee321a168c221155e00ca073c49901ce0e42110c03102d608842c2826708f6232c22984990cae0ace247812a84cf14cc15942218062029400385811d52179c0b7cd731a4e29041ff89d282d71604018816f02d6)))) (q (q (q (ReplayFast.packedGroup 6 0x256c5aa4149829232345a88c0d07e6358c1bf888a82571454742812b07e60d5c37d81fd06fe28aa0a8c4b90df505265a8887f1af504ae1d385150ee23a142c1812b08b60d3c098822510de1bcc0fc81bd034609842d485fc8263302c42c8b1a82572eac55f8c0c822b0cc41978271042207b2075c3cf0d2a262203fc587003e01fc0758d69000a04541a18d7881d701fc09880eb003e001408a81db09be1a92075c0eb0262007c03f8005074e0c7c363869d022a13844e181f51be216a432981da822b045413881a1025504c66b6801f074e1dc403f819f000a116c0678cb3022a098452f85f4822b1b344e284d1090e148c29580e104220eea075c58300fe001408a8d3f1a66351c6da85150e9a3a14075849300ba2d0208ac1510b06349400f85151d0a04c46a684df022904c622d82d309be352c1e684930dca2d140288d3c825703841dd84d704e904561698d2a81c3053402089850ee901fe00f8191000a160c08a807f02560f34098814911ea2eec0708bbe82931a6c3b68bc08263160c00f8149026236d46f88db90e5218b2098cd9d011e21046108d91001a1a3a095c12b10462ee2095c01f025636546c9820704b504ae18b8d6c80ff001400f81150322067c0958d8d11f601fc5d8412b803e00140958bb509be16ec6f8412b8b06007c002816702b6363a08ac583025604545cd8d3f1a8e0f3c42085151a763a1434784e70fb5045609883cd03562e7408a8b9e83571a6c18b8d4c825734c46998b9502ce34e2046c2c509ca180200fc191000a160c00f808d004626544e080f3025605ee6918d611746023c602412b832203cc2c18419091e0c0c22c89c1132a07240958b63102a302a095c419091e0c0c22c87c701eb10642478a13025632da079c0231a9e106424789c1132a34844768c03040e1b12061c04b044200ba046c01f0b06161c0468005005208fc07980c301560fcc024804b005e01440be824681e7001411f80c301560fcc02482251522012a061c259009501861c184bb0846153a00fc0f50b0606ac00f8061009a008c0028d231ac235741e6805f0e32030c602405f8046358425c805e80c3007c0d580f500462e8c691817b1ab9007e0d580f50b06161c046801f005202ac025806700ba377c017804910fe1be47428492803f06ac07a85830b0e0234055804b00ce091c02e83cd005e139c0e3838300c21cc46f2844b0afa007c0798c88835703d40028217054502460eb809081eb06ac07a883705b6013407a82b90b060ba465b833d04ae13ea174c58312150b6e0d580f5106e160c07a81ab079a2ea416d8d28835706ac17480f506fa34941a68dc705f22d2a1a6ca8f180d0be61be805e85d303d417481aa85ef105c65942e986fa2e946928227146d06ae2c18d6a81eb0bdc174804d0572067c0028d210a6203d40d5833d195d03d61fa82270a62170c73081ab12421e7c60186bf01e90bde2c180051aa90ba60cf8191000a0ba447685bb1a42081c01642e98b06001469a8bb3040e0f4c24142b985720a8c04685870b0620dc02542db840e120a15cc08d0b0e019a151c587011a001411f428d879e0df40f184431bc909f6742874f02ad09ee22c88f9194d05ee113817a84b3001411f837d044e2a4451b8a8f005e091c6e38048849316ec016424784fa2e9a121c3d3005908fe49c8d528437008c69142178046353a0f3c6e10f7507263e38d28811b02340e48419091e0c0c22c850100f227044ca893700460c7c34e81e7042e348c10d822510de387c37981f9057e06f433082f90345086e47e8b64842f145474282e70e760d941f7835d13c5079e04681c9138226540c88005021d07260e4808d004600146a7891d1ab907260e4808d123a07242c1808d039f1a0c6b541c9811a155c0cfc0051aa105ee4ed85e082bb13ec6054157879e244c4c44151800a3482077c3cd030503ae6a38d3f1a7603ac46a80ef1b8e2e6a046c08d0b0635cc2c38d2705ce0c842e182270c6a2a5c55385bd03f20afc0de866f0a4e068a098cd43047e2e62046c13102262b2c067808d001a377c1f98e73196605245bc408d819e18ec0c882e7063e36ac34e85870b0604d4046822510de225c70f86f303f2090c14f82fd057e0b6c0de82c703461c7429386fd0cde0e1c0e7413580260d3443f83d0811b2c6c028808d16c50026004805c826705d44b5413182621dcc0894131822604c42c18acb026a08cc023831f026638541aa41359aba35ac3b78c86826714540668ac7164904c608985870b062b2c39a8dcf0262302c60286ff181904c61738321063e1a74112886f1c3e1bcc0fc82bf037a068c293866f044a0e1c38b8d6082270014305410f9a42300c55f88ec81d703ac69f40ef9a662a8c5ff40eb9a6619945a040ab8262357a049c015055101d601f83e11065019e6b685d51ad1001600280150631012e45d8d7280932274604402f87122d32014cd270baa34aa002c589000a161423d80230052012c017806700920cbc1d5821b0c9d019e01780050052012c23d802314961604146815100ce0014014802f0b020124197802300ea16142ec82e70e76292c247847b094a3884323813301260d641bb836319b1024e0d281170992028410f82a30de501d60178581000a00a4025847b0046292c075815100ea019e03384c703920ea2033c35900ce) (ReplayFast.packedGroup 6 0x36ac0de81ad12de087c1bb818480bb00641a9401d80fe017404780470032007466b865d00f237142818b471386070c3e0407f80ba011c6e2805d011e006400e807f012220145a3408f81620014133405d8032017400a8cd7002a0064002829680bb01746a88d4f0216356a03fc0e319cd01762c280050b020174045800500320a0a02ec019052e017420f86a680bb0c7c37782030559012e5b58c4318920f541be85c3071500de5a985d716a900662c38018803f357c01b8b4c80330064025801f1871012e00c805d003e012c0b3831480970064695805d003e195c18a85891a42119c29f83c9018e2294653401980ba007c0258c4b003203fc00f85891882008c4ca83391886313c14385d303e22c846dd823314e5012e2c1805d003e006403f808f049e012c02182e70a7e27246d5832107920f0c1f780c912be35ca025c043009603cc05584251bbe030c02440f3845e0df438783ef018e22fc2748cb4811f008c4ca833903061cd46e780c7196232e44e58cb680ff01742c4801f00fe03246a9407f80fe1ac422a845707be213a00cc01f134e006402e823301e6007c2c18023067205ec047885106fa05b2047c08f08320c0c24784590f8e03d4605408f82d624ec04786a681e7162402e8191021e08fc079809081ff24cc6234083820e215203fc4d70a0614044e1807e80bb04f402e816480bf36d43a682e71c1e077c3ea83f709b2020c04283c9014e04bc0818e6918a501760ad805d00be371c2c48023003e03fc39a8dcf038e214c6b18d4f040a310a07fcdc70b12007c07f83410355071e6018bc7040a303207fc02301fe02440e38dc71275071e54585830d4d017e2c18589038e160c2c4805f0b12007c400865c838f008c5a48b4715322d3a0cecb5502162d220c1c0c70931059600f8a1c828b042c5d7405d80ba04f600f848c80bb007c50e801900ba162409e801f14ae081c2dd8482827b007c04f41378cf610aa077c207084207bc39986450d31037e0628c7e8057123c3f54029858a174c7464019830600640c880290b12161c2c1823f0122008c07980df07ce23b46908d550972354410383d3038e22a40ce88748053006400f85890052008c09b40298b06162400c8d4f02ca355200cc01f0b0e160c0778019005200ac011802e80570e2459d8b1316422d445a78b49169a119c10383d503ce0514247879d165500a600c8b13003e161c2c180190052008c12788fc805304f458a8b0f16322c5c233875a803303bc2c18587003e00ac0eb80230052006412341d783ae2dac5d1824704ae22320ebc019187200a46918d2902ce095c14682f68057160c2c3801f0056008c0eb402b868a160c25c8587003e00aa077c587003e03bc0898b13027b2c8409e8b5081df160c2c3801f01de008c11781d7849e216429f83d5175103be0eb8657187203bc69141d783ae00640b541d7868a12e4015c9c9049e050452b4019844e081c51b87d9003200aa0e7cbaf0bb62e9a0e4cbaf02162e920d5c01f04cd067e281825c82cf284c0b34183803e0e620b3c0c7194d056e00f89a6826b39f421040ef913234aa035cd390ba634da00fc01f0b0e0014077806b0123356c2e98d5680d703bc0358023000a353c077809100d6001409a8dc702b504d600280ef003e06446ad81350121056e6018c8310a6354419c86d0826b2e84690810f1092022c30940ef812201ac011801f0b0e160c07786a701fe0df409a816b1b8e2a3c49d413586fa2054247845709ae37941ed833901cd03be048806b0046007c0778db51b7204d46e38c050046348c1128e1f14b60ce41448d5c826b007c035802301de359c1d387710b0e358c2c18d611b6a1dac39489b11d0a199c55a8ab101a206445d188fd07aa0d2c22c86110b561154104858f0b26135c2f88053053a0e8a077c583012201ac00f831f0d3a04d46e3815b01de214c0b38d251ae203c465940ef980e03bc605416790a634946b5886f071a060a0adcdc7063e1a7419c815b17be2fec3f38c1082b7010c173873b063e1a7470a8023000a098c43781f90292062c0ad80f11b0a22b4648415b849632ea0a4c04307b2211a09acdb50e520c7c2c1809100d6247409a8233029104d609a8ba482931a742c3806b003e0ce40988a77029205465d78b6301e22de204cc657044a0fdc04c812d0931026607084d70132268405387f0826304c469541499476299209ac5150e9e3a140ab81ce8123007c00281910b0e02446908b471ab6355c2e9858315862392048c06b0b0e008c00f80050b0602446b18b491ace321425c85d31106032c6ae83391961024609a8657044e024209ac14105ce14545a7873b084d02463538091022504ae01180111c21044e5a885d316a901fe6ad86551aad01ae00f806b0b0e08ba035c11300d600146a9406b822601fc09a8d2700d60fcc604406b803e35e40958b4d001201aa09ac07f026a08cc0898d5f1812160c3658d72826b044c03f8d271abe2d340958c09008e0622095c225149a160c6b941138b0e044c03f812b04662b2c00f83570e420e9c3b8822510de1bcc0fc81bd0346098406688b7192104c66c18c0d01e232e2095cacb00fe007c002831f0a2a38543848e850b060524095804d02620fcc0a88b4f164a240438c413188b60c7c70a83a70ee204c4112886f0de607e40de81350346)) (q (ReplayFast.packedGroup 6 0xb6401b80d104d21a343888e511c861c6c7318065058e1a1c5608651157100de41081af019213b200dc01d018600ac01b803f00be010c0c4801b00f6099a00dc5150e12140c22a845708b2123c29f801b06c9017e6da8db9002a0ce43258150807f00dc00e80c3005636d46dc8029002a01dc0238189007e013402f8dc7129e2a7202fc0f71b8e2c944a58b52807f007406180370056026201bc01d018600ac00a8037007e017c4298d710246287202fc557180d00fe01f886f10a60e5a01fc373180d00de00e80c3005600540a080371b8e06745a5403780ee005400c80370066031c01f804b9b6a36e400a8e8d004e11fc02c8d70807f08040e440378116050403b839916262d2c0688058805700a40618015007e00ac01b8081040600544cf805e806f080c00a822709c6371c1de402b807e00a40618015003a00dc025807d103600ac0fc808300fa0694133847d1d5218f40a480108057219c383873b0055020e49380cb125900ae133802b057901f6021850308aa097422b845906fa0dfc247807d15561c1c386873b1d0a097a03ec04d0afe057200dc3c90035012e01b80290032012c01980cb00fa27841998c8680fb031c0e681031889012e01f80290186005403e81f900960af403c814d0776091405f811680fb00dc01f8029003a030c03e847d0d9a098413c81990afe1bbc0528c0a80fb0054025c4610216287201bc03f00520074061804b002a00dc6e3820301d6035a01bc0f70a06371c12e837f006d012e00a804b057a01e407a85411b8e0b54287404b802a371c230804b021601f2025c925190d00fe01480c3002a007402581cf007e02043f7805f8afe017a040c8a3181100fe01f8047002a073c10082271b8a138c1de404b803a030c014803f009601e428180831442080403c8503057a123c07780cb010103be10086c517bd020e00a80471b8a2884100808301d62d52041c0471b8a03bc06b40818d8a2f4a025c083018600740148081040215fc02540d7964a032c595408381860074014803f0a66140c12e837d0afe0d7a040cb6b007e0ce4446403f8bba020401f80d1057a01e424784d701fe020c10080d70d8a301a07fc081007e01e426b80d10bba020c10080d7190e032c659808b169603ae32c85ce81af08042208de501d61b6c392837b0a3a0b74092809f8dbe11a201fc03f0101020e00a81c8810300541d78305039d017e6b985db1afd00fe01f8015188a042c627403f813e00fc3768e850e9e03140ab8c86807f08044748199007e0f3c06480d7082500fe2bf8d6a805300740618015007e017c28a87351bee00a4021808301a6020403d87d1014e06e203dc04305ce36ac6da8db9002a0694073807b103621bc70f889703f2299416289190292062c65d407b945e2d5403d8b2a81cf010c0a6850305e102060218233164a03340658b4d01022caa041c0c3003a017c01f80e70406020a073c029002a010c6e3818916aa2d443bb8b2080530264014833901b32764100886f0fa100a66da8db9002a04c40a8820110de30440148bde815b189c5164099808e37140c4864b1625020e39a8df710de036202fc03f003a030c00a8251045e017c041809901ce010c281814d03b9026600a809901cd020e00a822f068a02b407f8083030503fe00a8099030502b662785d318950266117819f1b8e0dfc089405f8186005401f801d02d6080404c805f1276219c13c870504c20f5431f405f802a011c6e2805f022502660618015015a026424c40ad94ce174c0638c4a8133030c00a822f067200fa02fc015126a05aa01fc01d0186005404c85150e6a37dc02f80ad01fe35c40918c07007e37140698b4a824736d46dc80f119660104053411991a22a7207fc0c3002a006408c8033020603fa08cc01d0186017c04c80ad002a010405380ff81fe042c60840ff803a030c02f80990e6a37dc28a80ad01a600546e3819c815b1cd46fb8db51b7200540568d71174a08044378627004e301c5a5808b196502b60688015021e01640a2405f803a030c04c87351bee14547428019034a0794056805f188a35b451383a5113209940de8377169625bc2b2823d046e089c464405f934e007404c80c3015a0b9c6d58db51b7203fc2df822510de387c44b81f900bd03fe00e8dc70282030c00a819c815b1cd46fb80ad01fe043e1738dab1b6a36e428a874f0d7e1c24112886f07ee077c4ce84d91c3e225c08c897f03fe07ec04285130a6e0dec1bc82fd053e27544e8872a81ff1cd46fb85150d6e03fc083c0c900b103fe00a814481330074061801507b603fc083811301ce00541178251060a05ac020814d0116077449d84d709f2089404c8a85064a0afc0bf896a820f0054400822e82070fdc09640ff8186005419a40f5829a022c1c740a7829a36d46dc85150d7e08944378e1f03f20afc036896b014e049a041c503010503ce04480b713da04ea069c1c306fe2a841c240598e6a37dc6da8db90a2a1d3c35b82010e7e061c1e7805900b626240a58627033206fc1f880af024a145c1718123028d032610083cf00b6034c0cc40c38032038a00ec019003a0aa40618c03002a1e243c68091038a15fc6aa40c380320aa406487890185032606180190552161400a8aa90b021a9a061c01d015700142df401d803a279c047c005134d01fe17383a30e76) (ReplayFast.packedGroup 6 0x84407084fd05320074342897b0db100960348589003a053402080850876161c01f806d0a4a02341388065004a01440254065810a01a401f806d0a4a10ec71f403f810a10ec034814d0082399c06083290662023a012c0850b0e10ec0348589003a0534020803f04e2009411a804b811e0ca40604025829a021403485870082162400e803f04e2038427e8299017e1a1426b8ea9045e0064047801100f20ca418d8021004a160c43e862508b2133c032861f0cfa0e9c3a9811b089a012a042c07d010a03042b185710185021605c83ba80d305340208069019201ba034c041029a01a42af8525110901a61e48069041e02b42c380190082399c5f78c6700a2162400e808d04da082c3ba896b12c6135c0b08cff076a1d2c02c8e0f04fe0212064c069015a02e6708802103422712034c0ad0082053412283bb014a000c0f080b910fa082c03489631c7d02b62c4814d008202b406485690ae20b5c442850707c5032605680c38b1200740a68041054e2214291836a815b162400e814d0abe1584055c36b054d024e363805380a63422045c31f0dde06640d840698abe148c44240578ad214ac153403d80d203e401e401d829a010400e8a130a06039c3ba813b0116015a00ece1100460534020809308b211ec23b847108fa0074005808b0156396c03781f9079202b43ba82bf0176006467f8583018600b6687802d1a15030e1a780990e6502b6020814d1c22024c23b8471003a02ac03780ad02ea0f2472d800b011611f426b8505089e01e40a680bb003233fc142826d138a03ec30f82511be102ee145829a815b01040a68e11012611dc238801d015601bc045896b025204ec25880a1061e0432055c04101e50076055801d067a02b419e80bb05de261a05dc14d0082017c059c32510f502b6056896a81570104049847108ee008c0a680a5031e13e43ef821308ad00760498477003a0eec0528e3e803b02ac00c8cff008202cc19e809308fa11c423b8023029a07e403684d709f2063c05d801c816702ac09540ad85de21ec16740ab8082399c018833d012611f4238847708f605340a9818f014a08440478327061a38d43cc80a7863606d2052c24508760eea049c6cd10fa0ad4708814d0082024c12283bb00e610ec09d8a0508a502666dc81f519e5024e049814d0c8d024e47c86cd05ea038426b81f910fa3844011814d0082399c6e38021011e0ca410a80190b0e33fc00ec06f07922fbc1da87510d3a007434981d8811f0b3c02f408d8d9a19dc4e24073829a01041228003011201cc71683291205020e02c890c81030f8c03e407f82fe371c153407d829a01040378255077501b602080e10b0601b408a400380820914010800280db05541978325050a09c40d1870300d901ee02083ab029a1b3419282ed00bd01e60a68041061a0a4c15782ab1389018e0318de1004d01de10188c280cb123c30f849480bf04fc0b7813880b30ffc1fd8d1080ab038c668404b9a1a344c1be8d1a808f15cc4228310808b16d4007858b082a158453c8572807f053436689c509a2121c2af84f3110900de01b802b0046301458d8c030cca161c49d40378b1200c40558bee8057008c602802b0302301c0188583181616246018743126100ce2e1820707aa13c2015cbef00530064049401f9382160c018401d847633da00dc20d0485003600e88c7001a176c00e80150601003600e801b0046003400f8d69100a192c1a38b4c803f0074006801b00460d6c402801e801b007401480150036008c117800d18122aa42bf8d72801b00540118765001a12bc01984090ef20dc4253822706ee32241018a37019623845d3821d005635ca019c00d00460d6c6b4801f03861d72015c395065500a600d802313ce006c011808e803b0064160801b803600ac00e831f0dde00a43c48203180a189c38c40298056192c00ec01b003a00a400a861b1abd007600d802b002a359c2e98d63003a00dc6ae401d803600ac0198c05002a359c2eb8d650ba6358c112801d0036321452b80cb08fa0af403c8cb1094a12ac26b84ef031e00fc5d1887d0d9a0984430827901761fc201fc9891bc225fa019c01b005600546b385d31ac600cc01bcc8514ae032c03c8503196100ce00d802b002a359c2e98d631aba00cc5d18c8514ae032c07a8cb08067007400d802b002a359c2e98d6304020f3c0468cb1008a295c03c8dc509ae2d244c481710c4d00ae00d80298032336200dc01d0186005401485dd0056006c019803701b2010c4d3803f019a2f4c05385e6807f36d46dc8d79181203c40538cb4806f1cd46fb8515006e371c4d380d3145900de2ee8033008e371401b820103122c4a01bc7351bee02b2019c0370096050c28a804b13361cd46fb803f01a6013400c8119020600ca025c03f0082012c05387d0809700fc020882101b6040201fc03f01a2012c437810f072d012e603805916c500fe39a8df70a2a1adc41081af021e041a01bc7351bee145401b803f1336034c6e3811f165500fe01f81f9009602cc12289a680971cd46fb85150e9e00544d383bb01a60f245a68b4b00aa2d5201fc7351bee36d46dc8627032a07cc0d3807f145900de03b80371336034401f8201118900fe00c804b006500de01b820113b100de08e87351bee36d43b58db90a2a1adc0ca819903e63a340e081bf0446))) (q (q (ReplayFast.packedGroup 6 0x23fc4c682ff05e60bac25f81ea8143028c0508a62814729d406585a5190e270420c82b30055028653a82c50196010447f804f0e1a3a1446a85831915027648a8030813315fc01e4095800a00346978c39167634ac0e1805081272ccc0a08010811f2ccc6e38b8a807b195c006803d1a1102360288bc4811733fc4e08d0880af001402b40898322008c0088ba3004a0272008c0230022348a042c0cb0081020e0e2837d0b4e0b8439c87b90f1502060118c0480ff0fdc3a087510e5a110c1db407d8d4239c2028c5d300a1011602285710046011a03dc1d30146068a03ccb59163a2d6c5ab82a5135d01be0378b1080eb01d461a401d9716000c00e4075971e000c6504073971633f409a8b3280df000c58f405580aa38b2010c327004101b601487d680d3006467f402d805a1f0a032c02d0f61017e23d8453141e115202ccc71067e03140018c3680af161461e403f807e33d202ace2f0996291a028c40f0e690106633800d18e500fe2c28d04807b174c682402d80160c2a012c00b006100861488136803b30cc0278c428023003467e4003805a09140528025004200444e28065000625ac53e80c1003a0c9c02c401d802200b44e28003029a0194012810d12d500460108025005a02941dd824500a214940c7854712d626ec53d83290022000c02c80c08023009400e802d048a00841dd8051022e0294292818f0a8a01040a6854712d629ec186801113760bb413b887d0bee18743b284fd09ae0f241838df100a50086012802d077600742b48561058601440b483dd007a00844b5805510fa120401f817e80ab00844b5801d004a00b41dd85610586014403682fa804300f400e8025005a0eec2b082c300a20bec122801113760bb453d827706521204306802110f900f600e8025005a0eec2b082c300a20bec008803d139a21f44dd82ed090209da028c0250eea0bb4070403d89aa0b0c072801d00220c1c0a680bf00f200b46e38ddf04c2158401283bb05f627341768a7b07560c4c30e857f0eca022c18f86ef007a06c40cb8203139d00f61838055040633ca012c02d014a0eec01285250a0e0f8c01e802509fe00b405280111c220cec4e6858505920eaa01ec02d014a009427f8011007a0cec2c2807a807b00b41dd80250a0e029429283e2804b00b405283bb048a00440a68041027601940128ddf00a221ac06080570ac2210c1668878804b01040a6813b00ca1dd4164802d007a009402f8e1100d221f4036c2b500e501a600e8011060e2fbc01683bb07ba01941e480a5067612142a9854d04ee01e415b861d012e020c67f4065805a02941dd82450d9a2714161852b0006063c0bb80c1066e38b202fc041029a04ec016802500be21f415a80731c21017e3ba82cb059201040a6813b005a02941dd80110a56017c13b8481031e0f8c2a888be80bf00b41dd852b003a09bc4818486804b01040a6813b005a009412240599b8e38b2029ccff00970034692403f864e0c94008801d04ee0232016c01101660534020802d00be0bbc167814f00960f24016801d00220c1c0a6804100be0bbc167802917de0afc0fc8cff007e161405d805100b238cc679403f829a0104016801d00220c1c0fc805f057e0bbc167802900960f2467f803f09ae22142af805307c5012e0168011029a010402f82ef0095014e016801d00220c1c0a6804100be0bbc1678029057e07e42b1888509ae141c67f803f0792012e03e8214807f1804679402d829a00b46e3896b021a0afc00e8011060e00fc13081f900ca00540cc80990dd500b66e3814d008200b402b8068807b0054032402d82ee007400883071b8e00fc12982611bbe07e40a68041009600f4029807f031e116403a80b7090e01bc2fb83c90f5a10e42d08353002a3a240168cfe80a7012c01e8dc7007e15c40294069804a01ba032c01d002206c2029c011029a02ec4368585010100f601e8ea8809705dc00e8011060e01e401f82f504c2371c0fc814d008203842848ea9011201bc14c80bb090221f433f832d0eca022a01fcdc70022053471a8337065e0852012c0891c21004600e814d008200446e380250eea04ec0ba810d0b1200fc1078285045209b416185871b86121c044852b00dd00fe0128775029a0044020813b02ea371c08682c90b1200741dd87bd0b0e015c0c6826d01190096012803f0096157c0298e3f0775014e025854712d60afc2a184ff09ae00446e38019029a07e410882cf064e0b9471a82731a0a33cc0fa80930e15012e0088dc7029a012c2b48523054d012e02583bb0022014c05a803f004a0074284818f058609b410581330509012e01f80250095014e01f8025029a0104037804b8a4a38fa01fc0111b8e00740a6856b0ae201d4055402580220534020803f09fa00941ec8832804b009401fc01108523aa40a68041027601b401ec095117d00960088ea91b8e13cc0c78375002210a400c82c304e63414283801d045e135c7548685004a02244b582bf1b6a1dac0294025829a396c008804104da0a140ba831b0141004600e814d0082162403480251cb601bc10880e10a4a00fc1f1801109fa161c14c808d0222066c01e887c807f14942b183d90a110046020814d004a01bc2c48e5b00d20844070852507c600fc7548011011e0c9c1868e350336029a01fc041029a009403780691cb6) (ReplayFast.packedGroup 6 0x4c0088023004e0004039804303110006008801d000a013c4ab80010311009e00980268053007c00980051a12174c2bf8d04802b004c0028011003633ca009c1a5001a00a40098015000602146534015800a00340148d210046017400a8d2f0b1a30e43bb890680531604002401d800a0074014800d156500a600e8027803e06a4002401d8022009c00f805b004a33cc011804101960294062801c804f004401280e3068a0a040068015002600a40258043004e195c54a8121167637145fd4029868a00440068013079a17241fa8bfb116a1672013c57f000900962c18004803f0044002801b8b06013a009c0111a42028c5c940118436001400880230b02353c2bf85830046358c66c8031004a370c0118ba3011201941ea8d5d0f2a0d2400f86671acd001601180051a4600140088023000a004c6b08589004616146b185c319b200c404d8025013a1f8c4a98ba303d2359c01689c1051e35741e98785021206f410f82a08027001401180130036009c0268d4f1ac200a466c803102f21c62014c0230b862454040822b005226546ae85650b4500a648a80810046359c52b80030b0e296c6b185d31069009e00280270102004c0118d4f174605f46b04027802600140118d4f1746358410383d50066155422c87930f2a115413e869d1aba23fc4e0850314b5006e00280108027086c002c01b0052009c01f802b000a006c00983ff0456008c6418d5513a615ec34b82070ace058c5d08827195d00fe00d80270062001400985890062300c6aa822b07fe18dc2c38090804f009c00d80298b12013a013c01b000a004c48a80271aaa2e846ad8207138209246a84027803624540028013085228445d08d51195e081c031401b803600a4009858919f5006e014802719fe001401f805101c6340c158801b011d009e0098005007e00a402880e3075a022c2e98db51b72014c03b802700ae170c0f440579a1e02c46504053807e00a40028051075a022c2e98db51b7226cc6fb80e3009a371c101807100fa01d43fc806f165101460718bef04560b442e98d0900a2265420c8077091e08ec36187ea80a32fbc67f80ed00fd00fe00980291a0a161467d4029801a001601480050b12038a014c0131a41001669480130322013c002803f1a42161406f8056800b014c0028cf517de170c01480511a12174c333873513f61e3c2ae8595032616b2028c05108e900a60148d0900a230c451386e90dde1cec03f87eb143233fa028c8cb00be33fa014c5d306d201442478a4b186100160e280290ba62a1c02c800517f900a60148c0100da0ffc36a40598ba62a1c04640538bba014c67a81c5002a01ac39a80a91bee18c406e405380a601a403c801b19fe022c11985d300b101e60e28005002a01e461f87851a8a031c0588cac80f3174c07e406997120714002801516d201445cf40539b8e014c39a85d300d2001400a8c3f190222545a24069966206cc04540538bba37dc29a80530ba601a40e28005002a289c61f4069881a2cc2029c05300b302a45984053802a0252009c0530026322c0628c4900060c22029c05b1752004e009805b00a601640068b8a80b3020c5c440538026016c5c9801306fa016c34b883703762d8a009c053002601e402c8069132a00345f78dc7012624ac07b898a8107006404180e280f3004c02c807901c6020c6794079803233ca029c079106e014a03cc01300b3161c027401386fa004c02c80191a0a2454606862b00f201a46a1407986fa26540218295014e062434b865680d30ffc03c405981c6013c0348d048027004c0718837009e01a402c8cfe80d300540e285a7007a1cd201bc30b17dd004e050837d00d2004c04f862b006d027e050837d013e2654341893b0ba626bc1158d2e813f008c2b28d25180e01e6115810480d320dc03480a106fa0d14011809f014e2cfc58e822b00f1029e4ca81130d05027e0ea8295104e32cc4f086d3043e26ba034c0a100320df45f7862b00d201664ca809f00b1028648a8019106e022c04fc5d30d05016e0518207013e0f5405086110156029c1a784f10e661ad46dc87290396016c2f088ff131a090421682eb05fe0b1c38f836d047602bc2db88b4814f081c1ea85e308c6119c116898d0f261e5435b869d00b623fc16e80a68157028c10383d5013e1844050831f1d1a23f430186b90d3a118c233866900b61784053c14705fe397a052c00d193d028e04f85dd0142028c26b80a507aa37c46ea827b0cad029605180a10149028e05180a1194d028e22a83d508b20d3c399874d063a027c1ea8459069e17747428d251426195c28a409f813e34ac2bf809f12c20f540518459069e1ccc3a6831d013e028412e80a5994e140c69240a3813e0f5405080a508aa114c26b848f1bca029c0f180a2814f0f54052834b013e1ccc3a6857f014232ac22a84d70a0626246a140a586fa027c050845508a6123c05284d70afe26dc05140a588a6123c22a84d71956140c4db8d42814735042818ca8813f0f5405082070146027c02d86b70f26263428d870d0bc223fc17f82df05e612fc335409f81460f540508441014a26343c987951d0a1a741a588ff06f60b7404f40a5814a035413540a585d60f54052834b06f6027e06a851d013d02961ea8e8505e5028e10383d501420d3c3998e850d6a36e4394805b0bc2)) (q (ReplayFast.packedGroup 4 0x6f400081b90fa23a545a68d691ae601845d34007866e004a001c5870002160c003800b0852000c117809700ce008440e8dc3003e00041e682470026081c0c682710c7e1d244ac40038b06000a003c583000e000e39a8dcf000206e400182ba800f007c000835b0b0608bc04b80490042008c00381d51356057c01d821f100608e400b824d007200d41bb81110c5628dc1d080670292091a011c001045e00bc0b98067046206e200ec587019e007400180cd0045009e00089e680330aa401382a900321b8a013c00100323402012c001134d008e5b883171919007e00089ac803b0004536401b800600040dc4009801206e200ac001060e003c2c18047008a15a42ef8e9502b1004e0008307065e086403d40118dc600046804005817a00060088013002a000431d801b0322013c0028cff0116284c20c80370566327a002c01b002a004c00280110322013c101801d17de007c6e38b8b00b606a200fc011000a004c00d8191009e0fd459984f703510076191807e8037004401280e28003001400880010b06038a000c011000a004c00e8001105e0054101858119f6016c5c58dc717de08ec6dc80991b69000600a80130022006c000801f19fe0fd401280e3040613dc67d858503ee341401e807d1865006e00980050022006c59940018052) (ReplayFast.packedGroup 2 0x800d003d0006008800300020c1a001c191063200641548027004a00740008003000a00240008003000a161c00380870371001e000801f00060014007801b000e01542c180e904e2002c0e881b7043e004c6da8db903e6081c5d340138002007c017804913e6091a005c00f000e015400a89e50b2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29416 : (runProg 6 (evenMask 217) (s29416,get4 s29416 0) p29416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h54 h55 h66 h75 h85 h89 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u118 := (R u54 Z2734 54)
  have good : Claims4 f s29416 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4921,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,Z6136,Z1101,Z1101⟩,⟨Z2004,(R Z7117 u85 85),Z2004,Z2004⟩,Z3000⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5393,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1360,(R (R Z6406 u25 25) u89 89),Z1360,Z1360⟩,⟨Z2178,(R (R Z7342 u75 75) u85 85),Z2178,Z2178⟩,(R Z3262 u119 119)⟩,⟨⟨(R u9 Z528 9),Z5628,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1575 32),Z6652,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2338,(R (R Z7581 u25 25) u89 89),Z2338,Z2338⟩,Z3514⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5865,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1828,Z6949,Z1828,Z1828⟩,⟨(R u114 (R u113 Z2551 113) 114),(R (R Z7730 u25 25) u89 89),(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,Z3773⟩⟩,⟨⟨⟨Z172,Z5098,Z172,Z172⟩,⟨(R u55 Z1152 55),Z6206,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨(R u48 Z2039 48),Z7157,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3051 u115 115) u121 121)⟩,⟨⟨Z350,Z5456,Z350,Z350⟩,⟨(R u32 Z1420 32),(R Z6464 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2215,Z7417,Z2215,Z2215⟩,Z3333⟩,⟨⟨Z621,Z5743,Z621,Z621⟩,⟨(R u32 Z1633 32),(R (R Z6753 u25 25) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7633 u25 25) u85 85) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3613⟩,⟨⟨(R u114 Z927 114),Z5980,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1865,(R (R Z6982 u25 25) u89 89),Z1865,Z1865⟩,(R Z2679 u115 115),Z3825⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5225,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1209 32),(R Z6264 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,(R (R Z7238 u25 25) u89 89),Z2083,Z2083⟩,Z3109⟩,⟨⟨Z404,Z5503,Z404,Z404⟩,⟨Z1474,(R (R Z6507 u25 25) u89 89),Z1474,Z1474⟩,⟨(R u48 Z2259 48),Z7446,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3390⟩,⟨⟨(R Z670 u73 73),Z5787,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1657 96),(R Z6822 u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),(R Z7661 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3651⟩,⟨⟨Z991,Z6028,Z991,Z991⟩,⟨(R Z1919 u97 97),Z7035,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z3869⟩⟩,⟨⟨⟨Z282,Z5323,Z282,Z282⟩,⟨Z1307,(R Z6356 u85 85),Z1307,Z1307⟩,⟨Z2150,(R Z7313 u75 75),Z2150,Z2150⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z497,Z5549,Z497,Z497⟩,⟨(R u32 Z1530 32),Z6564,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2313,(R (R Z7519 u25 25) u89 89),Z2313,Z2313⟩,Z3460⟩,⟨⟨Z724,Z5819,Z724,Z724⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6889 u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R (R Z7699 u25 25) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3724⟩,⟨⟨Z1029,Z6100,Z1029,Z1029⟩,⟨Z1963,Z7082,Z1963,Z1963⟩,Z2949,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4957,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u54 Z1111 54),Z6148,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z2016,(R (R Z7121 u25 25) u89 89),Z2016,Z2016⟩,Z3011⟩,⟨⟨Z331,Z5412,Z331,Z331⟩,⟨Z1378,Z6416,Z1378,Z1378⟩,⟨Z2184,(R (R (R Z7346 u25 25) u75 75) u89 89),Z2184,Z2184⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z588,Z5652,Z588,Z588⟩,⟨(R u32 Z1581 32),Z6704,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2342,(R (R Z7587 u25 25) u89 89),Z2342,Z2342⟩,Z3521⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5872,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1843,(R Z6959 u85 85),Z1843,Z1843⟩,⟨(R u114 (R u113 Z2558 113) 114),Z7747,(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,Z3795⟩⟩,⟨⟨⟨Z176,Z5147,Z176,Z176⟩,⟨(R u55 Z1163 55),Z6228,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨(R u48 Z2047 48),(R Z7181 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3066⟩,⟨⟨Z354,Z5464,Z354,Z354⟩,⟨(R u32 Z1432 32),(R Z6488 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,(R Z7428 u85 85),Z2226,Z2226⟩,Z3341⟩,⟨⟨Z628,Z5749,Z628,Z628⟩,⟨(R u96 Z1645 96),Z6780,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z7637 u25 25) u85 85) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3617⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z5987 u25 25) u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1869,(R (R Z6986 u25 25) u89 89),Z1869,Z1869⟩,(R u54 Z2754 54),Z3852⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5257,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1219 32),(R Z6288 u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u9 Z2099 9),(R (R Z7242 u25 25) u89 89),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3117⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5513,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1502,(R (R Z6512 u25 25) u89 89),Z1502,Z1502⟩,⟨(R u112 Z2274 112),Z7476,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3397⟩,⟨⟨Z695,Z5793,Z695,Z695⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6830 u25 25) u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R Z7675 u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3661⟩,⟨⟨Z1005,Z6045,Z1005,Z1005⟩,⟨Z1924,Z7044,Z1924,Z1924⟩,(R (R Z2887 u118 118) u119 119),Z3874⟩⟩,⟨⟨⟨Z289,Z5337,Z289,Z289⟩,⟨(R Z1330 u25 25),Z6372,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2159,(R Z7323 u75 75),Z2159,Z2159⟩,(R u54 Z3176 54)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5564,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1534 32),Z6578,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2318,Z7524,Z2318,Z2318⟩,Z3489⟩,⟨⟨Z741,Z5834,Z741,Z741⟩,⟨Z1798,(R Z6905 u85 85),Z1798,Z1798⟩,⟨(R u112 Z2477 112),(R (R Z7705 u25 25) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3756⟩,⟨⟨Z1038,Z6112,Z1038,Z1038⟩,⟨(R Z1974 u118 118),Z7086,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2958,Z4814⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z5053,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1138,Z6177,Z1138,Z1138⟩,⟨Z2025,(R (R Z7127 u25 25) u89 89),Z2025,Z2025⟩,(R Z3023 u51 51)⟩,⟨⟨Z342,Z5416,Z342,Z342⟩,⟨Z1404,Z6428,Z1404,Z1404⟩,⟨Z2192,(R (R (R Z7352 u25 25) u75 75) u89 89),Z2192,Z2192⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z606,Z5697,Z606,Z606⟩,⟨(R u96 Z1601 96),Z6718,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2346,Z7597,Z2346,Z2346⟩,Z3563⟩,⟨⟨Z883,Z5956,Z883,Z883⟩,⟨Z1847,Z6968,Z1847,Z1847⟩,⟨Z2646,Z7781,Z2646,Z2646⟩,Z3813⟩⟩,⟨⟨⟨Z186,Z5192,Z186,Z186⟩,⟨Z1191,(R (R Z6246 u75 75) u85 85),Z1191,Z1191⟩,⟨(R u112 Z2061 112),(R Z7215 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3078⟩,⟨⟨Z379,Z5477,Z379,Z379⟩,⟨(R u96 Z1446 96),(R (R Z6497 u25 25) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2237 u75 75),(R (R Z7435 u25 25) u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3359⟩,⟨⟨(R u9 Z637 9),Z5764,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1649 96),(R Z6806 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),(R Z7644 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3633⟩,⟨⟨Z968,Z5994,Z968,Z968⟩,⟨(R (R Z1892 u33 33) u53 53),Z6994,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z3859⟩⟩,⟨⟨⟨Z262,Z5267,Z262,Z262⟩,⟨(R u96 Z1236 96),(R (R Z6306 u25 25) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2130 u97 97) u121 121),Z7265,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R Z3126 u53 53)⟩,⟨⟨Z459,Z5534,Z459,Z459⟩,⟨(R Z1515 u89 89),(R (R Z6532 u25 25) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2281 112),Z7492,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3434⟩,⟨⟨Z704,Z5805,Z704,Z704⟩,⟨Z1749,(R (R Z6836 u25 25) u89 89),Z1749,Z1749⟩,⟨(R u112 Z2436 112),(R (R Z7689 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3670⟩,⟨⟨Z1016,(R (R Z6057 u25 25) u89 89),Z1016,Z1016⟩,⟨(R u54 Z1932 54),(R (R Z7056 u75 75) u85 85),(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R u49 Z2895 49),Z3880⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5369,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1350,Z6391,Z1350,Z1350⟩,⟨Z2166,(R Z7331 u75 75),Z2166,Z2166⟩,(R u55 Z3222 55)⟩,⟨⟨(R u9 Z513 9),Z5582,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1548 96),Z6604,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,Z7554,Z2329,Z2329⟩,Z3498⟩,⟨⟨Z748,Z5849,Z748,Z748⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R (R Z6921 u25 25) u75 75) u89 89),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2481 112),(R (R Z7711 u25 25) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3761⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6120,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1978,Z7097,Z1978,Z1978⟩,(R Z2968 u50 50),Z4841⟩⟩⟩,⟨⟨⟨⟨Z160,Z5064,Z160,Z160⟩,⟨(R (R Z1145 u85 85) u118 118),(R (R Z6190 u25 25) u89 89),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z2029 u119 119),Z7146,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R (R Z3046 u115 115) u121 121)⟩,⟨⟨Z346,Z5430,Z346,Z346⟩,⟨(R Z1411 u75 75),(R Z6456 u85 85),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2205,(R Z7371 u75 75),Z2205,Z2205⟩,Z3322⟩,⟨⟨(R Z616 u75 75),Z5713,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1605 96),Z6728,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),Z7603,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3579⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z5966 u75 75),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1853,(R Z6974 u85 85),Z1853,Z1853⟩,⟨(R (R Z2650 u50 50) u51 51),Z7815,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3821⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5220,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R (R Z6251 u25 25) u75 75) u89 89),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2070 112),(R (R (R Z7227 u25 25) u85 85) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3104⟩,⟨⟨Z391,Z5484,Z391,Z391⟩,⟨(R u96 Z1456 96),(R (R Z6503 u25 25) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,(R (R Z7441 u25 25) u89 89),Z2242,Z2242⟩,Z3380⟩,⟨⟨(R Z665 u73 73),Z5779,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1653 96),Z6815,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),(R Z7651 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3642⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z6006,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1899,Z7009,Z1899,Z1899⟩,(R u55 Z2807 55),Z3863⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5308,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),Z6340,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,(R Z7306 u75 75),Z2136,Z2136⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z471,Z5541,Z471,Z471⟩,⟨(R u32 Z1520 32),Z6544,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2300,(R (R Z7513 u25 25) u89 89),Z2300,Z2300⟩,Z3454⟩,⟨⟨Z719,Z5813,Z719,Z719⟩,⟨(R (R Z1760 u66 66) u97 97),Z6848,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2465 48),(R (R Z7695 u25 25) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3710⟩,⟨⟨Z1022,Z6064,Z1022,Z1022⟩,⟨Z1954,(R Z7060 u75 75),Z1954,Z1954⟩,(R u49 Z2907 49),Z4751⟩⟩,⟨⟨⟨Z308,Z5381,Z308,Z308⟩,⟨(R Z1356 u89 89),Z6400,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2170,(R (R Z7335 u75 75) u85 85),Z2170,Z2170⟩,Z3234⟩,⟨⟨Z519,Z5597,Z519,Z519⟩,⟨(R u96 Z1558 96),Z6624,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2334,(R Z7571 u85 85),Z2334,Z2334⟩,Z3505⟩,⟨⟨(R Z771 u75 75),Z5859,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1819,(R (R Z6935 u25 25) u89 89),Z1819,Z1819⟩,⟨(R u112 Z2485 112),(R (R Z7717 u25 25) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3765⟩,⟨⟨Z1095,(R (R Z6128 u25 25) u89 89),Z1095,Z1095⟩,⟨(R u55 Z1991 55),Z7104,(R u55 Z1991 55),(R u55 Z1991 55)⟩,(R u114 Z2989 114),Z4900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4940,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u54 Z1102 54),Z6138,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z2007,(R (R Z7118 u25 25) u89 89),Z2007,Z2007⟩,Z3005⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5394,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1368,(R (R Z6407 u25 25) u89 89),Z1368,Z1368⟩,⟨Z2180,(R (R (R Z7343 u25 25) u75 75) u89 89),Z2180,Z2180⟩,Z3264⟩,⟨⟨Z531,Z5634,Z531,Z531⟩,⟨(R u32 Z1577 32),Z6664,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2339,(R (R Z7582 u25 25) u89 89),Z2339,Z2339⟩,Z3515⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5869,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1834,Z6950,Z1834,Z1834⟩,⟨(R u114 (R u113 Z2552 113) 114),(R (R Z7731 u25 25) u89 89),(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,Z3774⟩⟩,⟨⟨⟨Z173,Z5101,Z173,Z173⟩,⟨Z1159,Z6208,Z1159,Z1159⟩,⟨(R u48 Z2041 48),Z7161,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3054⟩,⟨⟨Z351,Z5460,Z351,Z351⟩,⟨(R u32 Z1424 32),(R Z6468 u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,Z7421,Z2217,Z2217⟩,Z3335⟩,⟨⟨Z622,Z5746,Z622,Z622⟩,⟨(R u32 Z1642 32),(R Z6766 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z7634 u25 25) u85 85) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3614⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z5984 u85 85),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1866,(R (R Z6983 u25 25) u89 89),Z1866,Z1866⟩,(R u54 Z2748 54),Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5227,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1212 32),(R Z6266 u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u9 Z2090 9),(R (R Z7239 u25 25) u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3111⟩,⟨⟨Z405,Z5504,Z405,Z405⟩,⟨Z1480,(R (R Z6508 u25 25) u89 89),Z1480,Z1480⟩,⟨(R u48 Z2261 48),Z7451,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3393⟩,⟨⟨Z671,Z5788,Z671,Z671⟩,⟨(R u96 Z1658 96),(R Z6823 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),(R Z7664 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3656⟩,⟨⟨Z992,Z6032,Z992,Z992⟩,⟨(R (R Z1920 u97 97) u117 117),Z7040,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u55 (R u54 Z2841 54) 55),Z3870⟩⟩,⟨⟨⟨Z283,Z5325,Z283,Z283⟩,⟨Z1325,Z6362,Z1325,Z1325⟩,⟨Z2153,(R Z7314 u75 75),Z2153,Z2153⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z498,Z5550,Z498,Z498⟩,⟨(R u32 Z1531 32),Z6568,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,(R (R Z7520 u25 25) u89 89),Z2314,Z2314⟩,Z3465⟩,⟨⟨Z735,Z5828,Z735,Z735⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6890 u25 25) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R (R Z7702 u25 25) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3733⟩,⟨⟨Z1031,Z6104,Z1031,Z1031⟩,⟨(R Z1971 u118 118),(R Z7083 u85 85),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2952,Z4799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4971,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u54 Z1113 54),Z6160,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2018,(R (R Z7122 u25 25) u89 89),Z2018,Z2018⟩,Z3018⟩,⟨⟨Z332,Z5413,Z332,Z332⟩,⟨Z1380,Z6418,Z1380,Z1380⟩,⟨Z2185,(R (R (R Z7347 u25 25) u75 75) u89 89),Z2185,Z2185⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z590,Z5671,Z590,Z590⟩,⟨(R u32 Z1582 32),Z6708,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,Z7588,Z2343,Z2343⟩,Z3522⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5906 u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1844,(R (R Z6960 u25 25) u89 89),Z1844,Z1844⟩,⟨(R (R u114 Z2574 114) u118 118),Z7751,(R (R u114 Z2574 114) u118 118),(R (R u114 Z2574 114) u118 118)⟩,Z3799⟩⟩,⟨⟨⟨Z177,Z5158,Z177,Z177⟩,⟨(R u55 Z1164 55),(R Z6236 u75 75),(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R u48 Z2048 48),(R (R Z7191 u25 25) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3067⟩,⟨⟨Z374,Z5469,Z374,Z374⟩,⟨(R u96 Z1440 96),(R Z6492 u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2227,(R Z7431 u85 85),Z2227,Z2227⟩,Z3351⟩,⟨⟨(R u9 Z630 9),Z5752,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1646 96),(R (R Z6782 u25 25) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7640 u25 25) u85 85) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3619⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z5988 u25 25) u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1870,(R (R Z6989 u25 25) u89 89),Z1870,Z1870⟩,(R u54 (R (R Z2755 u50 50) u53 53) 54),Z3854⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5263,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1221 32),Z6293,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u9 Z2102 9),(R (R Z7245 u25 25) u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3118⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5524,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1508,(R (R Z6522 u25 25) u89 89),Z1508,Z1508⟩,⟨(R u112 Z2275 112),Z7486,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3399⟩,⟨⟨Z697,Z5794,Z697,Z697⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6831 u25 25) u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R Z7677 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3663⟩,⟨⟨Z1009,Z6046,Z1009,Z1009⟩,⟨(R u54 Z1927 54),Z7045,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R (R Z2888 u118 118) u119 119),Z3875⟩⟩,⟨⟨⟨Z293,Z5357,Z293,Z293⟩,⟨Z1333,Z6377,Z1333,Z1333⟩,⟨Z2162,(R Z7325 u75 75),Z2162,Z2162⟩,Z3181⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5565,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1535 32),Z6580,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,Z7531,Z2326,Z2326⟩,Z3491⟩,⟨⟨Z742,Z5835,Z742,Z742⟩,⟨Z1800,(R (R Z6906 u25 25) u89 89),Z1800,Z1800⟩,⟨(R u112 Z2478 112),(R (R Z7706 u25 25) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3758⟩,⟨⟨Z1039,Z6114,Z1039,Z1039⟩,⟨(R Z1975 u118 118),Z7087,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2959,Z4816⟩⟩⟩,⟨⟨⟨⟨Z141,Z5056,Z141,Z141⟩,⟨(R Z1142 u85 85),Z6182,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2026 u119 119),Z7128,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R Z3025 u51 51)⟩,⟨⟨Z343,Z5417,Z343,Z343⟩,⟨(R (R Z1407 u75 75) u89 89),Z6440,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2201,(R Z7354 u75 75),Z2201,Z2201⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z607,Z5704,Z607,Z607⟩,⟨(R u96 Z1602 96),(R (R Z6720 u25 25) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),Z7598,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3564⟩,⟨⟨Z894,Z5958,Z894,Z894⟩,⟨Z1848,(R (R (R Z6971 u25 25) u85 85) u89 89),Z1848,Z1848⟩,⟨Z2647,Z7800,Z2647,Z2647⟩,Z3816⟩⟩,⟨⟨⟨Z187,Z5196,Z187,Z187⟩,⟨(R Z1195 u85 85),(R (R Z6248 u75 75) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2064 112),(R (R Z7216 u25 25) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3080⟩,⟨⟨Z380,Z5478,Z380,Z380⟩,⟨(R u96 Z1450 96),(R (R Z6498 u25 25) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2238 u75 75),(R (R Z7436 u25 25) u89 89),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3372⟩,⟨⟨Z648,Z5765,Z648,Z648⟩,⟨(R u96 Z1650 96),(R (R Z6807 u25 25) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),(R Z7645 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3635⟩,⟨⟨Z979,Z5996,Z979,Z979⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6995,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u55 Z2795 55),Z3860⟩⟩,⟨⟨⟨Z263,Z5269,Z263,Z263⟩,⟨(R u96 Z1238 96),(R (R Z6308 u25 25) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z7296 u25 25) u75 75) u89 89),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R Z3130 u53 53)⟩,⟨⟨(R u9 Z465 9),Z5536,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R Z1516 u85 85),Z6534,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2286 112),(R (R (R Z7501 u25 25) u85 85) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3436⟩,⟨⟨Z706,Z5807,Z706,Z706⟩,⟨(R u114 Z1750 114),(R (R Z6837 u25 25) u89 89),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u112 Z2437 112),(R (R Z7690 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3703⟩,⟨⟨Z1017,(R (R Z6058 u25 25) u89 89),Z1017,Z1017⟩,⟨(R u54 Z1934 54),(R (R (R Z7057 u25 25) u75 75) u89 89),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u49 Z2898 49),Z3881⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5370,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1353,Z6392,Z1353,Z1353⟩,⟨Z2167,(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),Z2167,Z2167⟩,(R u55 Z3225 55)⟩,⟨⟨(R u9 Z515 9),Z5583,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1549 96),Z6608,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2330,(R (R (R Z7567 u25 25) u85 85) u89 89),Z2330,Z2330⟩,Z3500⟩,⟨⟨Z749,Z5852,Z749,Z749⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6923 u75 75),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2482 112),(R (R Z7712 u25 25) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3762⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6122 u85 85),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u55 Z1980 55),Z7098,(R u55 Z1980 55),(R u55 Z1980 55)⟩,(R Z2970 u50 50),Z4848⟩⟩⟩,⟨⟨⟨⟨Z161,Z5068,Z161,Z161⟩,⟨(R (R Z1146 u85 85) u118 118),(R (R Z6191 u25 25) u89 89),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2030,Z7149,Z2030,Z2030⟩,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨Z347,Z5434,Z347,Z347⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z6458 u85 85),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2209,(R Z7374 u75 75),Z2209,Z2209⟩,Z3326⟩,⟨⟨Z617,Z5721,Z617,Z617⟩,⟨(R u96 Z1606 96),(R (R Z6737 u25 25) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),Z7612,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3589⟩,⟨⟨Z920,(R Z5968 u75 75),Z920,Z920⟩,⟨Z1854,(R Z6975 u85 85),Z1854,Z1854⟩,⟨(R (R Z2651 u50 50) u51 51),Z7817,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3822⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5221,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1199 u119 119),(R (R (R Z6252 u25 25) u75 75) u89 89),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2071 112),(R Z7231 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3105⟩,⟨⟨Z392,Z5486,Z392,Z392⟩,⟨(R u96 Z1457 96),(R (R Z6504 u25 25) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R (R Z7442 u25 25) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3384⟩,⟨⟨(R Z666 u73 73),Z5784,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1654 96),(R (R (R Z6818 u25 25) u85 85) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2408 48),(R Z7653 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3644⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z6008,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1901,Z7016,Z1901,Z1901⟩,(R u55 (R (R Z2808 u51 51) u53 53) 55),Z3864⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5309,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),Z6348,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,(R (R (R Z7309 u25 25) u75 75) u89 89),Z2144,Z2144⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z472,Z5543,Z472,Z472⟩,⟨(R u32 Z1521 32),Z6546,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2303,(R (R Z7514 u25 25) u89 89),Z2303,Z2303⟩,Z3455⟩,⟨⟨Z720,Z5814,Z720,Z720⟩,⟨Z1765,Z6857,Z1765,Z1765⟩,⟨(R u48 Z2467 48),(R (R Z7696 u25 25) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3713⟩,⟨⟨Z1023,Z6068,Z1023,Z1023⟩,⟨Z1955,(R Z7061 u75 75),Z1955,Z1955⟩,(R u49 Z2910 49),Z4769⟩⟩,⟨⟨⟨Z309,Z5386,Z309,Z309⟩,⟨(R Z1357 u89 89),(R Z6402 u85 85),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2171,(R (R Z7336 u75 75) u85 85),Z2171,Z2171⟩,Z3250⟩,⟨⟨Z522,Z5604,Z522,Z522⟩,⟨(R u96 Z1559 96),Z6628,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2335,(R (R Z7578 u25 25) u89 89),Z2335,Z2335⟩,Z3506⟩,⟨⟨(R Z773 u75 75),Z5862,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1820,Z6940,Z1820,Z1820⟩,⟨(R u112 Z2487 112),(R (R Z7720 u25 25) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3767⟩,⟨⟨Z1096,Z6130,Z1096,Z1096⟩,⟨(R u55 Z1993 55),(R (R (R Z7107 u25 25) u85 85) u89 89),(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R u114 Z2992 114),Z4901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z4942,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u54 Z1104 54),Z6140,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨Z2010,(R (R Z7119 u25 25) u89 89),Z2010,Z2010⟩,Z3006⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5399,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1369,(R (R Z6408 u25 25) u89 89),Z1369,Z1369⟩,⟨Z2182,(R (R (R Z7344 u25 25) u75 75) u89 89),Z2182,Z2182⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z565,Z5647,Z565,Z565⟩,⟨(R u32 Z1578 32),Z6668,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2340,(R (R Z7585 u25 25) u89 89),Z2340,Z2340⟩,Z3517⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5870,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1839,Z6952,Z1839,Z1839⟩,⟨(R u114 (R u113 Z2556 113) 114),(R (R Z7732 u25 25) u89 89),(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,Z3793⟩⟩,⟨⟨⟨Z174,Z5137,Z174,Z174⟩,⟨Z1160,Z6212,Z1160,Z1160⟩,⟨(R u48 Z2044 48),(R Z7173 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3060⟩,⟨⟨Z352,Z5462,Z352,Z352⟩,⟨(R u32 Z1426 32),(R Z6472 u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,Z7422,Z2218,Z2218⟩,Z3337⟩,⟨⟨(R u9 Z624 9),Z5747,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1643 96),(R (R (R Z6768 u25 25) u75 75) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7635 u25 25) u85 85) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3615⟩,⟨⟨Z936,(R (R Z5985 u25 25) u89 89),Z936,Z936⟩,⟨Z1867,(R (R Z6984 u25 25) u89 89),Z1867,Z1867⟩,(R u54 Z2749 54),Z3842⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5231,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1215 32),(R Z6272 u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u9 Z2093 9),(R (R Z7240 u25 25) u89 89),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3112⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5505,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1486,(R (R Z6509 u25 25) u89 89),Z1486,Z1486⟩,⟨(R u112 Z2269 112),Z7452,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3394⟩,⟨⟨Z676,Z5789,Z676,Z676⟩,⟨Z1712,(R Z6828 u85 85),Z1712,Z1712⟩,⟨(R u112 Z2430 112),(R Z7666 u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3658⟩,⟨⟨Z993,Z6036,Z993,Z993⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7041 u85 85),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R u55 (R u54 Z2843 54) 55),Z3872⟩⟩,⟨⟨⟨Z287,Z5330,Z287,Z287⟩,⟨Z1327,Z6364,Z1327,Z1327⟩,⟨Z2154,(R (R Z7320 u75 75) u85 85),Z2154,Z2154⟩,Z3158⟩,⟨⟨Z501,Z5555,Z501,Z501⟩,⟨(R u32 Z1532 32),Z6570,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,(R (R Z7521 u25 25) u89 89),Z2315,Z2315⟩,Z3467⟩,⟨⟨Z738,Z5832,Z738,Z738⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6892,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R (R Z7703 u25 25) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3739⟩,⟨⟨Z1036,(R Z6108 u75 75),Z1036,Z1036⟩,⟨Z1972,(R (R Z7084 u25 25) u89 89),Z1972,Z1972⟩,Z2953,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5001,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u54 Z1114 54),Z6164,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2021,(R (R Z7125 u25 25) u89 89),Z2021,Z2021⟩,(R Z3020 u51 51)⟩,⟨⟨Z333,Z5414,Z333,Z333⟩,⟨(R Z1383 u25 25),Z6420,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2188,(R (R (R Z7350 u25 25) u75 75) u89 89),Z2188,Z2188⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z591,Z5679,Z591,Z591⟩,⟨(R u96 Z1599 96),Z6712,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2344,Z7590,Z2344,Z2344⟩,Z3524⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5930,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1845,Z6964,Z1845,Z1845⟩,⟨Z2628,Z7753,Z2628,Z2628⟩,Z3800⟩⟩,⟨⟨⟨Z184,Z5186,Z184,Z184⟩,⟨(R u55 Z1167 55),(R Z6240 u75 75),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2050 48),(R (R Z7204 u25 25) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3075⟩,⟨⟨Z377,Z5473,Z377,Z377⟩,⟨(R u96 Z1444 96),(R (R Z6494 u25 25) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2229,(R Z7433 u85 85),Z2229,Z2229⟩,Z3352⟩,⟨⟨(R u9 Z631 9),Z5757,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1647 96),(R (R Z6795 u25 25) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z7641 u25 25) u85 85) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3620⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5990,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1871,(R (R Z6990 u25 25) u89 89),Z1871,Z1871⟩,(R u54 (R (R Z2756 u50 50) u53 53) 54),Z3855⟩⟩,⟨⟨⟨Z247,Z5264,Z247,Z247⟩,⟨(R u96 Z1229 96),Z6296,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2104 u33 33),(R (R Z7246 u25 25) u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3121⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5526,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6524 u25 25) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z7490 u25 25) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3432⟩,⟨⟨Z702,Z5798,Z702,Z702⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6832 u25 25) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R Z7686 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3665⟩,⟨⟨Z1014,Z6048,Z1014,Z1014⟩,⟨(R u54 Z1930 54),(R Z7054 u75 75),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R (R Z2890 u118 118) u119 119),Z3876⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5362,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1347,Z6380,Z1347,Z1347⟩,⟨Z2164,(R Z7326 u75 75),Z2164,Z2164⟩,(R Z3210 u118 118)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5577,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1546 96),Z6592,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2327,Z7536,Z2327,Z2327⟩,Z3495⟩,⟨⟨Z743,Z5837,Z743,Z743⟩,⟨Z1809,(R Z6917 u75 75),Z1809,Z1809⟩,⟨(R u112 Z2479 112),(R (R Z7709 u25 25) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3759⟩,⟨⟨Z1040,Z6116,Z1040,Z1040⟩,⟨(R Z1976 u118 118),Z7089,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2962,Z4818⟩⟩⟩,⟨⟨⟨⟨Z158,Z5058,Z158,Z158⟩,⟨(R (R Z1143 u85 85) u118 118),Z6184,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z2027 u119 119),Z7138,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3035⟩,⟨⟨Z344,Z5423,Z344,Z344⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R (R Z6450 u25 25) u85 85) u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2203,(R Z7364 u75 75),Z2203,Z2203⟩,Z3318⟩,⟨⟨(R Z613 u75 75),Z5706,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1603 96),Z6722,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),Z7599,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3566⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5960,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1850,(R Z6972 u85 85),Z1850,Z1850⟩,⟨Z2648,Z7802,Z2648,Z2648⟩,Z3817⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5202,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R (R Z6249 u25 25) u75 75) u89 89),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u112 Z2065 112),Z7221,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3099⟩,⟨⟨Z382,Z5479,Z382,Z382⟩,⟨(R u96 Z1451 96),(R (R Z6499 u25 25) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2239 u75 75),(R (R Z7437 u25 25) u89 89),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3375⟩,⟨⟨Z653,Z5766,Z653,Z653⟩,⟨(R u96 Z1651 96),Z6809,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),(R Z7646 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3639⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6000,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7000,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u55 Z2796 55),Z3861⟩⟩,⟨⟨⟨Z267,Z5283,Z267,Z267⟩,⟨(R u96 Z1241 96),Z6318,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7298 u75 75),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,(R Z3131 u53 53)⟩,⟨⟨(R u9 Z466 9),Z5538,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6536,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),(R Z7503 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3437⟩,⟨⟨Z714,Z5811,Z714,Z714⟩,⟨(R u114 Z1752 114),(R (R Z6838 u25 25) u89 89),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u48 Z2458 48),(R (R Z7691 u25 25) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3704⟩,⟨⟨Z1018,(R (R Z6059 u25 25) u89 89),Z1018,Z1018⟩,⟨(R u54 Z1943 54),(R Z7058 u75 75),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u49 Z2901 49),Z3885⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5373,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1354 u89 89),Z6396,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2168,(R (R Z7333 u75 75) u85 85),Z2168,Z2168⟩,(R u55 Z3228 55)⟩,⟨⟨(R u9 Z516 9),Z5584,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1556 96),Z6620,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,(R Z7568 u85 85),Z2332,Z2332⟩,Z3501⟩,⟨⟨Z764,Z5857,Z764,Z764⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6926 u75 75),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2483 112),(R (R Z7715 u25 25) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3763⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6124 u85 85),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u55 Z1989 55),Z7099,(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R Z2971 u50 50),Z4860⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5072,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1147 u118 118),(R (R Z6192 u25 25) u89 89),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2032 48),Z7150,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3048 u121 121)⟩,⟨⟨Z348,Z5453,Z348,Z348⟩,⟨(R u32 Z1414 32),(R Z6460 u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2212,(R (R Z7400 u25 25) u89 89),Z2212,Z2212⟩,Z3328⟩,⟨⟨Z618,Z5728,Z618,Z618⟩,⟨(R u96 Z1608 96),Z6740,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),Z7616,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3593⟩,⟨⟨(R u114 Z922 114),Z5976,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1857,(R Z6979 u85 85),Z1857,Z1857⟩,⟨(R (R Z2652 u50 50) u51 51),Z7822,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3823⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5223,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z6257 u75 75),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2073 112),(R Z7235 u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3106⟩,⟨⟨Z401,Z5487,Z401,Z401⟩,⟨(R u96 Z1458 96),(R (R Z6505 u25 25) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),(R (R Z7443 u25 25) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3385⟩,⟨⟨(R Z667 u73 73),Z5785,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1655 96),(R Z6819 u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2409 48),(R Z7659 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3645⟩,⟨⟨Z989,Z6020,Z989,Z989⟩,⟨Z1906,Z7019,Z1906,Z1906⟩,(R u55 (R (R Z2809 u51 51) u53 53) 55),Z3866⟩⟩,⟨⟨⟨Z276,Z5312,Z276,Z276⟩,⟨(R u96 Z1247 96),Z6350,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2145,(R Z7310 u75 75),Z2145,Z2145⟩,(R Z3154 u121 121)⟩,⟨⟨Z475,Z5547,Z475,Z475⟩,⟨(R u32 Z1522 32),Z6548,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2306,(R (R Z7515 u25 25) u89 89),Z2306,Z2306⟩,Z3456⟩,⟨⟨Z721,Z5815,Z721,Z721⟩,⟨(R (R Z1786 u33 33) u51 51),Z6863,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z7697 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3715⟩,⟨⟨Z1024,Z6080,Z1024,Z1024⟩,⟨Z1957,(R Z7062 u75 75),Z1957,Z1957⟩,Z2946,Z4772⟩⟩,⟨⟨⟨Z310,Z5388,Z310,Z310⟩,⟨(R Z1358 u89 89),(R Z6404 u85 85),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2172,(R (R Z7337 u75 75) u85 85),Z2172,Z2172⟩,(R Z3258 u119 119)⟩,⟨⟨(R u9 Z524 9),Z5618,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1573 32),Z6632,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2336,(R (R Z7579 u25 25) u89 89),Z2336,Z2336⟩,Z3510⟩,⟨⟨Z774,Z5863,Z774,Z774⟩,⟨Z1821,Z6946,Z1821,Z1821⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R Z7721 u25 25) u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3769⟩,⟨⟨(R u54 Z1099 54),Z6132,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨(R u55 Z1994 55),(R Z7108 u85 85),(R u55 Z1994 55),(R u55 Z1994 55)⟩,(R Z2995 u121 121),Z4903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z4946,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u54 Z1105 54),Z6146,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z2014,(R (R Z7120 u25 25) u89 89),Z2014,Z2014⟩,Z3009⟩,⟨⟨Z328,Z5408,Z328,Z328⟩,⟨Z1377,Z6412,Z1377,Z1377⟩,⟨Z2183,(R (R (R Z7345 u25 25) u75 75) u89 89),Z2183,Z2183⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z567,Z5649,Z567,Z567⟩,⟨(R u32 Z1580 32),Z6672,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,(R (R Z7586 u25 25) u89 89),Z2341,Z2341⟩,Z3519⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5871,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1840,Z6953,Z1840,Z1840⟩,⟨(R u114 (R u113 Z2557 113) 114),Z7741,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,Z3794⟩⟩,⟨⟨⟨Z175,Z5143,Z175,Z175⟩,⟨(R u55 Z1161 55),Z6224,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨(R u48 Z2045 48),(R (R (R Z7177 u25 25) u75 75) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3061⟩,⟨⟨Z353,Z5463,Z353,Z353⟩,⟨(R u32 Z1431 32),(R Z6484 u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2223,(R (R (R Z7423 u25 25) u85 85) u89 89),Z2223,Z2223⟩,Z3339⟩,⟨⟨(R u9 Z625 9),Z5748,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1644 96),(R Z6771 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z7636 u25 25) u85 85) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3616⟩,⟨⟨Z941,(R (R Z5986 u25 25) u89 89),Z941,Z941⟩,⟨Z1868,(R (R Z6985 u25 25) u89 89),Z1868,Z1868⟩,(R u54 Z2750 54),Z3847⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5250,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1218 32),(R Z6284 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u9 Z2096 9),(R (R Z7241 u25 25) u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3115⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5508,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R Z1489 u25 25),(R (R Z6510 u25 25) u89 89),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2273 112),Z7468,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3395⟩,⟨⟨Z694,Z5792,Z694,Z694⟩,⟨Z1723,(R (R Z6829 u25 25) u89 89),Z1723,Z1723⟩,⟨(R u112 Z2431 112),(R Z7667 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3660⟩,⟨⟨Z999,(R Z6040 u75 75),Z999,Z999⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7042 u25 25) u89 89),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u55 (R u54 Z2844 54) 55),Z3873⟩⟩,⟨⟨⟨Z288,Z5336,Z288,Z288⟩,⟨(R Z1328 u25 25),Z6368,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2156,(R (R (R Z7321 u25 25) u75 75) u89 89),Z2156,Z2156⟩,(R u54 Z3163 54)⟩,⟨⟨Z504,Z5557,Z504,Z504⟩,⟨(R u32 Z1533 32),Z6572,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2316,Z7522,Z2316,Z2316⟩,Z3488⟩,⟨⟨Z739,Z5833,Z739,Z739⟩,⟨Z1796,Z6904,Z1796,Z1796⟩,⟨(R u112 Z2476 112),(R (R Z7704 u25 25) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3741⟩,⟨⟨Z1037,Z6110,Z1037,Z1037⟩,⟨(R Z1973 u118 118),Z7085,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2956,Z4809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5022,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1133,Z6168,Z1133,Z1133⟩,⟨(R Z2024 u119 119),(R (R Z7126 u25 25) u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R Z3021 u51 51)⟩,⟨⟨Z336,Z5415,Z336,Z336⟩,⟨Z1395,Z6426,Z1395,Z1395⟩,⟨Z2189,(R (R (R Z7351 u25 25) u75 75) u89 89),Z2189,Z2189⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z605,Z5692,Z605,Z605⟩,⟨(R u96 Z1600 96),Z6714,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2345,Z7591,Z2345,Z2345⟩,Z3525⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5942,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1846,Z6965,Z1846,Z1846⟩,⟨Z2645,Z7758,Z2645,Z2645⟩,Z3810⟩⟩,⟨⟨⟨Z185,Z5189,Z185,Z185⟩,⟨Z1180,(R Z6244 u75 75),Z1180,Z1180⟩,⟨(R u112 Z2058 112),Z7206,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3077⟩,⟨⟨Z378,Z5476,Z378,Z378⟩,⟨(R u96 Z1445 96),(R (R Z6496 u25 25) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2232,(R (R Z7434 u25 25) u89 89),Z2232,Z2232⟩,Z3357⟩,⟨⟨Z634,Z5759,Z634,Z634⟩,⟨(R u96 Z1648 96),Z6799,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),(R (R (R Z7642 u25 25) u85 85) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3632⟩,⟨⟨Z967,Z5992,Z967,Z967⟩,⟨Z1873,(R (R Z6991 u25 25) u89 89),Z1873,Z1873⟩,(R u54 (R (R Z2757 u50 50) u53 53) 54),Z3858⟩⟩,⟨⟨⟨Z261,Z5266,Z261,Z261⟩,⟨(R u96 Z1235 96),(R Z6304 u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,(R (R Z7247 u25 25) u89 89),Z2110,Z2110⟩,Z3124⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5531,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6528 u25 25) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z7491,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3433⟩,⟨⟨Z703,Z5803,Z703,Z703⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6833 u25 25) u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R (R Z7688 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3668⟩,⟨⟨Z1015,(R Z6056 u85 85),Z1015,Z1015⟩,⟨Z1931,(R Z7055 u75 75),Z1931,Z1931⟩,(R Z2892 u118 118),Z3878⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5363,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1349,Z6389,Z1349,Z1349⟩,⟨Z2165,(R Z7330 u75 75),Z2165,Z2165⟩,Z3211⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5581,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1547 96),Z6600,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2328,Z7549,Z2328,Z2328⟩,Z3496⟩,⟨⟨Z747,Z5848,Z747,Z747⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6920 u75 75) u85 85),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2480 112),(R (R Z7710 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3760⟩,⟨⟨Z1041,Z6118,Z1041,Z1041⟩,⟨Z1977,(R (R Z7096 u25 25) u89 89),Z1977,Z1977⟩,Z2965,Z4822⟩⟩⟩,⟨⟨⟨⟨Z159,Z5062,Z159,Z159⟩,⟨(R (R Z1144 u85 85) u118 118),(R (R Z6189 u25 25) u89 89),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z2028 u119 119),Z7139,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3044⟩,⟨⟨Z345,Z5427,Z345,Z345⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R (R Z6452 u25 25) u85 85) u89 89),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2204,(R Z7370 u75 75),Z2204,Z2204⟩,Z3320⟩,⟨⟨(R Z614 u75 75),Z5707,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1604 96),Z6725,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),Z7602,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3569⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5964,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1852,(R Z6973 u85 85),Z1852,Z1852⟩,⟨(R (R Z2649 u50 50) u51 51),Z7806,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3820⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5213,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1197 u85 85) u119 119),(R (R (R Z6250 u25 25) u75 75) u89 89),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 Z2067 112),Z7226,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3101⟩,⟨⟨Z383,Z5480,Z383,Z383⟩,⟨(R u96 Z1452 96),(R (R Z6502 u25 25) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2240 u75 75),(R (R Z7438 u25 25) u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3378⟩,⟨⟨Z664,Z5767,Z664,Z664⟩,⟨(R u96 Z1652 96),Z6811,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),(R Z7649 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3641⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z6004,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7003,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u55 Z2797 55),Z3862⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5306,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1242 96),Z6328,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7301 u75 75),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3134⟩,⟨⟨(R u9 Z469 9),Z5540,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6540,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2295,(R (R Z7512 u25 25) u89 89),Z2295,Z2295⟩,Z3452⟩,⟨⟨Z715,Z5812,Z715,Z715⟩,⟨(R u114 Z1755 114),Z6840,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u48 Z2462 48),(R (R Z7694 u25 25) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3708⟩,⟨⟨Z1019,Z6062,Z1019,Z1019⟩,⟨Z1951,(R Z7059 u75 75),Z1951,Z1951⟩,(R u49 Z2904 49),Z4742⟩⟩,⟨⟨⟨Z300,Z5374,Z300,Z300⟩,⟨(R Z1355 u89 89),Z6398,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2169,(R (R Z7334 u75 75) u85 85),Z2169,Z2169⟩,(R u55 Z3229 55)⟩,⟨⟨Z518,Z5586,Z518,Z518⟩,⟨(R u96 Z1557 96),Z6622,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,(R Z7569 u85 85),Z2333,Z2333⟩,Z3503⟩,⟨⟨Z765,Z5858,Z765,Z765⟩,⟨Z1818,(R Z6934 u85 85),Z1818,Z1818⟩,⟨(R u112 Z2484 112),(R (R Z7716 u25 25) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3764⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z6126 u25 25) u89 89),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1990,Z7100,Z1990,Z1990⟩,Z2988,Z4874⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5091,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1148,Z6196,Z1148,Z1148⟩,⟨(R u48 Z2035 48),Z7151,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨Z349,Z5455,Z349,Z349⟩,⟨(R u32 Z1418 32),(R Z6462 u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2214,(R (R Z7412 u25 25) u89 89),Z2214,Z2214⟩,Z3331⟩,⟨⟨(R u9 Z619 9),Z5731,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1629 32),Z6751,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),Z7620,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3595⟩,⟨⟨(R u114 Z924 114),Z5978,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1859,(R Z6981 u85 85),Z1859,Z1859⟩,(R u114 Z2670 114),Z3824⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5224,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1206 32),(R Z6262 u75 75),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2074 112),(R Z7237 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3108⟩,⟨⟨Z403,Z5490,Z403,Z403⟩,⟨Z1466,(R (R Z6506 u25 25) u89 89),Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z7445,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3388⟩,⟨⟨(R Z669 u73 73),Z5786,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1656 96),(R Z6821 u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2410 48),(R Z7660 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3649⟩,⟨⟨Z990,Z6024,Z990,Z990⟩,⟨(R (R Z1918 u97 97) u117 117),Z7021,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z3868⟩⟩,⟨⟨⟨Z281,Z5314,Z281,Z281⟩,⟨Z1250,Z6352,Z1250,Z1250⟩,⟨Z2146,(R Z7311 u75 75),Z2146,Z2146⟩,(R Z3155 u117 117)⟩,⟨⟨Z478,Z5548,Z478,Z478⟩,⟨(R u32 Z1523 32),Z6560,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2312,(R (R Z7516 u25 25) u89 89),Z2312,Z2312⟩,Z3458⟩,⟨⟨Z723,Z5816,Z723,Z723⟩,⟨(R (R Z1787 u3 3) u33 33),Z6887,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2472 112),(R (R Z7698 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3716⟩,⟨⟨Z1025,Z6092,Z1025,Z1025⟩,⟨Z1959,(R (R Z7071 u25 25) u89 89),Z1959,Z1959⟩,Z2947,Z4774⟩⟩,⟨⟨⟨Z320,Z5389,Z320,Z320⟩,⟨Z1359,(R (R Z6405 u25 25) u89 89),Z1359,Z1359⟩,⟨Z2177,(R (R Z7340 u75 75) u85 85),Z2177,Z2177⟩,(R Z3261 u119 119)⟩,⟨⟨(R u9 Z525 9),Z5621,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1574 32),Z6644,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2337,(R (R Z7580 u25 25) u89 89),Z2337,Z2337⟩,Z3512⟩,⟨⟨(R Z775 u75 75),Z5864,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1822,(R (R Z6948 u25 25) u89 89),Z1822,Z1822⟩,⟨(R u114 (R u113 Z2550 113) 114),(R (R Z7722 u25 25) u89 89),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,Z3771⟩,⟨⟨Z1100,Z6134,Z1100,Z1100⟩,⟨(R u55 Z1996 55),(R Z7111 u85 85),(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z2999,Z4912⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29416 ok29416)
