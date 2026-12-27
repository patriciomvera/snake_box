import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s14994 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 90167336304676) (lf 90119) (lf 90119)) (lf 12416622757) (lf 17114587343) (lf 882794046778015752)) (node (lf 7527046286980775231620) (lf 12819325087) (lf 16577896691) (lf 9076563770976462258184)) (node (lf 10478164998020239958028) (lf 8634058123378647646346) (lf 9445881521099733975230) (lf 134149948997646)) (node (lf 1053944578930204810) (lf 134705007206611) (lf 3490135) (lf 11006754852))) (node (node (node (lf 1006706695) (lf 9002920926362240368678) (lf 1006706695) (lf 1006706695)) (lf 12819292327) (lf 1990891) (lf 13154656324)) (node (lf 927837191354318991) (lf 1450145) (lf 139104933028021) (lf 6124958620587021942796)) (node (lf 160531650773029) (lf 130306155323533) (lf 3326211) (lf 9076689875064563744782)) (node (lf 130304007577765) (lf 122609976631447) (lf 7379400270195359711248) (lf 11409358890))) (node (node (node (lf 110512261177481) (lf 9076680883258471776298) (lf 110512261177481) (lf 110512261177481)) (lf 12416622761) (lf 909351) (lf 6124949611188743929864)) (node (lf 7674638256168252833928) (lf 8412670170696942895236) (lf 1144050661371822294) (lf 135249326424076)) (node (lf 11678318759) (lf 8191291231262545068174) (lf 3440925) (lf 9076897040647423164430)) (node (lf 105015105904783) (lf 14564270233) (lf 7379508360984463310872) (lf 13556842570))) (node (node (node (lf 13624254603) (lf 1107996566927245386) (lf 13624254603) (lf 13624254603)) (lf 4094124061) (lf 16846250155) (lf 107761266884616)) (node (lf 47832447049751) (lf 114912455614601) (lf 140204578660539) (lf 9076743917160580661260)) (node (lf 828755251310133384) (lf 185823505580115) (lf 3227973) (lf 9076545764274534137878)) (node (lf 8855234388183685070992) (lf 14832853197) (lf 8043591150937750011934) (lf 137454792163436)))) (node (node (node (node (lf 1597573) (lf 765703203500408870) (lf 1597573) (lf 1597573)) (lf 16443154597) (lf 1827025) (lf 725162012908371982)) (node (lf 25840603766799) (lf 17114325175) (lf 16846348531) (lf 909801898499457032)) (node (lf 855771900802154638) (lf 42336231399437) (lf 1056881) (lf 738668411596603406)) (node (lf 59926403964965) (lf 1098999269854716114) (lf 3285391) (lf 107763280150566))) (node (node (node (lf 2617368583) (lf 945847188595556390) (lf 2617368583) (lf 2617368583)) (lf 16577388711) (lf 15906676933) (lf 1319022)) (node (lf 82209907429036952849072140) (lf 1663171) (lf 139104664461493) (lf 9076437672385918910476)) (node (lf 95119098552453) (lf 8707854109071898132620) (lf 3211529) (lf 945833994456023054)) (node (lf 130303739076749) (lf 135804116066455) (lf 7822320286348798918672) (lf 135251339690026))) (node (node (node (lf 900812294115631236) (lf 1107978974741200938) (lf 900812294115631236) (lf 900812294115631236)) (lf 16711622825) (lf 8121098345) (lf 5534662808028219293704)) (node (lf 3557007385) (lf 118211393167559) (lf 113643749955258445145505848) (lf 7453232280287582666764)) (node (lf 57727112241189) (lf 14027448521) (lf 3227941) (lf 108861718052886)) (node (lf 855780697969082510) (lf 67626072694859) (lf 7822320290746845429784) (lf 135253487173706))) (node (node (node (lf 909820592747806859) (lf 9076897073632771997770) (lf 909820592747806859) (lf 909820592747806859)) (lf 12685107373) (lf 68727060930637) (lf 129751499767816)) (node (lf 118209782210711) (lf 972891882211803272) (lf 9372081034554964132026) (lf 9076897039547911536652)) (node (lf 1342097980676988938) (lf 8929206034056162730178) (lf 3342663) (lf 882787997719232534)) (node (lf 12550840467) (lf 16980353237) (lf 8043591159733843034158) (lf 135256305746036)))) (node (node (node (node (lf 106662426919044) (lf 882796793812254758) (lf 106662426919044) (lf 106662426919044)) (lf 1499191) (lf 1810593) (lf 88520216346638)) (node (lf 96216999387275) (lf 1564857) (lf 2056435) (lf 9076743914961557405704)) (node (lf 270367) (lf 130306155323595) (lf 2105585) (lf 9076545759876487626766)) (node (lf 97318390292621) (lf 1761367) (lf 3309941) (lf 129753513033766))) (node (node (node (lf 13745036271623) (lf 1098969576328986662) (lf 13745036271623) (lf 13745036271623)) (lf 135801968320663) (lf 15369543845) (lf 141298385141798)) (node (lf 114908697059465) (lf 178125984563269) (lf 9298276040563618382004) (lf 91268860657676)) (node (lf 810742502202318980) (lf 61028197556239) (lf 3178773) (lf 78072708399118)) (node (lf 8707709976289488486540) (lf 14564384981) (lf 9298140877041540218896) (lf 134153572876356))) (node (node (node (lf 1006739467) (lf 107759522349124) (lf 1006739467) (lf 1006739467)) (lf 12685107371) (lf 8121032745) (lf 639585921259388936)) (node (lf 151738242007064) (lf 117661570228418) (lf 1153058410315284664) (lf 747674511339733004)) (node (lf 101716168335525) (lf 16174948557) (lf 3244331) (lf 129752439291926)) (node (lf 11879702701) (lf 138003407855819) (lf 7379409283991684235292) (lf 135254024044626))) (node (node (lf 112709673787531) (lf 12685058205) (lf 8855504637150434525356) (lf 7748380183268449107976)) (node (lf 963870386419859607) (lf 1486230763086635018) (lf 68727732084845) (lf 675618016410648590)) (node (lf 96218878664843) (lf 8929206034056095482002) (lf 3293515) (lf 9076707893861119770646)) (node (lf 16308986003) (lf 8523603999) (lf 8855392017465150701620) (lf 747687705076613156)))) (node (node (node (node (lf 11074117765) (lf 891803993067012134) (lf 11074117765) (lf 11074117765)) (lf 12416639127) (lf 9445732885817342951584) (lf 882794047717539862)) (node (lf 113811198828687) (lf 1548465) (lf 1675405039931916340) (lf 9076861008551869251592)) (node (lf 1319069) (lf 112713566560397) (lf 3252619) (lf 7748515294555805351950)) (node (lf 130303739125925) (lf 119311441748167) (lf 3187075) (lf 107763548586026))) (node (node (node (lf 9740061028098951421958) (lf 1107976775717994534) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 12416639157) (lf 860231) (lf 111061479833674)) (node (lf 6493974569610265067656) (lf 125908377215173) (lf 8523817079) (lf 9396092940)) (node (lf 1026919682631049348) (lf 122609439695047) (lf 3211543) (lf 1062927584767868942)) (node (lf 97318524510351) (lf 14564368585) (lf 7379454317788934766616) (lf 13288456262))) (node (node (node (lf 5033287691) (lf 1062958371093446726) (lf 5033287691) (lf 5033287691)) (lf 16845889723) (lf 16846266603) (lf 675614718278418440)) (node (lf 30238650343447) (lf 57729259970569) (lf 140204713140411) (lf 7453367388276404027404)) (node (lf 97318121808009) (lf 16174948497) (lf 3359035) (lf 7453232285785140805654)) (node (lf 11879686313) (lf 1126021967331868874) (lf 7379481341585722294300) (lf 16509747304))) (node (node (lf 6346382602072256233604) (lf 4228341791) (lf 111225898279994892218925104) (lf 9076545756577952743432)) (node (lf 828750302635278472) (lf 129207314800843) (lf 9445872513900345000124) (lf 115458251046926)) (node (lf 129205167055019) (lf 7852433491) (lf 3227987) (lf 1107967979624972310)) (node (lf 133053390684306) (lf 14967070879) (lf 9150539935839179931724) (lf 891802893555384356))))) (node (node (node (node (node (lf 17314168838) (lf 1062939679395774500) (lf 17314168838) (lf 17314168838)) (lf 16443187381) (lf 14966972575) (lf 88519813693448)) (node (lf 7527046286980976582788) (lf 17114325179) (lf 16846332147) (lf 882780300735184904)) (node (lf 120958896832669) (lf 8634058124478159274122) (lf 1153061709118423230) (lf 135249460641806)) (node (lf 1053944579064422538) (lf 134704738771141) (lf 3318163) (lf 135250937036836))) (node (node (node (lf 1543577607) (lf 9076707902657212792870) (lf 1543577607) (lf 1543577607)) (lf 12819292311) (lf 1925315) (lf 14094180434)) (node (lf 927837191354310794) (lf 9445588753034933305504) (lf 136905641205941) (lf 6272532573176966791180)) (node (lf 160532187643941) (lf 130306960629957) (lf 3350935) (lf 909805197034340366)) (node (lf 130304007577741) (lf 135804116164807) (lf 7379508356586416799760) (lf 129753781469226))) (node (node (node (lf 110512261243017) (lf 909820590197129258) (lf 110512261243017) (lf 110512261243017)) (lf 12416622745) (lf 974919) (lf 630578721601978376)) (node (lf 1237139) (lf 8412670172895966150788) (lf 1144050661371822262) (lf 6125057699778824273932)) (node (lf 12215189671) (lf 999913480378728590) (lf 3359007) (lf 91269531746326)) (node (lf 105015105872015) (lf 16711884953) (lf 7822230218754297856024) (lf 129755928952906))) (node (node (node (lf 11476787339) (lf 1062960570116702282) (lf 11476787339) (lf 11476787339)) (lf 4094009373) (lf 15772246187) (lf 108860778528776)) (node (lf 10256777031044749778950) (lf 119310502125705) (lf 9372081034555501134042) (lf 76973196771340)) (node (lf 828759099802173576) (lf 185823505596499) (lf 3260741) (lf 765694407004733462)) (node (lf 12550856885) (lf 16980353243) (lf 7822239229252087496734) (lf 16375513198)))) (node (node (node (node (lf 1204363) (lf 7453367402570055188518) (lf 1204363) (lf 1204363)) (lf 134702591025317) (lf 1826977) (lf 10805690382)) (node (lf 43432789811215) (lf 12819226783) (lf 16577880275) (lf 909801898902110216)) (node (lf 999903581619609750) (lf 59928551710733) (lf 2105599) (lf 9076536752677232869390)) (node (lf 59926403964941) (lf 1098997070630109380) (lf 3506545) (lf 111061815083046))) (node (node (node (lf 4764852231) (lf 9002956955159259398182) (lf 4764852231) (lf 4764852231)) (lf 16577388695) (lf 15906676901) (lf 16375881844)) (node (lf 79724190736521) (lf 1728707) (lf 139104664330421) (lf 675616916899020812)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 3326217) (lf 9002956941965119864846)) (node (lf 130304812884109) (lf 9076798002144061571222) (lf 9150485859658302554128) (lf 13154189380))) (node (node (node (lf 900812294652502148) (lf 1125993373519167530) (lf 900812294652502148) (lf 900812294652502148)) (lf 16711622809) (lf 7584161865) (lf 6124958618387998687240)) (node (lf 5704491033) (lf 963883583378350274) (lf 113643749955257345633878072) (lf 7748380185467472363532)) (node (lf 57727112241161) (lf 16174948559) (lf 3260709) (lf 111060741341206)) (node (lf 855780697969049742) (lf 121510733439179) (lf 9298059816646293913624) (lf 14093713490))) (node (node (node (lf 1155085) (lf 115456103743570) (lf 1155085) (lf 1155085)) (lf 12685107357) (lf 1639371844329504812) (lf 9127706632)) (node (lf 819742003801809042) (lf 1663051) (lf 9298289549712696230074) (lf 82472901722126)) (node (lf 1342104577746755594) (lf 8043744303020015894674) (lf 3162443) (lf 9076680872263355498518)) (node (lf 16308936851) (lf 14832803997) (lf 7822239241346715402292) (lf 137455329034356)))) (node (node (node (node (lf 9463472261) (lf 9002893904764476096550) (lf 9463472261) (lf 9463472261)) (lf 65424633159703) (lf 1777873) (lf 88520216395790)) (node (lf 113811198713999) (lf 1564849) (lf 1990867) (lf 74774173515784)) (node (lf 270365) (lf 114912724082829) (lf 3162371) (lf 765690008958222350)) (node (lf 130304007577771) (lf 47834326425623) (lf 3252619) (lf 11140972582))) (node (node (node (lf 22541129293831) (lf 1107976775717945382) (lf 22541129293831) (lf 22541129293831)) (lf 9076653869361651826838) (lf 1099008066820014244) (lf 93469293789226)) (node (lf 114910844559503) (lf 178126521434181) (lf 9150688575524852891828) (lf 93467883945996)) (node (lf 1026919682631073957) (lf 114912858300615) (lf 3277077) (lf 1098956382189453326)) (node (lf 1433647) (lf 14564384969) (lf 6346382606463792283672) (lf 135253084520516))) (node (node (node (lf 2885787659) (lf 1107993268392362052) (lf 2885787659) (lf 2885787659)) (lf 16845873339) (lf 7047028777) (lf 9076437670186895654920)) (node (lf 151738242203672) (lf 1646665) (lf 1153058410315055288) (lf 9002758782482003574796)) (node (lf 92919941079177) (lf 14027432081) (lf 3309867) (lf 10067230742)) (node (lf 11879702697) (lf 1126021967399051474) (lf 7379454319987958022172) (lf 15838576744))) (node (node (lf 112709673787525) (lf 16980091061) (lf 9298240007368015970476) (lf 747672311913824264)) (node (lf 963870386419851410) (lf 1486237360156401674) (lf 139105067180221) (lf 9076473702282449567758)) (node (lf 129205167038635) (lf 1744981) (lf 3342667) (lf 82470754910230)) (node (lf 102266796671122) (lf 14967070935) (lf 9150539922645040398388) (lf 747687705479266340)))) (node (node (node (node (lf 13221601413) (lf 7748542329347709157414) (lf 13221601413) (lf 13221601413)) (lf 16577405111) (lf 1925349) (lf 88520753217558)) (node (lf 783713206245908618) (lf 1548449) (lf 1675407238955171892) (lf 1107960283043577864)) (node (lf 1319065) (lf 121509793849485) (lf 3260675) (lf 9224254820455253835790)) (node (lf 103915460059277) (lf 135804250415303) (lf 3219847) (lf 108863060230186))) (node (node (node (lf 9740205152083120300038) (lf 1125991174495911974) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12416639145) (lf 860199) (lf 17247879272)) (node (lf 7674566190327676371080) (lf 8412670172896167502018) (lf 8121147479) (lf 129751768203276)) (node (lf 1368103) (lf 113813078204559) (lf 3277079) (lf 1098956382189502478)) (node (lf 97318524477583) (lf 16711885013) (lf 6641602569237720039448) (lf 134153707094086))) (node (node (node (lf 5033517067) (lf 1062960569982451786) (lf 5033517067) (lf 5033517067)) (lf 138001528610987) (lf 15906726091) (lf 9076473698983914684424)) (node (lf 47830836387863) (lf 114912455614661) (lf 139105067163835) (lf 909804097522712588)) (node (lf 101716168319113) (lf 1728595) (lf 3350935) (lf 7748380190965030502422)) (node (lf 11879686289) (lf 6241820701) (lf 7379517370382741323804) (lf 16778215528))) (node (node (lf 7526974222789667537028) (lf 4228309023) (lf 140753663525072) (lf 7453250292487068925960)) (node (lf 972878685320454294) (lf 8634058124478226456770) (lf 9445872513899808129212) (lf 9530310670)) (node (lf 837765199746654346) (lf 7852433477) (lf 3277139) (lf 111061680865316)) (node (lf 133053390700690) (lf 14967038159) (lf 725157614459142152) (lf 909817291662245924))))) (node (node (node (node (node (lf 1138821) (lf 7453250308979743342630) (lf 1138821) (lf 1138821)) (lf 12685058213) (lf 1827037) (lf 88519813742600)) (node (lf 17043571204107) (lf 12819292335) (lf 16443662547) (lf 882780301137838088)) (node (lf 10551816850933027094542) (lf 1679437) (lf 1153061708849987774) (lf 137448483930126)) (node (lf 1417261) (lf 134705007206597) (lf 3514795) (lf 137449960325156))) (node (node (node (lf 2617319431) (lf 945847188192903206) (lf 2617319431) (lf 2617319431)) (lf 16577454263) (lf 133056612303042) (lf 1319016)) (node (lf 1187857) (lf 1614019) (lf 136905641074869) (lf 7231763265011608305676)) (node (lf 160532187676709) (lf 130306960629901) (lf 3449251) (lf 909805197436993550)) (node (lf 103915460010125) (lf 118211661586583) (lf 7822230214356251344912) (lf 11409408042))) (node (node (node (lf 756688309946753156) (lf 9076707904856236048426) (lf 756688309946753156) (lf 756688309946753156)) (lf 16711622837) (lf 974887) (lf 630578722004631560)) (node (lf 14161207443) (lf 1630279) (lf 1117028513516011702) (lf 6272631652368769122316)) (node (lf 12215238823) (lf 7583965201) (lf 3490079) (lf 93468555034646)) (node (lf 855780697969082534) (lf 1794139) (lf 7379517368183718068248) (lf 13556891722))) (node (node (node (lf 13624270987) (lf 1098989367538335818) (lf 13624270987) (lf 13624270987)) (lf 8389107741) (lf 1126029664986939562) (lf 111059801817096)) (node (lf 10256777044238889312262) (lf 119310502109321) (lf 9372081034555501134010) (lf 1107962482066784268)) (node (lf 828759099802157192) (lf 120410953392339) (lf 3293509) (lf 9076563778673043652630)) (node (lf 12282405011) (lf 14832853149) (lf 7822320299542938452008) (lf 16509747310)))) (node (node (node (node (lf 1597579) (lf 7748515307749944885286) (lf 1597579) (lf 1597579)) (lf 134702859460773) (lf 1810649) (lf 882794047180668942)) (node (lf 43433863553039) (lf 17114325167) (lf 2023667) (lf 9076707886164538376200)) (node (lf 999903581619609742) (lf 59928551661581) (lf 2105597) (lf 747675610448707598)) (node (lf 59926403915789) (lf 1098999269653364932) (lf 3178869) (lf 115459861659686))) (node (node (node (lf 2617434119) (lf 9076743931454231822374) (lf 2617434119) (lf 2617434119)) (lf 105015642742935) (lf 16443547845) (lf 882796797234806822)) (node (lf 97316511015053) (lf 1613893) (lf 9298276040563618513108) (lf 9076473701182937939980)) (node (lf 125906229469349) (lf 1695823) (lf 3244303) (lf 9076743918260092289038)) (node (lf 6936768500368374268044) (lf 1777753) (lf 9298059812248247402512) (lf 129755526299716))) (node (node (node (lf 900812294652559497) (lf 909834883848290372) (lf 900812294652559497) (lf 900812294652559497)) (lf 1531963) (lf 7584161833) (lf 7231763262812585050120)) (node (lf 5704687641) (lf 113263121064130) (lf 136905775554777) (lf 747674510937079820)) (node (lf 57727112224777) (lf 14027448465) (lf 3309861) (lf 115458787917846)) (node (lf 855780147877691534) (lf 138003542139091) (lf 9371846792941266337816) (lf 129756465823826))) (node (node (node (lf 15944059559947) (lf 1108000964973805650) (lf 15944059559947) (lf 15944059559947)) (lf 16980091067) (lf 139104127590605) (lf 135249057988616)) (node (lf 963857191877664914) (lf 50033081294923) (lf 9372076526007534436538) (lf 6124994650483552600078)) (node (lf 1342104577880973322) (lf 8929188018558074372242) (lf 3244363) (lf 909809595080851478)) (node (lf 12550856851) (lf 16980353229) (lf 7822320306140008218676) (lf 137455463252086)))) (node (node (node (node (lf 11074084997) (lf 9076680881059448520742) (lf 11074084997) (lf 11074084997)) (lf 11437260579666835849238) (lf 1777825) (lf 1107974028549603342)) (node (lf 96217938911371) (lf 1564833) (lf 2007157) (lf 1098953083654569992)) (node (lf 270353) (lf 121509793849541) (lf 3195139) (lf 765690009360875534)) (node (lf 103915460059301) (lf 65426781003799) (lf 3424633) (lf 134151559610406))) (node (node (node (lf 22541666230281) (lf 1125991174495862822) (lf 22541666230281) (lf 22541666230281)) (lf 3825655833) (lf 909417) (lf 891820489163980868)) (node (lf 97316510998665) (lf 178126521466949) (lf 9298262528114529304756) (lf 107761535320076)) (node (lf 1026915284316102788) (lf 114912858300559) (lf 3293461) (lf 1107963581578412046)) (node (lf 61026049810447) (lf 16711885015) (lf 7379400274593406222360) (lf 115462009143366))) (node (node (node (lf 5033271307) (lf 1062958370959196230) (lf 5033271307) (lf 5033271307)) (lf 138001394393259) (lf 66528037642281) (lf 6124994647185017716744)) (node (lf 151738242203676) (lf 57729259987013) (lf 1153058410180837560) (lf 9076545758776975998988)) (node (lf 97318121824393) (lf 16174948553) (lf 3326251) (lf 135249997512726)) (node (lf 11879702673) (lf 1126021967399051466) (lf 6641602571436743295004) (lf 901224))) (node (node (lf 112710479126669) (lf 12684992669) (lf 9298226494919463764140) (lf 8707610875103090622472)) (node (lf 1253401) (lf 1486237360290619402) (lf 139104664527037) (lf 91268994875406)) (node (lf 129204227498123) (lf 64327135158341) (lf 3162451) (lf 1107967979624923158)) (node (lf 133053390700724) (lf 14967070927) (lf 9371900851529957670964) (lf 765702103586127908)))) (node (node (node (node (lf 13221798021) (lf 909818391173873702) (lf 13221798021) (lf 13221798021)) (lf 101717107859607) (lf 1990885) (lf 11007172644)) (node (lf 927828394321764490) (lf 1515697) (lf 139104664576213) (lf 78074720927756)) (node (lf 1319057) (lf 130305886871693) (lf 3293443) (lf 891790798524825614)) (node (lf 130303739125901) (lf 119311441649815) (lf 3383707) (lf 111062083518506))) (node (node (node (lf 9740205152083657170950) (lf 882798992432857130) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416639129) (lf 974959) (lf 141303753916520)) (node (lf 7674638256168252850316) (lf 7822338331541218279556) (lf 136905775308983) (lf 9396142092)) (node (lf 100617059377319) (lf 122609439662223) (lf 3326231) (lf 1107963581578461198)) (node (lf 105015105904807) (lf 14564368537) (lf 7379472332187444281368) (lf 135253218738246))) (node (node (node (lf 9597722763) (lf 111058057232458) (lf 9597722763) (lf 9597722763)) (lf 16845856939) (lf 15906726059) (lf 91268592222216)) (node (lf 47830433718279) (lf 119310502125765) (lf 139105067032763) (lf 9076707888363561631756)) (node (lf 6789194545579406164104) (lf 1522266157846528083) (lf 3178821) (lf 747680008495218710)) (node (lf 11879653521) (lf 8389369885) (lf 8043564129339985739806) (lf 15838593132))) (node (node (lf 7527046280383705464964) (lf 12819325111) (lf 140753663295664) (lf 765686710423339016)) (node (lf 972878685320454280) (lf 8043708269824413548682) (lf 9445872510601273245884) (lf 129751902421006)) (node (lf 1053944579064430763) (lf 119311307530437) (lf 3293523) (lf 11006705700)) (node (lf 1482805) (lf 17114587351) (lf 725162012505718792) (lf 909817292064899108))))) (node (node (node (node (node (lf 1204357) (lf 765703203097755686) (lf 1204357) (lf 1204357)) (lf 16443220149) (lf 1827033) (lf 10805673996)) (node (lf 17043571204103) (lf 12819292319) (lf 2007283) (lf 9076680864566774104072)) (node (lf 10551960982613844549646) (lf 59928551710789) (lf 1056889) (lf 738668411193950222)) (node (lf 24741897609229) (lf 990910679573217476) (lf 3244397) (lf 93469628776486))) (node (node (node (lf 1543626759) (lf 8707809049979369701414) (lf 1543626759) (lf 1543626759)) (lf 12282290327) (lf 16443613413) (lf 15839010924)) (node (lf 9346855575561) (lf 1630403) (lf 139104664461525) (lf 639588119879991308)) (node (lf 99517413531813) (lf 8707854109071898132676) (lf 3178761) (lf 945833994053369870)) (node (lf 130304812884133) (lf 135804653068487) (lf 8043591143241168617488) (lf 134151828045866))) (node (node (node (lf 900803498022609028) (lf 93465871188010) (lf 900803498022609028) (lf 900803498022609028)) (lf 12416524441) (lf 581671) (lf 9076428662987640897544)) (node (lf 1728659) (lf 12027664488512367419398) (lf 1144050111280234678) (lf 7231871351402665394188)) (node (lf 1384489) (lf 14027448525) (lf 3178789) (lf 107762206408726)) (node (lf 792729753094504590) (lf 52232909905995) (lf 7379535382582227583000) (lf 134153975529546))) (node (node (node (lf 13624500363) (lf 1107996566927294538) (lf 13624500363) (lf 13624500363)) (lf 12685107381) (lf 1941613) (lf 9127657480)) (node (lf 118209782161559) (lf 972891882211819656) (lf 9372081034555501002938) (lf 1107962482066833420)) (node (lf 1400875) (lf 118211795902611) (lf 3342661) (lf 882787997316579350)) (node (lf 16308953269) (lf 14832804045) (lf 7822230229749414133804) (lf 16778215534)))) (node (node (node (node (lf 1597587) (lf 882796793409601574) (lf 1597587) (lf 1597587)) (lf 1098981675520925860) (lf 1810641) (lf 1157532865903755278)) (node (lf 81605370723237347941498886) (lf 1564861) (lf 16846315731) (lf 945830695518486536)) (node (lf 8191210140627843072142) (lf 114912724082885) (lf 2105593) (lf 747675610851360782)) (node (lf 97318390292645) (lf 1098999269854716100) (lf 3277173) (lf 11140923430))) (node (node (node (lf 4764917767) (lf 91266847932454) (lf 4764917767) (lf 4764917767)) (lf 135802505322663) (lf 16443547813) (lf 141298385092646)) (node (lf 114908697059469) (lf 1459212463857270853) (lf 9298276040563618513076) (lf 90169349013516)) (node (lf 99517413499013) (lf 43435743043599) (lf 3490065) (lf 1062927584633618446)) (node (lf 8707709976289488486564) (lf 8120901657) (lf 9150566924451595370512) (lf 13154238532))) (node (node (node (lf 1138699) (lf 9076707919149887209540) (lf 1138699) (lf 1138699)) (lf 1414197357364871227) (lf 8121032777) (lf 639585920856735752)) (node (lf 5704687645) (lf 117661167575234) (lf 136905775554745) (lf 8707610877302113878028)) (node (lf 97318121824421) (lf 14027432137) (lf 3326245) (lf 10067181590)) (node (lf 7583703057) (lf 122610245066955) (lf 7822338305145354944536) (lf 14093762642))) (node (node (node (lf 24740957888523) (lf 1108015258624950376) (lf 24740957888523) (lf 24740957888523)) (lf 12685058221) (lf 9298240007368016167084) (lf 7453232278088559411208)) (node (lf 963870386017198226) (lf 1486237360290627659) (lf 2072701) (lf 7231799294908138962958)) (node (lf 102816082665643) (lf 8929206032956583854226) (lf 3260747) (lf 909809595483504662)) (node (lf 16308953235) (lf 14832738461) (lf 7822338320538517733428) (lf 7305658340891777351716)))) (node (node (node (node (lf 13221568645) (lf 891803992664358950) (lf 13221568645) (lf 13221568645)) (lf 12416639143) (lf 1712289) (lf 10805755926)) (node (lf 113810124955787) (lf 1548473) (lf 68727597867061) (lf 1107960283043528712)) (node (lf 1319071) (lf 130305886871749) (lf 3227907) (lf 7453367389375915655182)) (node (lf 95119232770189) (lf 103367511432038939215052822) (lf 3506553) (lf 135251071254566))) (node (node (node (lf 40134926082057) (lf 1098969576329035814) (lf 40134926082057) (lf 40134926082057)) (lf 8120639513) (lf 974953) (lf 111061479784522)) (node (lf 114908697043081) (lf 125907840344261) (lf 9298276040562678857908) (lf 111060070252556)) (node (lf 1026919682362613892) (lf 114912858267791) (lf 3326229) (lf 1125977980356329486)) (node (lf 97318524510375) (lf 14564384921) (lf 7379409281792660979736) (lf 13288407110))) (node (node (node (lf 2885804043) (lf 108859033976902) (lf 2885804043) (lf 2885804043)) (lf 12819325099) (lf 66527500509225) (lf 675614717875765256)) (node (lf 1237015) (lf 40136939708425) (lf 2056315) (lf 9076563773175485513740)) (node (lf 101716168335497) (lf 14027399313) (lf 3506487) (lf 137449020801046)) (node (lf 16174686383) (lf 1126020867820241098) (lf 7822194192156302082076) (lf 16375513192))) (node (node (lf 112711552868493) (lf 16980091053) (lf 9298240007367613317292) (lf 747672312316477448)) (node (lf 1677910025) (lf 120410416455883) (lf 9445872513900345131196) (lf 93468018163726)) (node (lf 102816082649227) (lf 5704933445) (lf 3195219) (lf 9076861016248450646038)) (node (lf 133053122248850) (lf 17114587355) (lf 8855392030659290234956) (lf 765702103988781092)))) (node (node (node (node (lf 882795696314450053) (lf 909818391576526886) (lf 882795696314450053) (lf 882795696314450053)) (lf 135802102669479) (lf 1876163) (lf 11141390374)) (node (lf 927837190414786698) (lf 1515681) (lf 139104664576181) (lf 6051171644292049518604)) (node (lf 1351717) (lf 130306155323589) (lf 3318163) (lf 891790798927478798)) (node (lf 97318390243469) (lf 122609976631495) (lf 7379382255796850196496) (lf 115460130095146))) (node (node (node (lf 92918464454789) (lf 882798992835510314) (lf 92918464454789) (lf 92918464454789)) (lf 16711622839) (lf 909383) (lf 141303753916526)) (node (lf 7674638256168252850312) (lf 8412634141899923931268) (lf 140204310192311) (lf 134149814779916)) (node (lf 100067236446375) (lf 999913480378728646) (lf 3375389) (lf 1125977980356378638)) (node (lf 96218744414351) (lf 16711885001) (lf 7822194189957278826520) (lf 115462277578826))) (node (node (node (lf 11476770955) (lf 1098989367538286666) (lf 11476770955) (lf 11476770955)) (lf 1126004373065261226) (lf 16846250187) (lf 93467615510536)) (node (lf 47832447000599) (lf 110514274869385) (lf 140204578791611) (lf 945832894541742092)) (node (lf 792726454291169416) (lf 185823237144659) (lf 3195205) (lf 747680008897871894)) (node (lf 16174686377) (lf 14832853205) (lf 7822230222052832739358) (lf 134156257230956))) (node (node (lf 7527046286980976582794) (lf 12819325103) (lf 1153054011597390000) (lf 765686710825992200)) (node (lf 1286173) (lf 8634004080183119200394) (lf 1153061709118619838) (lf 9530359822)) (node (lf 1053937981860438154) (lf 121510330785989) (lf 3342675) (lf 129753378816036)) (node (lf 7852171301) (lf 14967038111) (lf 10805641224) (lf 1062939679261524004))))))
set_option maxRecDepth 524288 in
private def p14994 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x25361db80fc92970c1c15a82f306e60f141b7494982a2085c0a14947804e020a43ec10b01451b1e13781d1054515de1e2887c82d315dc0b4457986160c1c36342af855e15842a882f1065a15e416848f3892208144794945877a03ea4a1c1fd026d0b5e16b866692830d2c166493f841207da49ec8fd11d124ee00c8870855f0abc16982cf0af30e442bc493986be24de1698391059d24d61a3834292430c1c15a40838a2e24442a8892080ff020c002807e8ed323d43b4493390e60482272c4eb09ca0a24285493189da138c13684fc925f031c0fc486b886e21aa496c2df059d24ae03d81d104ea06ba494c3c506de0dcc493c8fd056924962a989238aca15c4158892191160bc248fc91506dd247627584fd051e141248dc445086e203a48cc42d057d245e1b68915800e0b0a489c48f06e123ae22288ea8af30d7c2bc85750aa21574178888b055d244647e82b0912b008c28d42f585ea22541b048db887a236a487c37906bd243644a82f48af715ec1af490b888a2402484c01705be1652274c2db0599139e274842109cd241e0da8168920b10f43af4903887a1fca480c43d11d523fe441836291fb157400148fb828e050a47cc2d90cc523de0a981308a1f143c0a9820d0282050c14282a291eb03dc011853b81ca14ec28d48f384a607e2478c20b02a223322c4c4310b1123be1a980be91db053c0a048e183122382474c30706ee0ad2472c147024123860a6812091b710dc3ea48d185ea233e1c8832d05a122ae011851c913722142a64519828a050c0d981470a31222e169832d0599146628c81688b370ddc2c245998042195a2c9c12102d2051c0d981408b1f0a9c2c1458d886200741614589803a04e22c2c35f110e0ad22c1c4831115160618582f085830a941604507802e236a265c2411135132628384ca8227141c2644101822604022adc5850b0115162c285448a43156c290453d8ab614f229bc55b0a6d14ae2ad852a8a6b160c29a45878b12163a299c5890a6515562c985868a53166c29445138b321632001c5130005148629080028a2b14540014111854a1552083c111020d041608881048a17142c47448a9823a22aa2c5c01d11a1144615288e48a130aa4470411584d2162a054c115015111e628484788a1f0054467450d854a22a2060c11d018102ee08e80ba8173047405c40bf823a02fa15fc2a5057d02f608e80bc85ff0aa417f410f822e043a085c117021511f6288847c88f7144423d42bd854a0af2161c2a505850db6155836c86d70aac1b5436985560da215dc2a505750b3e15382ce859b0a9c166436f85560dba1b8c2ab06e10bee15482fa86070aa418140fd823603f207dc11b01f50bf615482fc86030aa418044fd8a1a13f226ac50f09a91416285850489a7143c26944d18a1e1342086c1170219140e28585028a03142c28044ff8a1613fa27dc50d09f513e628684f889ef143427b487b80be21ea073c11b01cd223e033888e91d710dc41741cd80ba02ac03e41c7838e0a4c0e6452f80c614ba43dc45d033a060228dc51b000518fe0df81448bbb18ec21b863e894f018c051408f814e023a046c05b10f5022e045808d0bb9127624e84a7084923a61fb850491cf0d3c1f0841891570d5c05e458b82de22aa073c0e7047a162a472c429057d238e1d983fb06921062470c06105f9162e1db80fa85830af41608429065114be0df8182868b02540a241cf8b16161429740a9839e0d1405448df854e005c16f82be91bb120421248db85be012a46cc2a70849235e16f804691ab019c00848d380c60042468c4310581231e287850b0452231a2cec0650021150e2ce8542919f054c466c42f026d232e15a88bb9176048a464c1bf028112de063801088ef0ac445d812088e711dc20d8472896312dc20e84b0918f123426148c580320042461c0130021230600a8010917f01840084479839e0d1423c48bd856a159c2a78124917715342b2c5830ac922e62428424916f016417848b586c615ee001857b0b12146a293c0f7000600f428985990a4d22ce0ff81249163114c15948af84e2040e08c8102915b0464135827d054522ae0e881b086830ee41c442f7854a0d241fa88a90682106417b83b90585227e288889e88ff144423f48a987be0f8416148a78d7a10d435c48a583f2124c243838886830d241a084188b2b0a94160434185ba0d02292c5250b29228e02f801091430964248822103e9227e1aa847e913b0964110849103f5226e13781d9054503e608d80f891331164212456d854e004229cc56d0a7121ee178887b02d5225e24884248213045c1408108912b15442bc489388c21092448c463084914b62c9852c911f0aa42318302911b118444645598b3a1562446c25d03050b2e15382ca911710bc212457d891a1092168c2a705a1147e1b0857d0936147c2c8453b8b1214ea440c87f05e9145e28b800282db21ec0b6455580ba2202291c5230aa915de2a9851d8006147c28e456d8b3615da2a8c5930ad914662a881210a3215222a7c5230a9d2226154801b06320b0a443c55d0ae914c62cc8530910b160c2be48838b1215ea440c01b0021151e2cc854690ff000c2b685930a2d21f602d82f290f7154c2b8c5830ae121e62b5855d8b32157243bc05d0156027a43ac0c703f521ce00185470b32144a438c05d0021) (ReplayFast.packedGroup 6 0x104420b840b082a1834035801305d217ec16c8000810f184421a8612806b13c428f4033823a045c19d809c806313c41bd81ff0935000620a811d0232104408d8a0b0c0e006400980010b42167c06580c90b52168c1c784a5095612542d585ad046e0ebc13283dd020218842ff861d0a822844292814d0991000650586210c0e006430e8607002617fc08d8117006216dc5058607006602140008035010e0acc2af8529007a05343124087823a001408b811b006216dc08c85b51416181c01980850c16026c04e800705360a541b983db06f6033c1bb862b0b82188c242836f03c6171413d80870202099413185cb0b7a13740b7825e810f046c08b85b7052a14fc2a1810707e2173427089c2806b046c08b85b7023216d400385c704f2098401a837307b60dec1bb81010c56188c29f84851346150c2ac81fb020e093c1f884d7097e173201ac4150822046c2e482b30ace14dc06981fd114900ce08d81170b6e04642da80130032001c002811d0c4217fc30e80350066009401180870b72187c30b860b142a03aa01ac0350006033c31740358006151c08e811912220494182818500fd00c630380130032282c0038117023600c430080f7006a186407689770c0203dc30c8415053e046420882a10c5a057422385d30c6a032c1d283870bc900c600280070c0e00640098031006a17fa018c61d053e045c08c82a10236284450985d10ba6057409d85d9027a03ac2ed80d9046a09ec2fe8031042a000c2ab8545010a04122ecc119022e174408e809b0bb202242fd80f712ee182250ac13d0135284e2ae8547056603340914a118196032445d4a0f89be140a506c0cb06bd282e00d860694130c74030847309ba0c02120c2410472050a503c019035204e21d0c29d052e08e409b8131085606c2086c23b03a604f40b140e9818e124c07481fb02120a0408683a1140d03a624980c7050e03a40868a0787f20dc2502c3b907620b3a501c39f05a1280626384c3073613520f5c41d03d604e20d2c405081e0d0a0d0c1a703420a8a0cfc19f034a0a8a443c35f110e0aca4ffc05d0386026c14381449283019419d82fe91c70a9c16488e312ae0f9c2c5489f86aa250423e447f913e250423f49fd859a0b441d982e893f7075c4cf835505990d661aa847d06b201224fcc39306bd27de1ab80be88f70d2c23d49f5886204da4f9c05f13e3065c0c049ef89ee13f420283e30a0a13b24f6c2e9059d27ae1f184fa93d306040c18195031e279e0de82a293cb065c4f24471833210ac23848dd885e23724f2c17f030226044ea49e388c60a1413e896e937f0a344df49d9803a10c4033846313a604e409a818104ce2762471c8e307f6162c1d8841893c3118c4e2888f13bf0b3416888e787e6239a4eec199085611d24edc3ff12a9275600c819712d6273c4ea813893af06040bf81350272274c13389d693ab099c4ea49d988c625c40bf89d784fe27560e982a293a704e4120813482b700540ad813693a30b6415849cf832e00644b5824102710d561aa847c939b00540a989c893970f9c20c49c9826a09bc09b49c7875203ba4cec42b08ba065414c8181000a04e4139899c938b019c17f48f7802a23da4e1c4010a0527062958566937f100428249b581ee00f2297c9b50a5d26f61e889129377138425f48e78766239a4d9c1411366060a4dcc31505ba10624dbc06708c625bc4dac141136705fc13e89b1847626ba087c183135e05fa074c28701d20ffc087497188c625c24d7c1d904d20a8a4d6c11d023600544d64977822e046c4bb49ad82a601124d5c11d022e26a24d2c9a5056926a60df809a934f015c29049a5910e0d824d1c49306d92686237847104e60fb427c499f8696075c23e499d88ea266e237835186a211f24ccc35508f5265e1d883fb083126561e88300932712440fc4963860e258a4c8c20903e9263e24881f684eb09d4081498d876a134a4c5c26f04d224bc1d549898492135225fc3fd097d0286050850187fe03a4143810a897f0a2425f850092bb0c5c4ae498787660f040774985890e081c0fa498387520b421e1c3c309a9260602f817f04fe06024bfc3e107ce0dba363c08100f6076c05f45dd8bba1b1a287c5dd0a1d239e2ee88e691c7177447142f78bba0bda265c5dd099522b62ee88ac8833177420c42a38bba0a8a0c9c47d08f6075c0c9817e917722ec159497d82a6050a4bdc33b060517be244889288d317bc23485f0919f007409a45278046149a1aec8cf06b925e61d2837092ef089c07541cd802607324bac55508d525ce03280a292e3019c0c0496f80ce060a4b6c06106320bfa4b5c197003204d24b4c01512d105b60b6896292d3054c09a496783fe048a4b2c4270849250e0a38942918f11740e7462f8aba0aca2eec5dd118e18ba47fc1470c7b0614090463b91fe158a318c45d033a017c0bf4479818e0dc20e7c42b084904be003812f03f102a623c81cf015118be318862f0c7518c621a843b0c61177631e85dc92c7016c178463d887a10d431e462f888218ba4b0c1530281257e22d8061063a0bfa4aec45b05fd256e11f84d28177001405e80bb03ba012a4acc3df07a9255e00e82be838f071c0e481d302852556145810c8087010c12380fc8c1f0ee41d882ca8c1b1834307841892a70754060495183ca04c24a7c39511e9)) (q (ReplayFast.packedGroup 6 0xe32054c5470aba048c07082b308a61cca000c5e90002090405485d3041e0a3c14c827182ca110a054c5ff0bd21294003824103fa083c0f28271035612e2000c241083e106c02f85550152000400840a9815221ea308c9390565155600585548c1b107420d825703f60a140c1460184a209bc0c0431386720c4a2fdc07911de020208ec24509a9046608c811d00f114660c48518806b0f2401a4555883607a4120818104de083a054c257015115262aa85488beb0a142ee4037806e01fc2f545cb8e6610d42fd407f894a0dcc20e85cb06da0e8c2fa837b00fd172e1bb85ca8beb0dec3a045f3828e110a2e6c28d09850c4e18985cc8bdb0ce450144a586ee12922efc27d0b4916a620e85a88b87103c0d289fc8b530e64502836c8003000430845a584fe051225cc08102860c140a388ca882b10541514451880a101c1c7444f881e104c1c74415843e0d660ab8142847b08f407d434d8b86036c2ef434b86da10541b840a980be0d3203fc4370e650186030843d086e1cc2030c735086a1cf201bc5e90bb200dc1a585a90b0e0ab4030807f0b1628142d2407f883a031c0fb821709a2151430082ad073201fc182832511960e3c228407f883a031c0fb8399073e085c268860108ce0ab403f856705660b4c16681a5071e02a42f98419089e184203fc399083a031c0fb821709a21514300854f024a048c0c28147028218342f68451071e103c1f583e913fa01fc239801303aa0d62228c5f306de11444dd8735097217d22f6c2c9133e17b423983e9071d18362298735087a1cc2300c601086e07fc399460183fe1d022d4c41d0a2516962c58161082b0f7c1c74061855a1074063854503ee085c13e8061062625fc20a858b140a0e3a20ac39f073209ae035841880c3031c030841b05fe16a4135833904be169420a834c8b4b104419983cb0832185421e86128b0f1c2c21e87088697176401b841d0a260d2a221c1c902810d361288587036e0a8a1a5c4430e4210dc38e40a988260d241a6834b071e17c42f685a5089602a20d1c1ab03460a8a2c3c25102fe06441514443887e110c39e4513818e180201bc5d90bd600dc277c729086a1c9a01bc0370c0d0e361af8703072a10dc3784037855a17fc1c5803681c30ad4159830505a60b3c166839101c215d41af40e18a8e144c09181250936051c0c284ef0282267c2394037883a0f6401b85670ac6153c441858701c207fc1c686f081c310741af839503fe259c24c80e108a21cd201bc2b505660c1416982cf072200dc378835f021215d201bc1ff05a60d7c2ba85310a8e00dc06989670212001407a80f7028e012c32746078e7610d439945d1883a08a40fa8145028609fc0e985d1038d115e2a3855d0a26048c1598457093117ae30385ea8c13158c44189f88c0f10fc21c87308bd71c7421a871e8213151c2ae88b112cd00de0ff8967116603540698453030a03fc01b80810026193a070c22903ea17ac08480e10bbd180611481f68bff1c2421a87068bfb07540e545fb8e760dd439445e9855a10ca2f2c0c703ed178612685448bb31764220843b0e61176e1ef83e70601176638784350e19174e20f88c282df0f442d4816f06050e36091845109310e2e1c6840d0715174612882a28b9b0c6c20c45cb818e12961bd872a84d70a64134826b00c2107c20d82ff094a01fa2e3c3c50b8d17264ef83028b8f0c1418045c581aa22cc07f818501011506215854087bb01841ee4001803600022e0c459141106be21781ae8b7b10c447145b984fe27522dbc2db137116d64d9814489af0d1c26b43a184760e82083c317020d16b60de81408b5726dc0a24479836e23b220bc45d082d09ee22d827a849f10bc1274161892611e20afc161053a057a0f5c00703d503160628978820b121c082421580c208522d4c45f1329169e03189aa8b47018c4d445a1890e2642255c42b09550fde14183f680670194019459f8856281a1e1c3bf1311092e12583c28b17031c4d1455988c625ba021c3c10085155e24988748a9710c44ab4545892624ba2a1c2a91121150622e8199026604e40028007002a05fc08681f68a7f0b641594525828605140a8814f13cd147e128820503e902f61a680bc89e309dc270c3e909f50f6611384e104820f62270c22701860f640fd8267041d135e207841306920afc15e842d07110f6606181f687af0f6420283d6899308c40a244bf890e12ca255c019035204d2252c34d017e230c05e43f789c20fdc281448187520b3a223c48f0849105e0cc817c8823018418040898bc2169c04485e88817122c1d1837087e3116c030831d06010f7618c801b12da0c044a082f7057d0f6e16682d105a60e44443427587ca09d21d7c0c30806042c1478291050e0a0410781f4870b09440fc800b03010e0e22084470876215a150c26513d90a7e1de80fc8537118c4e2429587060e1420c427b862e0c0213cc57f06c5098602c826084cb0b3c1a482d084c712044b2426180420cc4440424f8412121c25a4235802a234a10dc1c103720a8a10ac31905f906be13e8139136223320b7c347091e25fc2478913132e0dba0aec37706c1046e152858a822f14cc2a5410792ba0fd418041058436080c0fa4101823a046414d841708220a84193807f035e047408c801900f5036610488cc80d7189421a86288003) (q (ReplayFast.packedGroup 6 0x2c05581cd13fe026c2fe887681031484266406f80de047c03f80810c3e10ac21a886281030204215807f07a610ac03f83770102009c30887a3004e0204215807f06ee133439681190ab61aea040c19b085601fc04040b7836e1052037c4a500fe02dc03780d50c66187a06ac4a5016e01bc03f835b055a107406a842707160ddc1ed84cd075e14dc30e87c103fe115c069857501ea0d7c1a680df01b607942f140d580fe218c21a885a80df1cb42ff84550e5a01fc20d8565099a153429b831d084e1c0437d800103fe049422b80d301aa01bc2ba800301ba283222ac3750e5a0d6c22a84270b95115603f83d38e5a0c7639784350e7102de25280b7063a0ddc01386110f390c7605b84a5063a009c1bb86110fea10d43fb431d816e12941bb802700fe106c3088565099a153429b852100a21e8c21387a70d660c74138419d886a1f8a05bc0b70ef602dc2528377004e01fc266854f0a4218743e187c100a2259c21d86b7028e1e2c43d81ed028502de25280b706b60f4c0ce8377004e133429080510d5d0f4e03f8803086a1ffa05bc027094a0d6c1bb835d084e0674156835b0d3e106c00580b70aca1334199854d0b2214840c980510d721afc21d81ff12ce1ac424c84550aaa17c21aec07f06ba01fc3e9435d886a1f72040c855086a216203fc377033601fc04083070c56016c1578442831b1e0421a877c82cf06242c9415d80a61ada040c0810f8202040c6413b86ba0bba03fc3d306ee165c18388e90b0a159c2b183950a9e220c0ae83c9094a0abc02a807f062614bc08c869c80ff01fc189400180021a7203fc167001604ec2978703099e182c382807f0e01147e28f87248b2f02041e9870d0a5e188428fc4350e45112e22087c4882b06f420a43d3804e0204090812d831a1f02090c05912790206040841d024210bc28f84a50e5a17641e98061025a054411481f51402051414181c682431294040851f0e5a0ddc266854f089617fc0c48121028e0f4e03083d30bb1112e396844b086a1c4a28fc081094a009c1bb86110c55021e21a87a0810312941bb872d083a020408c859700c21764114851f010e14922cbc027061a229a267c4950002165c35486170d4100c60058781006222cc30a87e68103119c156843301020c4e390843b0e390206252872d06ee002c1ed84cd06660ce42a784cf086e10d43c087e5062608a404088e50285133e20e841b0c4a1f542da843d037a1f6403f82291386130c25184cf0ba10c361868051124d00c61bb85650b2200c2396c41b036b002c01941198836002c0cb89f102fe260408c4149805a05220b4c027036a05a2395c05b055d1ca621a86fe8e431e3c38fc4410fa91c7621a87928e2b1104400470f80b2251a386c70d086a10ec40f470d903a110442e470b8046193a2e4c19b07ca1eda019c0330b911c2619d803313c118464d384cd8afe159c308439b899a0e6c4004707887a1e0a2b2c00b0aca22141f84633886a1ff2266c43508761fca225c41b001618cc2e4871487cb10d421d8818873711043f8418d886a1f12040c6290836002c0c28189031a1e9435e818101020fdc1f24313887610dc21a841d0836001c005830306020cec18286290fca1e4c2258185031206343d286bd0b6a060418981b70736133416784c505c6087c45685fa8def009c4d346c5898a0a244e146c387360b3a34fc41b0016176c50283868b93250419d85c887cb10641cd83e48c6b030c3b684350edd18be06187508c47188c21684290fbd18b61bc836085030a040854149829224ca30cc0c70c3118ae3d084350f49188e3d884270f59188629787248c3f216c21587fa8c3b1f0c21387c68c33030c3a645fd8806042a2e3c7d7084e1f4a2e0c0c30ee5165e362869f0a5e1b0a2adc0510a410fc60ae85c705690f4e1148142833b106c4af83f1033a21ec31883f5133e02042e083d28823156c2cb43e5883a1334260431b831215342a985928103001c005831b08220f94040452f801614ba08cc00b000e065c08c81ed04a200dc29285fc8c2f08a447d89668b8b051411d81408a9303d4069452f8b4e11de20d846b837e14bc31f44538282051411d8164889b20cc21a88388897112c23b82b1089a1712225c453089604842a4846a829b1fe422087ee822f03dc0ff8379029a034c08b89668c1310e43d542b38c120aca30ac1850c2709740c041cd8156001c005892b0399024e003800b033a21ec3188251012600da19fc405081e0cfa2f9c13d0bd3012402245c592ea15822c3c02310e6238225cc1d5054512960cd84438f6e0f6621a87b8878b008c07b82d90a7e270401e432584521312138c007001607fc2e2419b8872041621f87d4820714fc01188fc81f30a2c08540b78016106c18182ff078a0c144d240a993de139203fc88d0452107420d825d037a07d40c081050bb9012607c80fb0782012203cc41d0836066c1c2403780f201f41f78102800300dc2f585d90bd2090400080c7015216a40fe82ad083a0f64107834b01f60a3c14c8273074601fc2c38443016e09c20d5c325083102de0028299051e17cc0d582991176232c1698305008e11cc05b847c8887174c138438d80b61bda054c41b00be18041074001894a000400585e90bfe09040fe841d07b2083c13381fb045202a4070c727086e1cb2054c0a90aea) (ReplayFast.packedGroup 6 0x7c40a188ff12e10266246854280ff0f6c19d833d00fe024c21e80990f521bdc38140998a9e0cec01c848d0452050c0a2814703a6072409185df0231024e3d286f70dfd01fe01c83db067a148c2a7833b014a0c8421a843d02ce038c02b80990de1010602087cf06c601043df832700fe0c743e7803901be1e7c31f8229010f10f43e8404186260c9c043812d0002035c01c811f001e0c1c03f81130b360e441ca82cf0a1e1fb438280930081021e09683db065a0ddc0008307022604242cd83950f52021c16c884a86c711043c643278c32000400783270c6a044c287855a864f0ddc31a8307055e016c190c0c30e890c3619d82d085df10f43f342c58fca10d43ec42b188821f92089c3c90225037e02d80de846f10d442f413b886a1f6a089c30702260cb4177856b0ade157444182b1126e0d8a089c2cd05a20b4c1c8863b056103fe36284c081c7030c3aa40a581861d4a01cc18d014a00e40ce40d187d61b1a042c4350d9901b6035840280730c4c1bb800700020f1400583db06660cec19e806d08c6021406880390c06193c4f28027061a190a068c33d0a6e0ddc000800b086a08dc302865113ca009c1868644810b001c00083db08c60cec1bb83c5010a10d421e8463000e00041e2800b058a1bc432b861b0042279418686aa810b000437f844b02260c32036c33d07b60cec199800700020f1409d8321007219f437b864e807314f429b852b06ee0004003800b004603dc29080d301a207f407f8137028e115c01c82d300da0b3c1c8859b01c60c1404286c70d4d0c8629b8377086a08dc33f86f70ca108de0008007090104ee19e83db067604ec21a843d058a08dc32b42c581321f6211bc6f1099e1d8a09dc7a50dfe269c089c0210cd5040621a866a814b0c840ce818d014a14fc189800700020f14183846700160ab41bb88e90ac2158c2a8888302760f1c11b8101029e044a11bc30706ee23a42b085510ac6220c09d83c7000e00041e28467055a11e4089c59b0722099416782c508fe0a8420683ad140a0efc1e083270bf217dc2e784bb089208dc1cb84110225157e1bb82ae8a7f029431a44cf8042269a20ac4350fad0f164d684ce814b119c000800700160ab41bb80a5082a0c1c47485610ac61544441813b079214fc2af8101028e054c1838377055e016c33f83c5108d157e183837711d215842a88563110604ec1e48001001e143c3f3453f8a7e0ddc39588088a7f0004007850f10751056052841510ba0ddc00080070c72133c19e868b0a6e120607b83c51286034a20ac81f014b0ddc2338001000e002c15680a5060e23a42af85610ac614a42a8888302760f242cd82af07220e5402d82cf086a0b4c20a84810202051c0a984570cf91206000800f0a1e1f6a20ac8070002003c41985ef106902961bb84670002001c00582ad0e1a1204080814702a2054c20a84350c6e1a2419e802301ee14ac29b86f70a4200e4069872300a602940fe86db13fe067c09c4481886a0ddc00080070c6e120419e84cf0a4214ac29b868901ee034c06881fd026e04e40a38197007201b436d441590860f1433d40418c7e23240df822f0216168c0ee804108a50c860ce8321082a11042b2853f0dfe00a43d289a70679159619d83db86ee0f6a2adc0c30ead14fe00084630e12110437f802908960ddc186444b801618a44f286bc882b06741bb844b060e23a42b085630aa2220c09d83c908820abc222805b0fce000400784150fc90b66007841482970b640a5853f1382115a299c197027113c621e882c896712cc27884ae8a5f117c44b450f8922224a267c9cd12c2054c4b48143026e07441428241054513363c386f70de90d3e1a789fc899311043a144ad888210f43cb449984821772240c02700461c8c34481bf12c111ae141850488af008c4da4101826e04d44e48143028209040e881b1050a04040cf44558016169c2354245866222da118c4b5095a09144c64099813208c2201c21b0a8508c61188982843707bc0f581950a4907a6003800b032e273c09c81e9040a086c0bd40f181e2132404c898308062552223c435086e1f9220ac5ef0f490f4e22f8446875f25a44b081d10a1d000606180010e9e030c1d74099930603c404c84c8878710d43af43af800210d43a9438b883a0ea4262423187161322078c231075203c4240438b84620ea4240833912aa03c60a1804301e10d763ba843d0ee50d3621b8778867b0ddc266432188761c5218ec0c70df10c6e16783c3098909c616c80231221037606e8830839b1ca437d41ab864206aa06fc0df063503d607b80f511290006000819d818e05363e784350f9504660fe81f48213258c43c892081eb14cc06940df860e248a06ac33d066e1062049c3a7067a0b42040c43b0e3d01fe183870e80df2094001c4351051000600180d506ba109c215806f00fe0dd4040805b00aa037c000843b03361e843db86b901260f6a040c07f06ea035406f802d0102129206fc71d0f1d037621a8836800701fc1ba800300de016401380d506ba10ac0cd80810299000e0378059004e066c290800300fe0dd426681090f6d035606a835d0856063206dc375010103561ae8427085601bc06a805b00b20154000852f0c55035603f8377094a13342a7853700de0abc18282710612229a03fc35d084e01fc0ce85c68157)))) (q (q (ReplayFast.packedGroup 6 0x121c0a180eb01e60edc107815301f914b6133827f054507ce09c813703e612662d285b6865300740a081430a5a0ca41f9c28509310bde4ae842904f60bdc09043bf8b66065423c81830aca0a8a10ac88907e608521a4c3bf069209aa2e8c3a705a1021604286d087ff0a142b443f987f20ffc0b045cf88c2140a0abc15502ae0a8a2e5c3fb057e0d1c22b446788ce0db20d7c1fb03ee177c13382a280d701ac0d7446780d6119a24cc06b09310fbe03583ee88af01ac22b43b180d60ec2221c06b08850fce03583f2897f01ac25f40df80d6037a0d5c06b0355086e035821a875f01ac1d742d980d60b620f6c06b03d902de03580b681ab01ac06a416f80d605ba0d1c06b03450a5603582948a4b01ac29243dd80d60f720cfc06b033d171e03589e8834301ac0d045bd80d6239a2dcc06b0b79043e035810e8b6f01ac4d745b580d616e22d9c06b13b116ae03585b68b4f01ac2d5459d80d616d22b4c06b0bb90bde03582f6899701ac26542a380d60a8a244c22b0911041e0328106858f14842b482c68b3710c446741c7838e05120c2c5210309023e04785168973066425c458180aa1602288c49104ba07ea01dc59b007511d62148474819b17542d980cd0bad05de230817709c9048618b8510805700ac090459b8a5214520e7c459039d165e24681f68b270a0c12f4585890e24fa2b7c3e7071115960a882010a590eae1fd83aa897f15840a2828b0545076e104842f097d0136218801d02b2076c02645638452158227ec4f709fa0f341f4852289a7134c4c683bb06d915860a181d30289156e0aa81bb0281153e27b89eb090213ea2a3c5050a160ff40b044c9848612b21dac3b7077a0db208ec48d098613241da811c8833077406043b187620fa420c44f984e613e21c3c38712320e222a1c253132512e6215813487df0a1425c4329886204d203ac35300ea0fbc194453f80be065c0bd41af890e08240d741db83b604d2240c381090114f60dd88ec888708e422185f5111901e620d805f0c0201e229bc48703f114be113814282970dec0a5410b8442089c085418388c6019c12b81bd030514b600e89f48a57001c09c45238926031c1b7451388ba2772267c06708c605fa237c42b08dd1336104842f026513262468229098d13061bb880d06f2204a1bbc37b06ee20aa25dc195040a060420d84210272001c0fc409b813617f404f44ad89261792244c48d03f5120e246849109fd06be0d781f8890312141b740d381ee034a23fc39d01fa03aa1f9c3df07620fcc20c446788ce1652179c05506120bca23bc239047e12ba233c2c311ce0dba22bc595057e0ec44e5445586320afa047c52d011d06161ba818481bf006406f43af885e0eba1e9c2a907a5114e154852e82df117c0b742d988560b621f2c43907c9112e2458512871b01641c6444388c2184a083c45b020d109e00b88d6882b0a9c43843f1886a19da1edc2a911a900fe01f8452872f120c22c842711b10d860ec827703610d7621a8866867b10dc40342f5886a10dc41c42e985d220ca177c4350e7d0ba621e882e836b169c0da41f1887a19da0f6c05f13c907ae00a813683d3018c0c041b580c611da0c2c57f0ace0fc20b3c2a90b3900ce03280328227030c3a740ab939a26b40a98969031e02aa084c00f0a1d037e09b813902a2067a055c5ad054501b60cd84430156044c0368109067a153c20a80df00fd042600780010156143c036811302121174212848703e221ec19e800b030206140da854f06ee07a445986af0f0a1dec02a816683d31f1c1cb81670fd506d622a807e80db000405581b503d201b401882f483d300040558109036b003c22e819903d61092084c00f0002143c08441138156044c007845d000215f2089c001001e02ac2f7848d0a86042601880010fba189c3f087c306ee0f241b085750a8e07b402c80550dfa1aec0f4877f0882044c3c840ab8c560424055833d0dee000400782e9084a1234177843d0f9206d438142ef8f8a06d437f42e980620f6c174845b02590ba63e1833b0df902ae02d81090002003c0558425091a12441bb816705de1fb2055c05b01ae0ddc19e8167055e1bdc2908305061200b401180ab08b204ea055c0310002001c33486fd0f221aec1e280aa83db00c40f687e08213112c08480c30002003c17484350eda0d7422d857c85d3030c000800f0ede1dcc22d857d06990426084844a83df0d5c17441098642016c1bb800102ce04240f7855a889700c43174449886a1dd220ac7070f010b8e17182ca88230ce416842b1888a0ac2201c4371039039601180f701c90fae18486ce878f1a5c21e869287830d741a6c43506990b6622e82d8875b0c2404143978f8e01643804363882a1f8a193c309055d0c7629088b50ae6234217ac7d308761e4209dc13b0fcd0b66003800b0332275a0f7c00f091222620f6c37702cf0f6c1e4832d05e9048e28284e282330ff42814113801618fc46481bf03da051c31e817a813311042228866812710dc4234087810e21ac4364031818e00c203fc4ad008323ac3f24039887a1d52018c14d008200e408f8001067a153c03f809308c6150c04c84ad090e00c43f14099800202640494109814a10f4071409387b60cec19e80c30212024c22084cc82131324052407f80820cf42a7803900fe037e000854303de) (q (ReplayFast.packedGroup 6 0x11c4218818c800300040cd87b703360f64000c471085a01ec0ce80010f4e0c843d081a5022e197a000c001031201d4052804700020624238842d00ee1f1c3f1813d095d01de000818900ea06742388379034a07fc459854d086a14d4069866a80eb0674238842d0fae044c1bc81a503fe22cc15b8666808f0674238842d00b6011c3eb811306f206940ff80f50ccd011e052805b033a00042c3818908e210b40a480470cba06943ca404780b600042c385190452073402d82eb08e20b7c4968001031211c4063800704e2030c2148519045207940738277008e103450282bd058201dc03a80c88003031c2388429057200043e681a50cd10ae60638471085200043e9862f022e1f320d2c92d0722069215bc54d0a6a034a052c4350149026e0ee809a805300a40168386805300a437680250c9100a6014802708d106961bc81ff121e06942ba81470a62152428341a592ce226c487407b80f60c4a05bc2dd0d8501f638586f080f701f41b181ff086a031c005841b0b3a06f40db8471086210b42aa81b508520ae400387dd0f9e029437f8027056e016402887c50d7a01e418c82a3034a0c0410b835900f501f61b181ff0faa11c4089800b08361674218842d0aaa06d421482b9000e1bec3e980c7004e1f2c15b805900a210f43e086b90fb20c0c03e8079034a0c0405b807b89da01ea15bc51d0a4216442bf82b686c711c4216836288d3008432a4387804e008c32541a588e2106c003800b057a0b341678a0506ce0e1c2ed81a48573266423d82cc856f0de4487849b07220b3c15b82b908d112be238842d03361eec3968700846f08dc43244a3886e1daa000c0010c4511c62388001094506ae0d58472894710d43d74489921a18b2241c37901e911fe0de82a288e300043d5446f88822142235c21f0a490c0e166841b00160b4418185bd05fd11561e5826a88a712bc25a83bb12b5099e13381fa889711fc079441583a2075401b4401802e24b416f82710b720b32138c4d709d105a602a830904e104f602b8168819b08ec09e40c98192033208ec229023908be061822e85cb005c17240a9852202a20c0c00d03010ff600b85b286df123c1b743f780ae241a1fac45d08e10f6e00d8454878b094425d43c3802a0f12187c26d061d0ece24583f4875713141fe84c2851727ec0a04289802a0f6a065c01d0196152a091c4910512048a142c28b050a03aa1abc3b306ae09aa1c9c4370ca50d261fe846a85cb0b9408d83bd008d0ace2258229056508be153822b091a12242008424843f08bc10f82a2840f080c10382a2866b004c20a432f88be0f4417d4121862e10a409083b905850c961d1833906920b3a0acc2a3033e0564098425b885621ec2da8630841f0f0c3ae40f984b60a8a065c45d0972032c238409f844e158410782a2813b027407c809e861f13744f542ed861e09aa16ac4ad0567099c2ab4295866613a2083c10700ca0a5419a895c83b716144ad81da84cf099c2ef8561056505be032816e84eb0e7c1bf826a80fb0c5418783390b561b0c135407b80f609d403e42b384820a8a146c41d098a128c0fb4277859e0eac16641d78cca0c1c33441cd886e19b20b6c41d028604dc0a083f30269058e063806a82bb0aa445f413d8466053c15140a9852608840b1402b84ee0a3424189490056140c08c84ff080e08a419284d5085e08242958584805700ac1fb8277051a0e4c26f84d903a602a42b18143137e078c1818005026102a6054802b04ba0a341c9827709be13640e98563028614144df854703c6084411383fd11ee04c41688019098d02a6015825d051a0e4c0eb827709be136423781d3037609340d980a9039a10fc3e287dd0f4a0e34197830702d902a62cd8608805f1ebc21a87aa80570a344a4848304ee04f410282090546074c23c81bb0b360bb40fd82110452089c28284ff137e151c05483fd08a625a409a82d1003200ac017815d010e1d1c330894f0f6500be41f8435107900ae10880a9026a0064263862b015204d400481cf0032057416a8087005e1bac3a5802b0ea100be01782b306f21f1a263c79b02ba131a176c1e50ac104f60fa81f9027a0bb20aec05b02b9131e3a487bd0cc6253c3da4277851a25240e882a304ee06840cf81150ad2120c09781f5045204f428584ff1392106c275439384a609741518949038902a620d842b01510bb60038950842b0b442748214858f12442ac427980ca25ea017c02f07260b1c290891105da09e21fac00707bf0e8c1b8c37104cb0db4168826507ea0f7c502826a8803108416884c708020a0c507434b89160e8c1a545b987f6115a2d9c4310789169636684370da9156612e81e783f2079c0fd4423854a00421a3c331061222da0f3c2390ab225c44f1856883c7078c0f384e48303108c20f818102fe04e44e981d30a590b5e16682cf068e16e216ac5a505aa0b5a2d2c8f90f6d0dbe1e8836e89db07544fb428984b213b414481fa86d30a3c14c81c8867f0dfc1b5836905921694161891f000a108419f45a586fe0da41b582c9083610741b7800b067f0c0419f436b857a0aec003841d06dd0da61b4836b083a24521dbc2fb05fa106c00282c286ab09b4151406b80d61612067c2490545032e0ef8354819303242dd80cb0bcd032606780c90b7d083e0a2828b051e1584120852d03f6) (ReplayFast.packedGroup 6 0x73c10b8117071a084416d839104ca01f41ac4031842e088403b81e30545004e14c8493018e039c110821105b60e441328315054e004c05988c708560f0c01884ab0b3e081413b403181060d6c1a68083086e10d447a869a8027031c14c831504ca0b6c1c8849301ce084411082170166045c1c682eb08ca23641cc80fb00260d6c2188031086a0d92009c04912c2004c0e4411788f20a8c10282510a89020e02a805900b61a8a018c38d018e099418a807d00620b2c0138023072500c614c8493018e039c10882db0722099418a82eb0062020c17488f503ad01f61c68265018e124c3e981130062045c03e86f70b310a66136829885e7031c24982f285d310dc3bb42cb886e0d52155c3c30ccd0a6617a82e884eb1194212423f818e0c3a0c3c2290595027e061809e80f7252403d416b830e05aa0ecc00103b1026e0e9809a84570a6420a41f3880a0daa083c429020d04560de8114809310ac02441d586fa09d203bc89d00ed02ae0ea80aa808b0c5c17d40138026011204bc22b012d06b615584b68303015411f40b7855602da004c0090301068e000860c80f701ec0f941178e26009c3b140318062045a064c0c912fe0dac23940c99316068c0d681d101910dae1f183b10a450d963b4868486c708441c8835b86b610f43ba88f50d2d0d6e3b988f50d250d663b388f50d050d5632d80210de50cde19b84e883df07bc1cf809c8213000408442bf88760afa179c0550a4215cc184892905e50cfe031822e8667016402886d8865f110421d85c0857f11143ba422f892208ba0f0c25d13250646029869c815b02b40c881e0857b10ec237418d86de26f424783d108be102c1cf82bc82470f4c00089bd073e0f44205836f08be0aa4091849d031a0ec42368333065d0af615f83e909d60af42714219843207da18ec05500b61aca0a6c8c90c7e0cdc20c85010b4502f61ac80010ba502ce01780b3062605341ad80bd09490b16011831c856710dc3a7402f805e0c4c0a680b300da09c20b5c45909220974288889d132605ac19f414d829a06de05982b30625061e1148510807f168c0df80631192077401f801082ef13d412f40b391b60b12050c39f073209ac18181bb016602820b5c24102d60504265817c82d706dc0bb84f3054502be057809c824b016c1848187124a05ac1aa8124851b23d4335422f867e1442115c0c3075208ac146822e86930d242884359802e24b416f85cb05990d26084834886af136c229435583fa17821a4c491067e0034287433f84ba110c0fc431986320b3a192c511001e0b9628880010a1d0b5e07589db01dd0b2e0a2848d00562802124c2d70a9505964a481a1099902f6114848d054a02940a18563080215f40b282970482092405e81f4812322740484283814a15f210fc21f054617340a24271891a08a407341af802e0b7c0d741d9800e06be1678271074e115a05ec3ab0505025e1d481af045d0136218801705be242446f81d9073a0b941de82cb00e20134076809701790c8600a806a861f124c21782090b0a1514229827d061e137427a854104bd0a0e261828309be173c2c9431986060b3206ac0d5059509960638493074a0994062426d87460b6a066c45112b102a6104842f090e161422980a9044e033413681f8862b122c1ef4155879a1202022c0b502aa0112181c39901a90c061fd826a85c30b8413542fb88b611d2176c30d067601941b282fc85bb09b427042b98a9616341fe83b905cd0a4e14982b885b7124c063837085771014203838885270df416e82930b520aea15cc2db052a0bb4140833905710b6e11e841b0842245c1be837f059e0b6c208826a83cf124c06381e681ff122c19280fe85f3005c211423d85f20e7c1cc823d06660b2413a828106d50be6274839f073208f413a8281076d0bb614a828105f5057603a801b02b90b0e00c815c8583019404e83570599060e0c182a2857f24c41a4891c8527001c0008594818302740608953052621f211ec31505d903ee11e84c901f50af61d1834885730cfc13542b792820f8413c41e384e6078a089c573022503960728539121d0a061e7845484f710ec4294277829e05441514267829e054421780df041a0a8a090c2170be5041e0328317024209ec161850d020e0e22092c125117a15341b985710aee148a0d5c413081206aa0ecc5950ade0afa067c1d9019d05be063816e83d3124c06382a700f605140fd8179084906e60dc81c10ad214b40f4424b87f20a0211fc0590d3905262d2844508821b9a08ac1b700970944151404980f6085c0a48001083a07544b08153002a012c08a820507de012208ac8f7022a07e210ac437042906be11581ae842b10d437341d58002107c460404b92c2054c02541af8002271c125838a8123081c03b404b800a012c022809103aa22a20d2c28f04a6151c273418d818e13f4139854283130de42bd41578dca10f43714149844e01ea09ec0c709260db425684b1047e12f426941178a2e14842a881138ace252a073c26703ed034613f835481370a4c04d40c982ae050205bc42f11710296114807b8ac2000420e81af048207da03bc543131e085c15140758002001c005831911120f6c03a850911be281416d833b06720344135407580020f7417c8214808f02dc000800700160b342e885ab04d6143417e40018002))) (q (ReplayFast.packedGroup 6 0x1f6113863e80ef0144047407388b6098a032c18b07ed0176003800b020e0bda02dc657086a1962020c21502ad00fe0e683c68073004c2774033861201542af402d857a0352012c4c10569004e1328012803f15e41f5401384da007c0638493016610c400e846700260cdc0ea8370803f0ac4048801f00e60b6c02080c700260a9c012893b013a02da012c2db007e113200fc01f0082031c00982a7016624ec048803304f600940b78038804b009434688610ee2052c4344025805a196c356802505e500b601686e50c8e052c37440338166024400980c7054e24ec00f8093006600e6032807c8067024c01980b30082004c06382a71276024400f8493016e252416d80e70a7a088444f839107320e7c10882a3024208144c5826b03e627f42a2897f08e60cb412680390106017402d830904ea02340c58076807300e43b240938166024400980c7054e24ec0208123015e02da019c091008200ca048c013018e0a9c059893b0082005408981670f2e09ec04c8149005a0afa02ec68d11ea1dc202dc6ad11ea191a019c0c70926205416d80a101ce0e44108805a803f124c00980a30126018c16d81ad006600fc00f815f00ba103c1c081f3046204f420d81a30406081c0c981b9015900ce063801301260cfc01980910181024e01980b30122024a02dc841109e016c05840b7902a20cc41187610cf205a436a409184121514063858504fa024405b40b181f61daa051c2cb0165010622280408127028c05d40418082024c16d80c5013b0e7c00980c7054e08d449d81bf03d2053408584a68127032404e80b080cb004c032833b01260b32058c0a1025902760208013018e0a9c49d80ff01920274175831d01620e4408180bb0199040e063849301ce084414c40ff8192027400980c7054e010449d8123015e028c06686c90eb2208440e88050cde014c08140cd863a241406682f3004607c2066c6410d9a040c36940a38026031c057823f01460582064c013018e0a9c020893b0226240203ec01302c2162c06683cb05da113c03e832a8177031c249820901761614217854508a609f40bb40c1892608242a080ba8163058411f80cc8147004c063833f02c608242c28155000a151413e8501060608cc051829d0389027622280410026031c04e80b10142075a058c2a71276044c00a816710150276020809d123607a44a48221022d027604e8013018e0a9c020893b09260c743c486610e8e0b6c07380f700460e44108853a815f23cc4a4889d0a7a0a8a04ec013018e0a9c020893b0226246a016c02d05e5024e16480c080e7004c03181ad06760a6c447807d03ce0f3c125809d12e601cc1a980b112a5010622282db0082031401fc0c700260a9c0f48501007d010622280410142024c0628041018e124c07382db01d210dc1b1405d802601741cc839f060602bc13540c180260e640f74091818e124c00980e701220b6a050c0130bda0cec16d89fd081e0b02049c43d012502460aa80a1012101f6060801280831114009807d00820306032845b0181010603e8041080601f402080c9123603fc092890281ff01f4020833c8193004c03e8041018e0cd40a44041818e124c00982db05aa156c44f804107320e7c10b8221081e032203ec0c5018e124c009807d0082019419d83cb12fe0bf203ec0c70926004c15382db05aa156c02082170442103c0f982a301fe01f41e681a481ff081c1c0813c81ab204421a880e8163004c03180d50676118c4a08279056e0f3c19580b1013903b600c85328183004c19d80c081ab0be400080d4818b10f406240d580260b7c17c890906fe0df41b380d481d3016c09640c585ea20ba060c2ff04f2257c18883cf050203041cc82e2806712140098065067600cc186841b073e0b041e5838105fa0fb4118408380b6014c36e404186e20e7c1cc801305c20c6201cc8450d0221240b486d6802702cc0098493018e08f407480ff010603fc0098039018a078c02040c5807203fc37f87530f4a015c03f80c7002602cc16d82d505860e441088113051900e601c80ff00fd00e607f8013018e02cc0f182db05aa0b0c1c88211022600e40e482cf11ea10d43334083874a0314076858b047e0f2c04140ff831a004c11e80c701660e8c1d9840b0b16058c1e580ff0c1e0d2a167c05100ae1aca081c37b0205063600982cf07a6004c059800108560632167c01308be163c05942cb802a058a05bc949022e031c05b83af08ca02a40b24013802604b214cc43706b50a4e1ae8860847b08f414982cf05a20ce42d5427588921de20f1c493018e039c10b81e7022a169a0e7c43d039d075e21b884c839f10dc42e41c9887a1c0a090c40f089e0f54291411380920f0a066c161019a162a080c677086a19ca07dc8f50d0d02ee06384930b0a0824217854504fa08cc14b854f08ed020e1da838e80e30a9c16f88df084e00441a980710175004e0638315002501f6219827480270ac4009407791ea1a62009c2990926031c07382170442099400980b311e609dc0a083ef00ee0054090407781660a6424980c701ce088400988f304ee0ca415381cf042e045c1c68265062a01dc03e82e90946044c21b83550a4101f603b8493053202cc06380e70442085c08b821105b60e441c688f5020101de24982990166031c0738221002623cc13b8329054e) (q (ReplayFast.packedGroup 6 0x2c16c83c50412036409c8053084a04342598103019e08944ad4053821200aa01bc03700da00b4023c02b001602cc23c894904360f141518257044206f42d681f5024e05ea01bc037088e00ac01ec31300e2129201bc02b006e1f6408287b700e20c4a01bc7d70056000400580370166020407f80ab0f1d00de3338023072a00ac1bc80e5121e062410985750a62034c0ff8037025a02cc02a80bf0d7100de015877d077e1e3a015c001033a01b401e80b30056015c0a6805d072a00dc3d587a10cce011c01187d7031203a4029819b0d7205743db405d8056030c15940578056030c159803d016608240fe802b033a00041ca80370fae0de448785750a62034c1554037886e00ae01e80b300562524003819d00da000400587b30f521f64071806503fa08240f282050fd201741bc84390f7a0f0c1948117028a19b409381c309da03d401b805680cb001c3ec806d0f6600040a681370cda051c21c87bd022e0b4c29380e900a601d4360405d8002001c13b82a3026a074409f4047807a02cc04d809c807b17240ce806d01021e2405680810186031c0008007027a1ac43c3874312161e5c053865d007a22ac02e80470aa61e443c980650bb100f604080c3007a1d0a056c0810186083c00580ad017a041c0ce40ad833a01b40168075121600f60ce80810002001c05987970f0e197405680e9004603dc16985150a5200f40a380d9026e03740fe8482813b02cc00380d9029e00041048139090e00ac4a480df02aa0a8c2db836108a62612043c0b3010e00ae04e82290055000e2e4808108620354040800105120464384805100ce10bc06e80130bb2118c00188250ce600840c240038102000414487090bb2004c21780dd000600841f8400380ce118c0288185000504f60a586b0826302cc0d3813d0292050c0a88160823b16c424b85ae81a3023c15c40c5851e0a1c25f40bb801204d2054c70d061202a412d86ca8163004c05d812480f301e40f640a990360c1c41340a5854e020446086708143009c2ec409d929212341148597028607d40038001093204e2015c209023a00ac0a2408392920fbc0a0404982a625240a6814311ee0124110819e80e7054c29740398bd602cc01c8061129209c405280b1000e028201cc03902b6027415380b30412160c45080730452071a039c42f0412228406f849100e6001c06c813902ae0d8422985a080e7082421784910a6e0d5c2c240398bd6057c3038131016601cc01c8083051e0342041c0a902be181c0598083072e04c409e80c502c6053c478803902b2167c0d481ab00c2127c250821e82b3170c4fe8343080e0c041504131816604c404dc5df0442168201cc0a902be181c1cb813d016600e403580c300da026a039c15f0c0e01cc03040a98166057c0548606818b020c059845d018a05641fa40a9800e09c42c280a904420592050c209014204e20adc15b0165058e21581410956050c09a813707420ffa0acc159126a0fec20382a082bf057c2f54161897e112a0afc0b3092a056e05880608137004c04d871882b30d3c166409b8e36193438b86ef0792026c162415784b2094c13b414d82a607aa025c949029a11e40254155885604dc09c81a704ed053623c8417133a11fa087c27f021d045e12480b281e703ac079894d0486045a0a4c21d0291052e0298786826711e403383c51292060a068c019085e23c413380b6818b11e40cc842b099e25c40a580d102a204cc10580c4829710ac0cc899b0a2503e62e3825501f1052611681a0827b02cc21583c2814308a42d0814504d20282098c01d11e206842cd8589041a09da051c059004e028a092c125103210e4417412587ca10fc40b41238e22008433c40518dea01443584121879204b208ac3750229046623181ed00020b0a08bc2470265045602a8326821f074c0e5405780ae064207dc0c304020862066c205032a0e1205bc019016d02d610485370b0a10bc243845305ba13ec20681da80f302fc000841b002a065c02f807913e6033401b817f040202d429640bf8032065c02f83c5017e106c00081a302fe033411580fa817f017c1e28197003203b44e7896b006e077415182570a7e07042fd80bf081e22ba086c42102e607d2085c2a304ae088c0fd410780da00b2081c40d077613ec12740ff8402056a07dc2010545039e02986b4808f0cec02381668097095c02540cd81da065c02f807908361074098898102fe07dc11d8159021903260c0812c818b268423e8351081e13e428940c180aa0eb205dc0130705026e1758333013502de0cf8134811b018c2b64071813a023200fc2ad003d005e00b8070816325240c340a982a602a2057c949022d02b600981d8808f0a5402340a7802606ba051c87f0489028613f811504bd027615380a1001609c4248851104ba11841a4899309ca12a404e40a18a1e0004117408d8452050c0a28563011a12340de817903ea09041038a0102320c6a04ec2a70922224c04e800102d50276248825d0a1e118417284e5000208844f782731325026e02a86a480370a9400d409985de1cda01dc02100a2029c01d4093886a1a52048c1cf052501f603e8063037e18fc46485c50442026c08782a3084209440fc826f02f501ce1548072811f103c2098388811b0a9c14140838516077c44f4077804201da00dc01b1145) (ReplayFast.packedGroup 6 0xbc1898001002602ca000c007016600044a480150012003c0a280b3003a001c001800904ee252400280710072009c010805a8013001c059801d00de25242cd813f02da15a413f8056800302cc00e802500220b4c0008007028a007c059800d0016050c0078075028e013c01480090a4e00fa008c1170949003e021829f0235002e2b280b2800302cc00a8000800700640594001894a00a400080d700350006059801d054a000402780108003000c0db8007016600742188009012e0004015800b0a961634169806706e6023c14f82e700ba01940a1814501e20e440a380950a36220c1af80e1001e10dc01b400b836e0024059800b0236023c1f380228017000c059801d001210c4000802b012e001c03380fd00ba051425f809506d1000605980070016000400b831f0646008c08d806705cd008e0db80070166007421882bb06820e2422b83bd00c9005e0db80b301a21632005c0b3003a10c42c489d3001609cc04f400b800602cc2188007011a025c022834500d1002601483c0800f129411380290782002401480b3054a01b4089800301660ab4152806d000e005a004c0b3086212941e1811706520b4c0a38029044200e4004800b0045006e059801d0036013c21883c30782005e00b803e801f06dc348800f0dc1008e0148040802b01cc4a4801502a6008a012c01b0949008e02485e9040a020c4be40099292037c102800880330814037401781660ca408b814700a5003e0a18147028a06cc03b888b007500361fe80b2801700ec01f400984ee02da003c04f012e0142002c1bb03860a8a001c0810166001403580b3000600240258006801301ec0014007800e00640438002800f003409d803d000e08dc0598009002e000c4e6803d0242001c01287e304c2024a004c0170166000c005814d01da0022005c005002e000c05984790062004400582a304ee008a005c0b30006088429240098166000c0058007004a002401e800f0fc5001e012800d003200140598003002e11e401e83d7005a03b40a68139026e02e40ca84f704ee00cc01e80050166000c00b8139000e04dc0ca8277012206f40a884d10242022401e8121001204740458488805b009401681fd007a04840048379091200d419887dc8063001400b80b30006011c05d402d800600f40148090804b003400180b3000a006400b803d0c0e0184003813903fa1be428f80990dfa0de401a400d802e00342f78024801f024401f8331004214842b98041086a10f42c0886e801b001400b80b3000600340078151048204da012c461000602cc23c80310649008e4e9823902e204fa00cc0b30032000a002c005000602cc23c8949078a0a8c0de82570b5a04a40bd4019815e088412b8556802f000c00c81bd083a106c00180b308f2252400b40198166000c20e841b08f217140a08145025605f413e8017819a0a8a004c0b3000600f4004841b036a01e40644009809e005c0cb801912d600240084017800600f403d80c88027007403540038166049408f80230006004c08f80230006007403e85d9004a00f408f80230006007403e804d002e1764386802d0cee028c32a40178862242400b80ff1289013608f80230006007403e85d901620094080801d054e0134008402d823e008c0018431007a1c3418280cb11be19d41858640804b00f43868059004214842b98025060a032c3c8830b0d6100961228792804702c401e882900be1b2c04d809d005a02a401285d900c60214011856b0aba27444124023807a1c34058805f0d96026c04e802d015220a401285d900c60214011875b00aa0bc4196898309e100963868021068e19c42b5855d00fe009204ec2a70162007403e80110bb20284010875b0ce2013603f804c813702c402f86cb007a1c3402a88290136007403e85d90a420cc42b982450b020c140658826813702c402f86cb007a1c34060802c80bf0a9c02f80190021025e152801d002100060008130811b000407940858002029203fc001064101f6000808c80f7000403e4031800200c200bc001002d01d600082d6809b0004026407180020a12037c00100f501ae000806a80db000449d40678002261a032c00101dd017600080ea802300040084057800207ea01ec03d026602ca01ec03d00fd001e0c7800680a3039c3cc403385220312014c00104e1007e0008110803700042b640138002006a001c02d00060e6c0098001054e24ec01986b080271c2438640038166015c0cc8195032e063c153801300ca000c386805d00020a9c10488dd03c202d2001c00100a20a9c0338289058e000c014857d030a02d406e4013800201442ec8013012e01b424380dd06ee007c386828901b600840f88122803f007c157406d800203ec0854065800210840ba8173025e004202bc0b30bb2015c032806d0e1a016401085210ae61c3435883470f2501b62ec80650042118c03384cf12e2043c2668051030a0372032c0650e1a0004144810080cb000432e832100bb037408a808480af000405982a700be2312029c2d30a4d011e093814307e6050201bc7270dbe00ec347402b853a0a5c0d889d2801f11e423080f8801711e42354007832a11aa000c00700020cba003c0c30002011c1074001808e0004063808100dd00060598037090e00ac000800f000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14994 : (runProg 6 (evenMask 217) (s14994,get4 s14994 0) p14994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h2 h9 h10 h13 h50 h51 h57 h67 h74 h77 h89 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s14994 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7553 u116 116) u119 119),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u89 Z1335 89),(R u112 Z2435 112),Z5990⟩,⟨Z298,(R u96 Z1601 96),(R u113 Z2921 113),Z6827⟩,⟨(R Z695 u13 13),Z1922,Z3260,(R (R Z7079 u13 13) u77 77)⟩,⟨(R Z1093 u81 81),Z2168,Z3722,(R (R (R Z7407 u13 13) u77 77) u119 119)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7609,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u89 Z1397 89),(R u113 Z2515 113),(R (R Z6310 u13 13) u77 77)⟩,⟨(R Z351 u67 67),(R u96 Z1655 96),Z2985,Z6888⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z1966,Z3327,Z7143⟩,⟨Z1134,Z2228,Z4758,(R (R (R Z7428 u13 13) u77 77) u116 116)⟩⟩,⟨⟨⟨Z186,Z7650,Z186,Z186⟩,(R u96 Z1450 96),(R u51 (R u49 Z2588 49) 51),Z6718⟩,⟨Z405,Z1762,(R Z3046 u115 115),(R (R Z6944 u13 13) u77 77)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2025,Z3454,Z7170⟩,⟨Z1188,(R u112 Z2286 112),Z4981,(R (R (R Z7462 u13 13) u77 77) u116 116)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7806 u116 116),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1522 32),(R u113 Z2725 113),(R (R Z6783 u13 13) u77 77)⟩,⟨Z531,Z1851,Z3147,Z7020⟩,⟨(R Z1039 u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3635,Z7330⟩,⟨Z1250,(R u112 Z2376 112),Z5242,(R (R Z7482 u13 13) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7574 u119 119),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u89 Z1342 89),(R u112 Z2474 112),Z6106⟩,⟨Z308,(R u96 Z1605 96),(R u113 Z2930 113),(R Z6857 u116 116)⟩,⟨(R Z771 u77 77),Z1931,(R u48 (R u32 Z3284 32) 48),(R Z7091 u119 119)⟩,⟨Z1102,(R Z2185 u74 74),Z3823,(R (R Z7413 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7614 u119 119),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u89 Z1401 89),(R u113 Z2554 113),(R (R (R Z6334 u13 13) u77 77) u119 119)⟩,⟨Z377,(R u113 (R u65 Z1704 65) 113),Z2990,Z6899⟩,⟨Z921,Z1974,Z3352,(R Z7154 u119 119)⟩,⟨Z1140,Z2235,Z4861,(R (R Z7432 u13 13) u77 77)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z7676 u116 116),(R Z190 u67 67),(R Z190 u67 67)⟩,(R u96 Z1457 96),(R u51 Z2633 51),Z6732⟩,⟨(R u10 Z471 10),Z1796,Z3077,Z6963⟩,⟨Z993,(R u112 Z2061 112),Z3491,(R (R Z7298 u13 13) u77 77)⟩,⟨(R Z1198 u119 119),Z2312,Z5014,(R (R Z7466 u13 13) u77 77)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z7815,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u96 Z1547 96),Z2748,(R (R Z6788 u13 13) u77 77)⟩,⟨Z557,(R Z1870 u116 116),Z3155,Z7034⟩,⟨(R (R Z1065 u17 17) u53 53),Z2130,Z3651,(R Z7358 u119 119)⟩,⟨(R u89 Z1286 89),(R u112 Z2386 112),Z5516,(R (R Z7486 u13 13) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),(R Z7593 u119 119),(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,Z1360,(R u112 Z2480 112),(R Z6146 u116 116)⟩,⟨Z329,(R u96 Z1644 96),(R u113 (R u89 Z2937 89) 113),Z6867⟩,⟨(R u48 (R u32 Z787 32) 48),Z1953,(R u112 (R u96 Z3310 96) 112),Z7105⟩,⟨Z1124,Z2189,Z3848,(R (R Z7418 u13 13) u77 77)⟩⟩,⟨⟨⟨Z146,(R Z7620 u116 116),Z146,Z146⟩,Z1406,(R u113 Z2558 113),(R Z6436 u119 119)⟩,⟨Z386,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2995,(R (R Z6933 u13 13) u77 77)⟩,⟨(R Z930 u81 81),Z1993,Z3412,(R (R Z7159 u116 116) u119 119)⟩,⟨Z1145,(R u112 Z2269 112),Z4896,(R (R Z7450 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7755 u116 116) u119 119),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u89 Z1497 89),(R u51 Z2637 51),(R Z6744 u119 119)⟩,⟨(R u10 (R (R Z481 u2 2) u9 9) 10),(R (R Z1817 u67 67) u115 115),(R Z3100 u116 116),(R Z6967 u119 119)⟩,⟨Z1017,(R u112 Z2070 112),Z3521,(R (R Z7302 u13 13) u77 77)⟩,⟨(R u96 Z1229 96),Z2338,Z5063,(R (R Z7472 u13 13) u77 77)⟩⟩,⟨⟨Z277,(R u96 Z1557 96),Z2783,Z6811⟩,⟨(R Z563 u67 67),(R (R Z1894 u33 33) u53 53),Z3163,(R Z7062 u116 116)⟩,⟨Z1071,Z2135,Z3668,Z7375⟩,⟨(R u89 Z1299 89),(R u48 Z2411 48),Z5634,(R Z7495 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7601 u119 119),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u89 Z1389 89),(R u112 Z2487 112),Z6254⟩,⟨Z346,(R u96 Z1649 96),(R (R Z2970 u50 50) u57 57),Z6876⟩,⟨(R u112 (R u96 Z819 96) 112),Z1957,Z3322,Z7130⟩,⟨Z1128,Z2217,Z3866,(R (R Z7424 u13 13) u77 77)⟩⟩,⟨⟨⟨(R Z162 u2 2),(R Z7628 u119 119),(R Z162 u2 2),(R Z162 u2 2)⟩,(R u96 Z1440 96),(R u51 (R u49 Z2578 49) 51),(R Z6614 u119 119)⟩,⟨Z400,Z1752,(R u51 Z3004 51),(R (R (R Z6940 u13 13) u77 77) u116 116)⟩,⟨(R Z934 u81 81),Z2014,Z3424,(R Z7163 u119 119)⟩,⟨Z1177,(R u112 Z2279 112),Z4942,(R (R (R Z7457 u13 13) u77 77) u119 119)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z7787 u119 119),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u89 Z1505 89),(R u113 Z2712 113),(R Z6775 u119 119)⟩,⟨Z518,Z1834,Z3135,Z6993⟩,⟨Z1027,(R u112 Z2076 112),Z3589,Z7324⟩,⟨(R u96 Z1238 96),(R Z2347 u77 77),Z5105,(R (R (R Z7477 u13 13) u77 77) u116 116)⟩⟩,⟨⟨Z294,(R u32 Z1575 32),Z2866,Z6816⟩,⟨(R Z612 u74 74),Z1911,Z3207,(R (R Z7075 u13 13) u77 77)⟩,⟨Z1083,(R u10 Z2146 10),Z3701,(R Z7393 u119 119)⟩,⟨(R u89 (R Z1305 u81 81) 89),(R u112 Z2431 112),Z5799,(R Z7535 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R Z7557 u119 119),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,(R u89 Z1337 89),(R u112 Z2436 112),(R Z6006 u116 116)⟩,⟨Z299,(R u96 Z1602 96),(R u113 Z2924 113),(R Z6842 u116 116)⟩,⟨(R (R Z720 u74 74) u77 77),Z1923,(R Z3261 u119 119),(R (R Z7080 u13 13) u77 77)⟩,⟨(R Z1094 u81 81),Z2176,Z3756,(R (R Z7409 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z7610,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u89 Z1398 89),(R u113 Z2516 113),(R (R Z6322 u13 13) u77 77)⟩,⟨(R Z352 u67 67),(R u96 Z1658 96),Z2987,Z6889⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z1967,Z3328,(R Z7146 u116 116)⟩,⟨Z1137,Z2229,Z4828,(R (R Z7429 u13 13) u77 77)⟩⟩,⟨⟨⟨Z187,(R Z7661 u116 116),Z187,Z187⟩,(R u96 Z1451 96),(R u51 (R u49 Z2589 49) 51),(R Z6725 u116 116)⟩,⟨(R u89 (R u65 Z446 65) 89),Z1763,(R Z3047 u115 115),Z6946⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z2027 u119 119),Z3460,(R (R Z7294 u13 13) u77 77)⟩,⟨Z1191,(R u112 Z2287 112),Z4984,(R (R Z7463 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7808 u119 119),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1533 32),(R u113 Z2726 113),(R (R Z6784 u13 13) u77 77)⟩,⟨(R Z534 u9 9),Z1853,Z3152,(R (R Z7023 u116 116) u119 119)⟩,⟨(R Z1040 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3637,(R Z7337 u116 116)⟩,⟨(R u89 Z1281 89),(R u112 Z2377 112),Z5251,(R (R (R Z7483 u13 13) u77 77) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7589,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1348,(R u112 Z2476 112),(R (R Z6110 u13 13) u77 77)⟩,⟨Z309,(R u96 Z1606 96),(R u113 Z2933 113),(R Z6859 u119 119)⟩,⟨(R Z773 u77 77),Z1934,(R u112 (R u96 Z3300 96) 112),Z7093⟩,⟨Z1105,(R Z2186 u74 74),Z3831,(R (R Z7415 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7615,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u89 Z1402 89),(R u113 Z2555 113),(R (R Z6338 u13 13) u77 77)⟩,⟨Z380,(R u113 (R u65 Z1705 65) 113),Z2991,(R Z6926 u116 116)⟩,⟨Z922,Z1976,Z3359,Z7155⟩,⟨Z1141,Z2238,Z4865,(R (R (R Z7447 u13 13) u77 77) u116 116)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z7684 u119 119),(R Z191 u67 67),(R Z191 u67 67)⟩,(R u96 Z1458 96),(R u51 Z2634 51),Z6735⟩,⟨(R u10 Z472 10),(R Z1812 u115 115),Z3078,Z6964⟩,⟨Z999,(R u112 Z2064 112),Z3493,(R (R Z7299 u13 13) u77 77)⟩,⟨(R Z1199 u119 119),Z2326,Z5019,(R (R (R Z7468 u13 13) u77 77) u116 116)⟩⟩,⟨⟨⟨Z247,(R (R Z7819 u116 116) u119 119),Z247,Z247⟩,(R u96 Z1548 96),(R (R Z2757 u50 50) u53 53),(R (R (R Z6789 u13 13) u77 77) u119 119)⟩,⟨(R Z559 u67 67),Z1871,Z3156,(R (R Z7053 u13 13) u77 77)⟩,⟨(R (R Z1067 u17 17) u53 53),Z2131,Z3661,Z7360⟩,⟨(R u89 Z1290 89),(R u112 Z2387 112),Z5591,(R (R Z7487 u13 13) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7594,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1380,(R u112 Z2481 112),(R Z6154 u119 119)⟩,⟨Z336,(R u96 Z1645 96),(R u113 (R u89 Z2939 89) 113),(R (R Z6870 u116 116) u119 119)⟩,⟨(R u48 (R u32 Z793 32) 48),Z1954,Z3317,(R Z7112 u116 116)⟩,⟨Z1125,Z2204,Z3854,(R (R (R Z7419 u13 13) u77 77) u119 119)⟩⟩,⟨⟨⟨Z147,(R Z7621 u116 116),Z147,Z147⟩,Z1411,(R Z2574 u116 116),(R Z6478 u119 119)⟩,⟨Z389,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2996,(R (R Z6934 u13 13) u77 77)⟩,⟨(R Z931 u81 81),Z2004,Z3417,(R Z7160 u116 116)⟩,⟨Z1148,(R u112 Z2273 112),Z4906,(R (R Z7451 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7757 u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u89 Z1499 89),(R u51 Z2638 51),Z6746⟩,⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z1818,(R Z3103 u116 116),Z6968⟩,⟨Z1018,(R u112 Z2071 112),Z3524,(R (R (R Z7303 u13 13) u77 77) u119 119)⟩,⟨(R u96 Z1232 96),(R Z2344 u77 77),Z5078,(R (R (R Z7474 u13 13) u77 77) u116 116)⟩⟩,⟨⟨Z286,(R u96 Z1558 96),Z2784,(R Z6812 u116 116)⟩,⟨(R Z564 u67 67),(R (R Z1896 u33 33) u53 53),Z3193,Z7066⟩,⟨Z1077,Z2136,Z3670,(R (R Z7384 u116 116) u119 119)⟩,⟨(R u89 (R Z1301 u81 81) 89),(R u112 Z2428 112),Z5635,(R Z7497 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7605,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u89 Z1390 89),(R u113 Z2507 113),(R Z6270 u116 116)⟩,⟨(R Z347 u67 67),(R u96 Z1650 96),(R (R Z2971 u50 50) u57 57),(R Z6879 u119 119)⟩,⟨(R u112 (R u96 Z822 96) 112),Z1959,Z3323,Z7136⟩,⟨Z1129,Z2223,Z3868,(R (R Z7425 u13 13) u77 77)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z7629 u119 119),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u96 Z1444 96),(R u51 (R u49 Z2579 49) 51),(R (R Z6660 u116 116) u119 119)⟩,⟨Z401,Z1759,(R u51 Z3007 51),(R (R Z6941 u13 13) u77 77)⟩,⟨Z936,Z2016,Z3427,(R Z7167 u119 119)⟩,⟨Z1180,(R u112 Z2280 112),Z4953,(R (R Z7458 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7803 u116 116),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1507,(R u113 Z2713 113),Z6777⟩,⟨Z519,Z1845,Z3140,(R Z7010 u116 116)⟩,⟨Z1029,Z2083,Z3613,Z7325⟩,⟨(R u96 Z1241 96),(R u48 Z2361 48),Z5128,(R (R (R Z7478 u13 13) u77 77) u116 116)⟩⟩,⟨⟨Z295,(R u32 Z1578 32),(R (R Z2887 u116 116) u119 119),Z6821⟩,⟨(R Z614 u74 74),Z1918,Z3208,(R (R (R Z7076 u13 13) u77 77) u116 116)⟩,⟨(R Z1089 u81 81),(R u10 Z2156 10),Z3703,(R (R Z7403 u13 13) u77 77)⟩,⟨(R u89 (R Z1306 u81 81) 89),(R u112 Z2432 112),Z5958,(R Z7540 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7570,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u89 Z1338 89),(R u112 Z2472 112),(R Z6014 u119 119)⟩,⟨Z302,(R u96 Z1603 96),(R u113 Z2927 113),(R Z6844 u119 119)⟩,⟨(R Z745 u13 13),Z1924,(R Z3262 u119 119),(R (R Z7081 u13 13) u77 77)⟩,⟨Z1095,Z2179,Z3763,(R (R Z7410 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7612 u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u89 Z1399 89),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R (R Z6326 u13 13) u77 77) u116 116)⟩,⟨Z353,(R u113 (R u65 Z1695 65) 113),Z2988,Z6891⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z1970,Z3333,(R Z7148 u119 119)⟩,⟨Z1138,Z2230,Z4831,(R (R (R Z7430 u13 13) u77 77) u119 119)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z7665,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u96 Z1452 96),(R u51 (R u49 Z2590 49) 51),(R Z6727 u119 119)⟩,⟨(R u65 Z447 65),Z1765,(R Z3049 u115 115),Z6947⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u48 Z2050 48),Z3465,(R (R Z7295 u13 13) u77 77)⟩,⟨(R Z1196 u119 119),Z2295,Z4992,(R (R (R Z7464 u13 13) u77 77) u119 119)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7812 u119 119),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1535 32),(R Z2731 u119 119),(R (R Z6785 u13 13) u77 77)⟩,⟨(R Z536 u9 9),Z1859,Z3153,(R Z7025 u116 116)⟩,⟨(R Z1041 u116 116),Z2110,Z3639,Z7341⟩,⟨(R u89 Z1283 89),(R u112 Z2378 112),Z5375,(R (R (R Z7484 u13 13) u77 77) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7590,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1351,(R u112 Z2477 112),Z6130⟩,⟨Z310,(R u96 Z1607 96),(R u113 (R u89 Z2934 89) 113),Z6861⟩,⟨(R Z774 u77 77),Z1943,(R u112 (R u96 Z3306 96) 112),(R Z7101 u116 116)⟩,⟨Z1114,(R Z2187 u74 74),Z3842,(R (R Z7416 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z7616,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1403,(R u113 Z2556 113),Z6410⟩,⟨Z382,Z1712,Z2993,Z6930⟩,⟨Z924,Z1977,Z3385,Z7156⟩,⟨Z1142,Z2242,Z4866,(R (R Z7448 u13 13) u77 77)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z7742 u116 116),(R Z192 u67 67),(R Z192 u67 67)⟩,Z1466,(R u51 Z2635 51),Z6738⟩,⟨(R u10 Z475 10),(R (R Z1814 u67 67) u115 115),Z3081,(R Z6965 u116 116)⟩,⟨Z1005,(R u112 Z2065 112),Z3495,(R (R Z7300 u13 13) u77 77)⟩,⟨(R Z1200 u119 119),Z2327,Z5020,(R (R Z7469 u13 13) u77 77)⟩⟩,⟨⟨⟨Z249,(R Z7828 u119 119),Z249,Z249⟩,(R u96 Z1549 96),Z2777,(R (R Z6791 u13 13) u77 77)⟩,⟨(R Z560 u67 67),Z1873,Z3157,Z7055⟩,⟨(R (R Z1068 u17 17) u53 53),Z2133,Z3665,(R Z7371 u116 116)⟩,⟨(R u89 Z1292 89),(R u112 Z2388 112),Z5610,(R (R Z7488 u13 13) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7595,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1381 u25 25),(R u112 Z2483 112),Z6162⟩,⟨Z340,(R u96 Z1646 96),Z2946,(R Z6871 u116 116)⟩,⟨(R u48 (R u32 Z797 32) 48),Z1955,Z3319,(R Z7114 u119 119)⟩,⟨Z1126,Z2205,Z3860,(R (R Z7420 u13 13) u77 77)⟩⟩,⟨⟨⟨Z158,(R Z7622 u116 116),Z158,Z158⟩,(R u32 Z1419 32),(R u51 (R u49 Z2576 49) 51),Z6534⟩,⟨Z391,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2997,(R (R Z6936 u13 13) u77 77)⟩,⟨(R Z932 u81 81),Z2007,Z3418,(R Z7161 u116 116)⟩,⟨Z1164,(R u112 Z2274 112),Z4911,(R (R Z7454 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7782 u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1501,Z2646,Z6766⟩,⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z1821,(R Z3104 u116 116),Z6969⟩,⟨Z1021,(R u112 Z2073 112),Z3525,(R (R Z7305 u13 13) u77 77)⟩,⟨(R u96 Z1235 96),(R Z2345 u77 77),Z5089,(R (R (R (R Z7475 u13 13) u77 77) u116 116) u119 119)⟩⟩,⟨⟨Z288,(R u96 Z1559 96),Z2785,Z6813⟩,⟨Z565,(R (R Z1897 u33 33) u53 53),Z3202,(R (R Z7069 u13 13) u77 77)⟩,⟨Z1078,Z2144,Z3697,(R Z7386 u116 116)⟩,⟨(R u89 (R Z1302 u81 81) 89),(R u112 Z2429 112),Z5637,(R Z7506 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z7606 u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1394,(R u113 Z2508 113),(R (R Z6294 u13 13) u77 77)⟩,⟨(R Z348 u67 67),(R u96 Z1652 96),Z2978,(R (R Z6886 u13 13) u77 77)⟩,⟨(R u112 (R u96 Z823 96) 112),Z1960,Z3325,(R Z7139 u116 116)⟩,⟨Z1131,Z2224,Z3881,(R (R Z7426 u13 13) u77 77)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z7646 u116 116),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u96 Z1445 96),(R u51 (R u49 Z2586 49) 51),(R Z6668 u116 116)⟩,⟨Z403,Z1760,Z3035,(R (R (R Z6942 u13 13) u77 77) u119 119)⟩,⟨Z967,Z2021,Z3430,(R Z7168 u119 119)⟩,⟨Z1185,(R u112 Z2281 112),Z4956,(R (R Z7459 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7804 u116 116) u119 119),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u89 Z1510 89),(R u113 Z2714 113),(R (R Z6780 u13 13) u77 77)⟩,⟨Z521,Z1846,Z3141,Z7014⟩,⟨Z1036,(R (R Z2105 u9 9) u33 33),Z3632,(R Z7326 u116 116)⟩,⟨(R u96 Z1244 96),(R u48 Z2364 48),Z5230,(R (R (R Z7479 u13 13) u77 77) u119 119)⟩⟩,⟨⟨Z296,(R u96 Z1599 96),(R (R Z2891 u116 116) u119 119),(R Z6823 u116 116)⟩,⟨(R Z617 u74 74),Z1919,Z3210,(R (R Z7077 u13 13) u77 77)⟩,⟨(R Z1090 u81 81),Z2164,Z3704,(R (R (R Z7405 u13 13) u77 77) u116 116)⟩,⟨Z1307,(R u112 Z2433 112),Z5966,(R Z7542 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7572 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u89 Z1340 89),(R u112 Z2473 112),(R (R Z6042 u13 13) u77 77)⟩,⟨Z305,(R u96 Z1604 96),(R u113 (R u89 Z2928 89) 113),Z6846⟩,⟨(R Z748 u13 13),Z1930,(R u48 (R u32 Z3283 32) 48),(R Z7089 u116 116)⟩,⟨Z1101,(R Z2184 u74 74),Z3813,(R (R Z7411 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7613,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u89 Z1400 89),(R u113 Z2553 113),(R (R Z6330 u13 13) u77 77)⟩,⟨Z354,(R u113 (R u65 Z1701 65) 113),Z2989,(R Z6895 u116 116)⟩,⟨Z920,Z1971,Z3351,(R Z7152 u116 116)⟩,⟨Z1139,Z2232,Z4833,(R (R Z7431 u13 13) u77 77)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z7674 u116 116) u119 119),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u96 Z1456 96),(R u51 (R u49 Z2591 49) 51),Z6729⟩,⟨(R u89 (R u65 Z452 65) 89),(R Z1787 u33 33),(R Z3051 u115 115),Z6961⟩,⟨Z989,(R u112 Z2058 112),Z3488,(R (R Z7297 u13 13) u77 77)⟩,⟨(R Z1197 u119 119),Z2306,Z5002,(R (R Z7465 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7813 u119 119),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1546 96),Z2734,(R (R (R Z6787 u13 13) u77 77) u116 116)⟩,⟨Z548,(R Z1869 u116 116),Z3154,(R Z7032 u119 119)⟩,⟨Z1042,Z2113,Z3641,(R Z7356 u116 116)⟩,⟨(R u89 Z1284 89),(R u112 Z2385 112),Z5436,(R (R (R Z7485 u13 13) u77 77) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7591 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1359 u74 74),(R u112 Z2478 112),Z6132⟩,⟨Z323,(R u96 Z1643 96),(R u113 Z2936 113),(R Z6863 u116 116)⟩,⟨Z775,Z1951,(R u112 (R u96 Z3309 96) 112),(R Z7103 u119 119)⟩,⟨Z1122,(R Z2188 u74 74),Z3847,(R (R (R Z7417 u13 13) u77 77) u116 116)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7619 u116 116) u119 119),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1404,(R u113 Z2557 113),(R Z6428 u116 116)⟩,⟨Z383,(R (R Z1733 u33 33) u50 50),Z2994,(R (R Z6932 u13 13) u77 77)⟩,⟨Z926,Z1990,Z3397,(R Z7158 u116 116)⟩,⟨Z1143,(R u48 Z2261 48),Z4895,(R (R (R Z7449 u13 13) u77 77) u119 119)⟩⟩,⟨⟨⟨Z194,Z7746,Z194,Z194⟩,(R (R Z1489 u13 13) u25 25),(R u51 Z2636 51),(R Z6742 u116 116)⟩,⟨(R u10 Z478 10),(R (R Z1815 u67 67) u115 115),Z3082,Z6966⟩,⟨Z1016,(R u112 Z2067 112),Z3496,(R (R (R Z7301 u13 13) u77 77) u116 116)⟩,⟨(R u32 Z1221 32),Z2332,Z5022,(R (R (R Z7470 u13 13) u77 77) u119 119)⟩⟩,⟨⟨⟨Z255,(R Z7835 u116 116),Z255,Z255⟩,(R u96 Z1556 96),Z2782,Z6810⟩,⟨(R Z562 u67 67),(R (R Z1892 u33 33) u53 53),Z3158,Z7058⟩,⟨Z1070,Z2134,Z3666,(R Z7373 u119 119)⟩,⟨(R u89 Z1296 89),(R u112 Z2389 112),Z5618,Z7492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7599 u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u89 Z1388 89),(R u112 Z2485 112),(R (R Z6234 u13 13) u77 77)⟩,⟨Z341,(R u96 Z1648 96),Z2959,(R Z6872 u116 116)⟩,⟨(R u112 (R u96 Z813 96) 112),Z1956,Z3321,Z7129⟩,⟨Z1127,Z2214,Z3863,(R (R Z7421 u13 13) u77 77)⟩⟩,⟨⟨⟨Z161,(R Z7627 u119 119),Z161,Z161⟩,(R u32 Z1432 32),(R u51 (R u49 Z2577 49) 51),(R Z6606 u116 116)⟩,⟨Z392,Z1750,Z2998,(R (R Z6938 u13 13) u77 77)⟩,⟨(R Z933 u81 81),Z2010,Z3420,(R Z7162 u116 116)⟩,⟨Z1175,(R u112 Z2275 112),Z4927,(R (R (R Z7455 u13 13) u77 77) u116 116)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z7783 u116 116) u119 119),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u89 Z1503 89),Z2648,(R Z6773 u116 116)⟩,⟨Z512,Z1822,Z3105,Z6980⟩,⟨Z1023,(R u112 Z2074 112),Z3578,(R (R Z7306 u13 13) u77 77)⟩,⟨(R u96 Z1236 96),(R Z2346 u77 77),Z5095,(R (R (R Z7476 u13 13) u77 77) u116 116)⟩⟩,⟨⟨Z289,(R u96 Z1560 96),Z2786,(R Z6814 u119 119)⟩,⟨(R u10 Z567 10),Z1899,Z3206,(R (R Z7070 u13 13) u77 77)⟩,⟨Z1082,(R u10 Z2145 10),Z3699,Z7390⟩,⟨(R u89 (R Z1304 u81 81) 89),(R u112 Z2430 112),Z5798,(R Z7508 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R Z7608 u119 119),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1395,(R u113 Z2509 113),(R (R Z6298 u13 13) u77 77)⟩,⟨(R Z349 u67 67),(R u96 Z1653 96),Z2979,Z6887⟩,⟨Z883,Z1962,Z3326,(R Z7141 u119 119)⟩,⟨Z1133,Z2226,Z4741,(R (R Z7427 u13 13) u77 77)⟩⟩,⟨⟨⟨Z179,(R Z7648 u119 119),Z179,Z179⟩,(R u96 Z1446 96),(R u51 (R u49 Z2587 49) 51),(R Z6696 u119 119)⟩,⟨Z404,Z1761,Z3044,(R (R Z6943 u13 13) u77 77)⟩,⟨(R (R Z984 u81 81) u115 115),(R Z2024 u119 119),Z3451,(R Z7169 u119 119)⟩,⟨Z1186,(R u112 Z2285 112),Z4959,(R (R Z7461 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7805 u116 116),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1516 u77 77),(R u113 Z2724 113),(R (R Z6781 u13 13) u77 77)⟩,⟨Z522,Z1848,Z3146,(R Z7016 u116 116)⟩,⟨(R Z1038 u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3633,(R Z7328 u119 119)⟩,⟨(R u96 Z1245 96),(R u112 Z2375 112),Z5240,(R (R Z7480 u13 13) u77 77)⟩⟩,⟨⟨Z297,(R u96 Z1600 96),(R Z2892 u116 116),(R Z6825 u119 119)⟩,⟨Z671,Z1920,(R Z3259 u119 119),(R (R (R Z7078 u13 13) u77 77) u119 119)⟩,⟨(R Z1091 u81 81),Z2167,Z3706,(R (R Z7406 u13 13) u77 77)⟩,⟨(R u10 Z1327 10),(R u112 Z2434 112),(R (R Z5970 u13 13) u77 77),(R Z7552 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14994 ok14994)
