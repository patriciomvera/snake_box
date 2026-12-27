import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s12771 : Store4 := (node (node (node (node (node (lf 57349) (lf 1564849) (lf 69826975031351) (lf 945832893065084940)) (node (lf 927837190414786698) (lf 59928551710733) (lf 3326247) (lf 693636809342795798)) (node (lf 1302559) (lf 14832804037) (lf 963877533110681628) (lf 882796794349125670)) (node (lf 16174686377) (lf 1810593) (lf 137449758998646) (lf 1071986461069115442))) (node (node (lf 4764803079) (lf 117111747322053) (lf 16980599021) (lf 747675611388231694)) (node (lf 10182836931263069331460) (lf 8707854109071898083468) (lf 3342663) (lf 945838390623223830)) (node (lf 12148121769) (lf 5973385289) (lf 963877535123947578) (lf 16778215474)) (node (lf 65424633258007) (lf 16040960235) (lf 6124994647185017716744) (lf 1126015363751788626))) (node (node (lf 109962438246537) (lf 57729259986953) (lf 3219847) (lf 82473304375316)) (node (lf 10256777044238889312262) (lf 5436465225) (lf 3244397) (lf 115459056353306)) (node (lf 10920940896786848227336) (lf 138003542139091) (lf 7600743184681767469072) (lf 129756465823826)) (node (lf 16711622837) (lf 1957999) (lf 891787497708077064) (lf 16711622837))) (node (node (lf 42333143965709) (lf 7969930299079227113608) (lf 3244303) (lf 1044916484390141972)) (node (lf 7969822190145161576584) (lf 981901281160872082) (lf 3416479) (lf 1062934182374506522)) (node (lf 15906218125) (lf 14832853197) (lf 9298113862040845713436) (lf 909835981346619442)) (node (lf 1564735) (lf 1007735) (lf 7231790286609372577804) (lf 1564735)))) (node (node (node (lf 1597579) (lf 2105529) (lf 2056315) (lf 882782500697964556)) (node (lf 79724190736521) (lf 121509793849541) (lf 3350935) (lf 7231871356900223533078)) (node (lf 87421577519247) (lf 52232641372183) (lf 963877533244899358) (lf 1044926380934758438)) (node (lf 1482805) (lf 1917122) (lf 630578722541502472) (lf 137447141720114))) (node (node (lf 2617434119) (lf 116561924366530) (lf 140204578824383) (lf 127552879132686)) (node (lf 99516339626131) (lf 61028197556239) (lf 3293515) (lf 82471291338774)) (node (lf 1474732) (lf 14564384969) (lf 963880284506996808) (lf 130855037943876)) (node (lf 105015642742935) (lf 16040943819) (lf 6125012661583527231496) (lf 1071984262582747240))) (node (node (lf 1812045835) (lf 128106595147973) (lf 3293443) (lf 7748380189865518874644)) (node (lf 118209782210711) (lf 14027448525) (lf 3342703) (lf 10335731738)) (node (lf 15637749927) (lf 120410684874907) (lf 7379409281792660979736) (lf 130857453863016)) (node (lf 138001528610971) (lf 140203907735759) (lf 1071931485487251464) (lf 138001528610971))) (node (node (lf 112711552868493) (lf 1486230763086635018) (lf 3162391) (lf 1125981278890770452)) (node (lf 32437539397643) (lf 51132995510293) (lf 878287698908119056) (lf 127554489745446)) (node (lf 105015105872015) (lf 14832803997) (lf 9297978755151535980574) (lf 1071965570347876402)) (node (lf 12819325103) (lf 1007667) (lf 693631311784656908) (lf 12819325103)))) (node (node (node (lf 1409359877) (lf 1630403) (lf 139105067163867) (lf 6124994650483552600078)) (node (lf 7674638256168252833928) (lf 114912724033677) (lf 3178821) (lf 111060741341206)) (node (lf 270367) (lf 119311441649815) (lf 963877534318641198) (lf 13153894450)) (node (lf 1515701) (lf 1621361843598065704) (lf 639585917232857096) (lf 909835984299442246))) (node (node (lf 40133852274697) (lf 1468220762757849094) (lf 1056889) (lf 882783596854001678)) (node (lf 954862087250813074) (lf 114912858267791) (lf 3408225) (lf 1044917584841736214)) (node (lf 1324087979945549830) (lf 16711885013) (lf 963883583041880142) (lf 130855172161606)) (node (lf 3825655849) (lf 1639371844329504812) (lf 107761266884616) (lf 1126030756914577518))) (node (node (lf 5033385995) (lf 128107668906183) (lf 3514795) (lf 111060607123476)) (node (lf 13745439023113) (lf 16174948557) (lf 3375481) (lf 945840589646479386)) (node (lf 15637749897) (lf 1126020867820175514) (lf 7600842268271616311320) (lf 15838658668)) (node (lf 8389107757) (lf 62129856913457) (lf 7453376393276635529224) (lf 8389107757))) (node (node (lf 25840603766799) (lf 129207314784459) (lf 3424537) (lf 8560199058696801173524)) (node (lf 15944730714125) (lf 121510330785989) (lf 954870333050617872) (lf 882796790993535014)) (node (lf 1071961176664227982) (lf 6376054815) (lf 725160912994074632) (lf 1126010965704917042)) (node (lf 12819292319) (lf 16980287669) (lf 111060070252556) (lf 12819292319)))) (node (node (node (lf 4630683653) (lf 11953868503918762827780) (lf 2072701) (lf 84671925010446)) (node (lf 10403111059) (lf 130306960629901) (lf 3162439) (lf 137449020801046)) (node (lf 1319071) (lf 118761685827734) (lf 1135014320695902262) (lf 15570108466)) (node (lf 1499191) (lf 136355549880488) (lf 666607514997129224) (lf 8781713139655863271498))) (node (node (lf 79791760605864921497911300) (lf 117661570228418) (lf 2105593) (lf 882783600209592334)) (node (lf 47830836387863) (lf 936862535504150670) (lf 3228009) (lf 747682203894595610)) (node (lf 12215189671) (lf 16711884953) (lf 1144031966183538774) (lf 129755928952906)) (node (lf 12416639145) (lf 1135039063399416012) (lf 129751499767816) (lf 12416639145))) (node (node (lf 10403045515) (lf 128107668906181) (lf 3260681) (lf 137448886583316)) (node (lf 84122774184073) (lf 1728595) (lf 3187075) (lf 8707773014585280905242)) (node (lf 15906250925) (lf 8389369933) (lf 9371765728147973521432) (lf 1062957271447273522)) (node (lf 12685058205) (lf 9445818464107210014896) (lf 1125974681821560840) (lf 12685058205))) (node (node (lf 81605370723245044522893318) (lf 8634058124478159274122) (lf 3359007) (lf 8781695095570539806740)) (node (lf 8117288054694580748428) (lf 117112149942421) (lf 963877532842246168) (lf 1062940778772709414)) (node (lf 11879702673) (lf 1056857) (lf 1319030) (lf 1126015363751493682)) (node (lf 17114325151) (lf 8523817079) (lf 130851279847436) (lf 17114325151))))) (node (node (node (node (lf 90117) (lf 2105535) (lf 13872528070710259286072) (lf 1062926485121548300)) (node (lf 927837191354310794) (lf 59928551661581) (lf 3457321) (lf 693636813906198550)) (node (lf 17044242358287) (lf 1761367) (lf 1135014318951071772) (lf 8707755006783841157158)) (node (lf 16174686353) (lf 1777873) (lf 5460866824533992112136) (lf 129750291808306))) (node (node (lf 1543626759) (lf 954875284611965122) (lf 16980599005) (lf 9529868302)) (node (lf 10182981059645284720644) (lf 1695823) (lf 3162443) (lf 1044917583901769750)) (node (lf 12081004712) (lf 8120901717) (lf 1135014320964337722) (lf 111063828348996)) (node (lf 65424633159703) (lf 16846266603) (lf 675614714251886600) (lf 8781713156148537688168))) (node (node (lf 109962438312073) (lf 57729259970569) (lf 3227907) (lf 7453160227091591118868)) (node (lf 10256777044239291965446) (lf 7583965263) (lf 3309933) (lf 127553684439066)) (node (lf 11879653543) (lf 121510733439131) (lf 5829873772398985314328) (lf 130855977467986)) (node (lf 12416524441) (lf 1648386740367253582) (lf 945830694041829384) (lf 12416524441))) (node (node (lf 81000834017453136196747268) (lf 8560262142083443769480) (lf 3522833) (lf 1062930883168059412)) (node (lf 7969822190145161560200) (lf 981902380672499858) (lf 3441021) (lf 11140481062)) (node (lf 130304812884109) (lf 16980353243) (lf 6715398556030482104350) (lf 945864778902454322)) (node (lf 4228243487) (lf 974931) (lf 666609718583787532) (lf 4228243487)))) (node (node (node (lf 1597587) (lf 2105521) (lf 8523849851) (lf 9224254819355742208012)) (node (lf 97316511015053) (lf 130305886871749) (lf 3473729) (lf 7748380190965030502422)) (node (lf 720663361889681550) (lf 65426780905495) (lf 878297596123529256) (lf 1062940779444273190)) (node (lf 31339638579221) (lf 1908841) (lf 5534662808028219293704) (lf 909834884787814468))) (node (node (lf 4764917767) (lf 1468220762757857351) (lf 140754603065534) (lf 129751902421006)) (node (lf 117110136316053) (lf 61028197523471) (lf 3342667) (lf 1125982378402398230)) (node (lf 1368103) (lf 16711885015) (lf 1135017070347386952) (lf 13154304068)) (node (lf 104465954168998) (lf 16846250187) (lf 747672308289945608) (lf 1126027458379694184))) (node (node (lf 5033271307) (lf 110514274869385) (lf 3318163) (lf 8560036929110215540756)) (node (lf 963857191877664914) (lf 14027448521) (lf 3482023) (lf 137449289236506)) (node (lf 15637815465) (lf 138003407855771) (lf 7600770210677578252312) (lf 15570223208)) (node (lf 104466222637210) (lf 1144046262788145326) (lf 74774709944328) (lf 104466222637210))) (node (node (lf 774704907479523466) (lf 1486237360156401674) (lf 3277079) (lf 882786898744475668)) (node (lf 120407060603027) (lf 119311307530437) (lf 878288798419763216) (lf 129753513033766)) (node (lf 131403384938639) (lf 16980353229) (lf 8855364992568851546158) (lf 1126008766681628722)) (node (lf 12819325087) (lf 679987) (lf 747674511876603916) (lf 12819325087)))) (node (node (node (lf 4630585349) (lf 1663171) (lf 1144052860663447770) (lf 82472901722126)) (node (lf 10134659219) (lf 130306155323533) (lf 3195205) (lf 129752439291926)) (node (lf 270365) (lf 118211661586583) (lf 1135014320159031342) (lf 13288128562)) (node (lf 12685058197) (lf 136905372803273) (lf 5534689829625983565832) (lf 1071965570885075014))) (node (node (lf 40134926016521) (lf 963883583378350274) (lf 1056881) (lf 945833992576712718)) (node (lf 954862087519248530) (lf 113813078204559) (lf 3490145) (lf 1062931983351250966)) (node (lf 1324087980348203014) (lf 14564368537) (lf 963886881576763476) (lf 13288521798)) (node (lf 3825655833) (lf 1639378441399271468) (lf 111059801817096) (lf 3825655833))) (node (node (lf 9597722763) (lf 128106595147913) (lf 3547567) (lf 115458653700116)) (node (lf 84628054252200188107210772) (lf 16174948553) (lf 3449251) (lf 1071941381091901466)) (node (lf 8560118009301034123400) (lf 6241820749) (lf 7379517368183718068248) (lf 15972876398)) (node (lf 8389107741) (lf 132507192107241) (lf 945830696458010632) (lf 8389107741))) (node (node (lf 43432789811215) (lf 8043708269824413548682) (lf 3473689) (lf 8781559987581718446100)) (node (lf 85837127663781805736280076) (lf 14832804051) (lf 963877532305375248) (lf 891803990382493734)) (node (lf 3288719377) (lf 8523604047) (lf 725162013311025172) (lf 1044950569250865202)) (node (lf 17114325175) (lf 16913465556) (lf 115458116829196) (lf 17114325175)))) (node (node (node (lf 1006706695) (lf 1459208065542299652) (lf 14020102025499227553884) (lf 693632411296284686)) (node (lf 14161207443) (lf 8707854109071898132676) (lf 3211591) (lf 882787994900512790)) (node (lf 1319069) (lf 5973401685) (lf 900827140340645946) (lf 15838576690)) (node (lf 31339772796951) (lf 131957033337000) (lf 7231790284410349322248) (lf 1071967769908330570))) (node (node (lf 79791760605869319544422404) (lf 1646665) (lf 2105585) (lf 8707908115977032499214)) (node (lf 47832447000599) (lf 1071971074416656526) (lf 3309929) (lf 7305658335394219212826)) (node (lf 12215238823) (lf 1794139) (lf 1144052856904466556) (lf 130855440597066)) (node (lf 12416639129) (lf 1135039063399415980) (lf 130851011411976) (lf 12416639129))) (node (node (lf 13624270987) (lf 119310502109321) (lf 3293449) (lf 882786895388885012)) (node (lf 119307280507017) (lf 118211795902611) (lf 3219847) (lf 909811795043631130)) (node (lf 130304007577741) (lf 6241755165) (lf 6715326497336932417564) (lf 1071964470836232242)) (node (lf 16980091061) (lf 9445818464107209818288) (lf 78074720927756) (lf 16980091061))) (node (node (lf 96216999387275) (lf 1679437) (lf 3162407) (lf 1044916485330108436)) (node (lf 8117414157133615939732) (lf 14295916693) (lf 1135014318682636312) (lf 1071947978161668134)) (node (lf 11879686313) (lf 106390194915959185433296928) (lf 2105462) (lf 1062977062656868402)) (node (lf 1056817) (lf 8121147479) (lf 9396207628) (lf 1056817))))) (node (node (node (node (lf 141837671120900) (lf 1548465) (lf 16712016089) (lf 76973733199884)) (node (lf 1187857) (lf 114912724082885) (lf 3277107) (lf 91269531746326)) (node (lf 34636696870935) (lf 48934106488855) (lf 878294296917508126) (lf 891803993603883046)) (node (lf 3691421747) (lf 1712289) (lf 76974940848136) (lf 130849803452466))) (node (node (lf 2617368583) (lf 112163609419970) (lf 16980598973) (lf 107761669537806)) (node (lf 10182981059645553156100) (lf 61028197556295) (lf 3195211) (lf 1062931982679687190)) (node (lf 1409192) (lf 5973286937) (lf 927851487487967304) (lf 127556503011396)) (node (lf 93696104730989123407757334) (lf 15906726091) (lf 7748308125674411048968) (lf 1062977063327989864))) (node (node (lf 1138699) (lf 114912455614661) (lf 3260675) (lf 8559964871516177481748)) (node (lf 118207768879251) (lf 5436448785) (lf 3211631) (lf 129752707727386)) (node (lf 12416524455) (lf 138003542139035) (lf 6715317487938654404632) (lf 14093828178)) (node (lf 16711622809) (lf 1648386740299874350) (lf 1044909887320375304) (lf 16711622809))) (node (node (lf 95117487743115) (lf 1663051) (lf 3195157) (lf 1071938082557018132)) (node (lf 1269787) (lf 1744981) (lf 3383707) (lf 107763280150566)) (node (lf 1062952877965025420) (lf 14832853149) (lf 7379517371482252951582) (lf 1044943972181000242)) (node (lf 8523341871) (lf 974899) (lf 9224038646573628030988) (lf 8523341871)))) (node (node (node (lf 13020315786) (lf 9445588753034933305504) (lf 8523833435) (lf 1125976880844816396)) (node (lf 114908697043081) (lf 112713566560397) (lf 3522881) (lf 747680009434742806)) (node (lf 855771900802187414) (lf 119311441748167) (lf 900827139132686376) (lf 1071947978699030566)) (node (lf 33538661834773) (lf 1621361844068098088) (lf 6124958618387998687240) (lf 1071964471373447236))) (node (node (lf 4765048839) (lf 1468216364308684806) (lf 1056895) (lf 130851414065166)) (node (lf 810733705035423890) (lf 100949364644900102929465358) (lf 3359055) (lf 882787998256103446)) (node (lf 30239724216359) (lf 14564384921) (lf 963882483530252364) (lf 127556637229126)) (node (lf 101167352037526) (lf 1941613) (lf 747672312853348360) (lf 1071986461606002796))) (node (node (lf 1812062219) (lf 128107132035271) (lf 3326211) (lf 9932521492)) (node (lf 963870386017198226) (lf 16174948559) (lf 3424627) (lf 891797393312727066)) (node (lf 12416524425) (lf 138003407790235) (lf 9297870665461944008728) (lf 137454523727976)) (node (lf 4094124061) (lf 1144045712696787118) (lf 1125974681821003784) (lf 4094124061))) (node (node (lf 918820095555379338) (lf 1486237360290619402) (lf 3326231) (lf 9224254823753788719124)) (node (lf 120407060603019) (lf 14564368595) (lf 878294295977984016) (lf 11141038118)) (node (lf 131404458745999) (lf 14832738461) (lf 9372062982216054931510) (lf 945866977925742642)) (node (lf 17114325179) (lf 1666398940255895602) (lf 9395650572) (lf 17114325179)))) (node (node (node (lf 1409392645) (lf 1728707) (lf 1144052860663447738) (lf 675618012786769934)) (node (lf 10403094675) (lf 121509793800333) (lf 3227973) (lf 130851950936086)) (node (lf 270361) (lf 118761685926086) (lf 900827140072210486) (lf 13556596786)) (node (lf 1548469) (lf 136905372803241) (lf 6124985639985762959368) (lf 945866980341727306))) (node (node (lf 40134926082057) (lf 113263121064130) (lf 2105599) (lf 78073244827662)) (node (lf 1237015) (lf 131405532684431) (lf 3539297) (lf 1071939182606008342)) (node (lf 100067236446375) (lf 16711885001) (lf 1135023667417153620) (lf 115462277578826)) (node (lf 3825541145) (lf 132507057627309) (lf 115457848393736) (lf 3825541145))) (node (node (lf 10403029131) (lf 128107132035269) (lf 3178761) (lf 127553281785876)) (node (lf 84628054252200188107210760) (lf 14027399313) (lf 3506553) (lf 882790197279359002)) (node (lf 1417261) (lf 8389369941) (lf 7600878297068635340824) (lf 16778215542)) (node (lf 12685107381) (lf 132507057856721) (lf 1044909888260341768) (lf 12685107381))) (node (node (lf 43433863553039) (lf 8634004080183119200394) (lf 3522841) (lf 909808496508747796)) (node (lf 86322065875085) (lf 121510330785941) (lf 878304192119652376) (lf 909818389160411174)) (node (lf 3288670225) (lf 6375989279) (lf 1318962) (lf 1071972167417741362)) (node (lf 12819226783) (lf 16644735156) (lf 127552744914956) (lf 12819226783)))) (node (node (node (lf 1543577607) (lf 1459212463588810756) (lf 14020102025499227422780) (lf 91268994875406)) (node (lf 14161240211) (lf 8117504253868195217548) (lf 3260743) (lf 891795194289471510)) (node (lf 1319065) (lf 5973401673) (lf 918841538850160698) (lf 15972810802)) (node (lf 30239992635415) (lf 136355079848104) (lf 8781316786604770230280) (lf 1126010965705277514))) (node (node (lf 92369178460297) (lf 57729259987013) (lf 3162371) (lf 1044913186795225102)) (node (lf 47832447049751) (lf 1071970524325265550) (lf 3178861) (lf 747682208457998362)) (node (lf 1384489) (lf 67626072629275) (lf 5829855753602429288464) (lf 13556957258)) (node (lf 12416622761) (lf 1135037413930401964) (lf 9127772168) (lf 12416622761))) (node (node (lf 13624369291) (lf 128106595131529) (lf 3326217) (lf 891794094777843732)) (node (lf 6789122479188201341064) (lf 981902380739748034) (lf 3375485) (lf 945840592062660634)) (node (lf 12684992653) (lf 8389369885) (lf 7822338307344378200092) (lf 107760058925106)) (node (lf 12684992669) (lf 9445818464106941382832) (lf 81373255860236) (lf 12684992669))) (node (node (lf 113809185431691) (lf 59928551710789) (lf 3211559) (lf 1062930883839623188)) (node (lf 8117414157133615939724) (lf 14564368581) (lf 878304192388087836) (lf 91267384360998)) (node (lf 11879686289) (lf 1810649) (lf 127554154201138) (lf 1071984262045827122)) (node (lf 96718788214909369626001440) (lf 8523800663) (lf 137448349712396) (lf 96718788214909369626001440))))) (node (node (node (node (lf 1204363) (lf 2105533) (lf 1153058409375531192) (lf 1125976880844259340)) (node (lf 82209907429036952849055752) (lf 114912724082829) (lf 3359031) (lf 747680004871340054)) (node (lf 86441664369572614550765582) (lf 47834326425623) (lf 927848736225869854) (lf 909818392113397798)) (node (lf 1378133375436881971) (lf 1153042465383121056) (lf 7231754255613330292744) (lf 1126030756914511922))) (node (node (lf 4764852231) (lf 116561655931074) (lf 9445872513899808129212) (lf 111060204470286)) (node (lf 99516071190675) (lf 43435743043599) (lf 3244363) (lf 1071939182068645910)) (node (lf 1474728) (lf 14564384981) (lf 954873085252239432) (lf 129755526299716)) (node (lf 101717107859607) (lf 16846282987) (lf 675614718815289352) (lf 9224435013918372233320))) (node (node (lf 1006739467) (lf 119310502125765) (lf 3285391) (lf 6125012668180596998164)) (node (lf 100615985488019) (lf 5436416017) (lf 3285391) (lf 130852219371546)) (node (lf 11342766217) (lf 138003407855819) (lf 6420178589958019465240) (lf 129757942218856)) (node (lf 138001394393243) (lf 132507192090831) (lf 1062924286098292744) (lf 138001394393243))) (node (node (lf 95118293049483) (lf 1486237360290627659) (lf 3277077) (lf 81371779710996)) (node (lf 32437673631771) (lf 46734814781461) (lf 878285499884830736) (lf 108862791794726)) (node (lf 61026049777679) (lf 14832804045) (lf 7600878300367170224158) (lf 1062958370958917682)) (node (lf 12819325111) (lf 1007699) (lf 84671790792716) (lf 12819325111)))) (node (node (node (lf 872488965) (lf 1614019) (lf 140204713140443) (lf 8559955861018387841038)) (node (lf 7674638256168252850316) (lf 121509793849485) (lf 3547567) (lf 10066739222)) (node (lf 855771900802187406) (lf 119311441748119) (lf 1135014319756378152) (lf 1125991174495977510)) (node (lf 12416622741) (lf 1621357445551554600) (lf 78074452492296) (lf 1126007667170394180))) (node (node (lf 22541666230281) (lf 1468220762355195910) (lf 1056893) (lf 9530425358)) (node (lf 954848893111279762) (lf 114912858300559) (lf 3318163) (lf 7453376400973216923670)) (node (lf 1324083581899038726) (lf 14564368585) (lf 1135019269370642508) (lf 129755660517446)) (node (lf 104465886920854) (lf 1639378441600868428) (lf 9127215112) (lf 1126029657402949740))) (node (node (lf 5033287691) (lf 114912455614601) (lf 3350935) (lf 107762072190996)) (node (lf 963870386419851410) (lf 14027432137) (lf 3252619) (lf 909811792090644506)) (node (lf 15637881001) (lf 990912328639266970) (lf 9371657641756916432920) (lf 130857722298476)) (node (lf 8389107771) (lf 62129856946281) (lf 882780301674709000) (lf 8389107771))) (node (node (lf 918828891648401546) (lf 120410416455883) (lf 3375385) (lf 7453376399873705295892)) (node (lf 6862900449933387776138) (lf 119311307530389) (lf 878301992559493136) (lf 137450094542886)) (node (lf 1071953480082833550) (lf 6376054863) (lf 9298113888429124780108) (lf 1071967769371164722)) (node (lf 12819292335) (lf 16711852213) (lf 107761535320076) (lf 12819292335)))) (node (node (node (lf 4630618117) (lf 1613893) (lf 1135045110511911098) (lf 675618017350172686)) (node (lf 14161191059) (lf 130305886822541) (lf 3342661) (lf 10067296278)) (node (lf 270353) (lf 118761685926038) (lf 963877534855512118) (lf 14093533234)) (node (lf 1482901) (lf 132506789159081) (lf 81372987424776) (lf 1044946172144058442))) (node (node (lf 79791760533807327459983364) (lf 117661167575234) (lf 2105597) (lf 1125977980355887118)) (node (lf 30238650343447) (lf 1071971074416656582) (lf 3211625) (lf 1125982378402955286)) (node (lf 11678318759) (lf 14564270233) (lf 1135024766928781398) (lf 127556905664586)) (node (lf 12416639157) (lf 139104127393965) (lf 127552476479496) (lf 12416639157))) (node (node (lf 13624254603) (lf 114912455598217) (lf 3211529) (lf 9933078548)) (node (lf 84628054252200188107194376) (lf 16174948497) (lf 3539321) (lf 891797396534116378)) (node (lf 11879686285) (lf 6241820701) (lf 9297978751853001097240) (lf 891820483057057842)) (node (lf 12685058221) (lf 9445818464107210014928) (lf 1071931486024613896) (lf 12685058221))) (node (node (lf 43433863667727) (lf 8634058123378647646346) (lf 3391773) (lf 945837293527777300)) (node (lf 6936696433977169445004) (lf 14295916741) (lf 900827138058944536) (lf 1044926379994791974)) (node (lf 11879702701) (lf 8523603999) (lf 2105394) (lf 115456640434226)) (node (lf 17114325167) (lf 16913170612) (lf 129751768203276) (lf 17114325167)))) (node (node (node (lf 2617319431) (lf 1459212463857246212) (lf 114852675792889672121417788) (lf 747675606824828942)) (node (lf 46731190542357) (lf 8707854109071898132620) (lf 3293511) (lf 909809593067388950)) (node (lf 1319057) (lf 5973401625) (lf 927848738104918074) (lf 966706)) (node (lf 65424633258023) (lf 1117024664621220008) (lf 666607519560531976) (lf 1071972167954841682))) (node (node (lf 109961364504713) (lf 40136939708425) (lf 3195139) (lf 6124994653782087483412)) (node (lf 10256632915856673923078) (lf 5436465229) (lf 3195245) (lf 10335174682)) (node (lf 57727112241161) (lf 121510733439179) (lf 6420151563962208682000) (lf 137452510462026)) (node (lf 12416622745) (lf 1135039063399170220) (lf 882780298319118344) (lf 12416622745))) (node (node (lf 1155085) (lf 8560262142083443769540) (lf 3244301) (lf 909808493555761172)) (node (lf 7969822190145161576596) (lf 963886882651390098) (lf 3391869) (lf 8707908122574102265882)) (node (lf 15906349229) (lf 14832853205) (lf 9298077833243826683932) (lf 1126007667169984562)) (node (lf 16980091053) (lf 9445818463007429755056) (lf 666609714020384780) (lf 16980091053))) (node (node (lf 927828394321764490) (lf 42336231399437) (lf 3309863) (lf 6125012669280108625942)) (node (lf 8117414157133615890572) (lf 14564368533) (lf 900827138327379996) (lf 1125991174495420454)) (node (lf 16174686381) (lf 1810641) (lf 130852689133618) (lf 1126027458379579442)) (node (lf 1564857) (lf 7986667575) (lf 882782497342373900) (lf 1564857))))))
set_option maxRecDepth 524288 in
private def p12771 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x101a0efc1df076e109a19cc33901bd20761a38277000e0b8240cc36106ce0b820e9c1d310591fce0e9881c8a8f074c2a347e983a61fa23f8c1d31031071e0e981c68fd7074c3f9457b83a61faa137c1d304dd0e1e0e98386841b074c106455b804e08b22a2c38f0fe20ec2235c7d5017d113e2ad80b90a89082e044803e82130c2c0d1844e80b30164084420981ea02540594207854e009c3e9848084070e9c0b841d38416082410382030af60f9423540f383a6018603080f290b3051c0214857828e049242ac2150711214e0b38025025d031e063810c90a3136421e484f828e04da426c23d0436212e26f822c81f303e407e81d9016121260ee8164908f0d2c422c09d05c1210e24d822c908305e4048483f854a09a241ec27d043e09ac41dc2e506760b82409c15104a6208c092823502fe204a41cc09b0d4d20de17282de8aa300742a8483585ca0b72419c34b013a0b8a418c38d0fe305543f84055842a015215cc215057120be0868082905b075c0bb820c90570074402482985a20f7a140c28104fa17fa413c17f07b5200e0a4813689a7006440184d2829f053c412c191024d208e0a882530735208612e84b28a8f0c4c2a38237059608dc1718251103120162218817094e12d20f9c41503e610aa0d7c2dd060612cc11d8804835b06bc0ff81ac903f0bdc259481d849a094440c82e105e60e1a40dc803043d0bd604b82f505c112d611d84b490330d041c348179006086a40ac01d00221112409c2cd07b5131e1d384c690230f3c1c747c980ea08dc151823b0f9209a2407c24b0965203612282349017092411a480985920892403c0210b4108ae152822a900b00b4117480389220012400c33b04d51ffe120822e8fe304f409247ed828e048a3e3c027054e1f1c13447e98fce051c0ca8137027207bc10647b381821f5422241c7838e1eca3dfc191028a049a3d9c1c904191e8619c80b08ef30a5411445518022112a26dc02b045d12d625a823489a709f417387be899f007422544cd82d604da211c423082d131e107838889830e9c1088388896f084424344b5854609a2258c0590132003221fc43f0f6a08ba244c027091112be140826889130a9c1184435886a1fb2039c0730aa1107e217841e880710c42014087822e021a06bc11501ad034e08a80d281ab045406a441d885e107220dc42f08351136244844c88db1224236445d8912117222dc4af08b50fb626983ec88cf131c233448f899e130222fc4cf08bd122e26d84b688af136c22b43ed899a0fb21bdc4b506f510f6258837a83fb122c0fe4005887a0012226c44d000910fe21f80048877083c3dc41078222041a0bec11f02f910e608f87f0886f04743d94275842a1fa211cc11b0471088616782208123047c04840fb823603ea112c20f0449023e08f808e81f3046c07c40f7823603da07ec11b01f904661098274821b046408643dd88760f721edc43b07b50f6621d83d887af10ec1eb4229841e08a216fc21505bd0b7610a82dc8447083c1114237842208da11ac21104690b8610a82e085c708541714279842609e2071c11d01c5037e08e80de84e7084c1394277842609da215c4350855101e21c840682170464085410f8232043a213c437084d12360fe848f09190426084807e8eef0ad403a43e780a60224037417182e20f9c3c483eb0f410f9e1f383e90eed05c61f183e507c21de20b7c16f040205c2227c02d089d1116222800489c313841164131827e04c23fec47d09251fee0998449800a112423f47f98462126e002849b09b610fa262c4db09891fde151826c8feb08f410d417d82fa023a3f9c2cf06c20e1a3f8c2d5011d03fe08d80fe8fdf05f40b2441f83a6107a3f6c1f908551fae19482cb070d0f361d083cc8fb7085404b87da8f670cb406f444f889e04c202ac09d00a91396108824b0449132e108809b0f6511ce23984838996120a243c09900ab0154006447189a611c223bc4e5090d03ce23b80f28fd3025c16f447989ca11e23f3c147024d1f9606c80930199118e032800c88a7114c23147e3845e138610e84df8922126226cc4e109bd11d622984748903013c134447b88f6115626c8454889f1204227822e8f7b08543de4547862601d215cc09d00b2003211cc36501da03f203ac211047101ce03a80730a8d09be10782cb0fc60ae41c3826f065e08a2110c22106ce0a721efc43b07bd1f8e1af8361045115462a580710aa10ae616582b9070d12ce10782268573091c15c447786f611dc27084b087530ea41c4445188a212cc1bd47e184de0d3a3efc3a30779037608e80dc8aef0e8c1c4446b8aee15d4106444788d6111c24e822e8fbb085417b82e081c304740704461899e11823edc2fb05c1110624d8441094a09a23ecc3a7071108ce1088232895b139425644bd89b212f23ebc19702511f56263846a893f12bc24f444388860012225c0050893112c22447d38f8a08b2227c44f09411f4618980ce894f133c25347cf84260a341144063809203c400a80628f9b00940b38132814b03c400a80a4890b131c24247cb84d6001425384cf08851f263e0821a895312bc25447c784621f163da84a48f8709ac10f87c18946124626c84908f7f006410f47bd85ee08a23ddc029034604c23dcc05300191ede13e821e8f6b136c24d47b386260b8a23ec4db08f9) (q (ReplayFast.packedGroup 6 0x10761e0801901360eb4003821707ca1ddc13e8051100a1074215801d0d62046e0a4811a8857046c0a481470ba9107620e868d0d62007c40985a6883b007401485ad10261c22205c6b700521c3a1fcc01d0d010fb620981ed08550f0e00e886082cb007444a411b824e04944328139026e06f40bb816503de046c0ab43b187ee0fcc195c1c106550c5e19583f485d31a0c0ce86bc84071c1c326409984060264005838907560b6e38f821b87c21c82101c09903a30fa41f2800b07120eac3aa409983a21c5c04c81d10405082e33483e10ccd080e04b864c83a302640e8876d07ca002c1c4820302e20e9c3cf42038eda09f41f28677012a080c02886dc84070f3c0cb87d7024e055409e83b1097e130c24584a9096a20420e8c3e50f2a0f9404b867481331fa444d827d0032002c1c482db03a20144025804f0bd2186c04c821b079e080a04cc099016a08ec1218237062e0cb410585c283a30b6c005838903a2080e101877483a309f400c83cf03a2086c11d8235054609a425284a30916131425e83c307620fe441841d184fa00641e7821b047608d41518269094a128c2628491097a0f0c3db83b1075e0ba40e8840b083a0fb427142db813a0b6c02886be85b7026c04e800b071209f400c880505b615fc1d3836d0d531aa41f086aa86db00a4011863701920db231bc6ff07c21bf22bfc6370afe1b6401485c90e861bea3c3c78507c21e1a16dc01904fa1f2416d838b079e086c11d8235054609a425184bd07620ebc0aa841910d60cac1f9489b8fd21c523fdc029033a1fea3f4c3e50fd21d1444cc3e5013a1b223f4c77707ca1fa404d87448fd3006413e8051100a0f9434b85790db200a42de86ed0e871efc3a1419b8336100a3a1c857109e05dc3f4421b8436124c24a848b091e1512319c3e50d2d169634a809b0e85164e2d280970b2501e60b380788c3718cc04e861a8db3090c00e881684ef09dc36c489780a21c5244ac24310c1224e028873891230f943a847af87d20f943d7467d87ca19f2445c3e50e151dde1f2873c8ee70e1c3f882f305b918be1f2862e8edb025c383c3e50cad1b5e1f287068c430f94310465987d21962362c3e50ce91a2e1f287328d03014440e42b185620e1a32fc6bf069b0f9436442b58d9a0f9436b41fd83fa010213bc0510d8905ae1a6827682770a0c023881a8193001c3bb816b02760ad406480828603008c1804649833a1f3201dc02b0482034409f803a85370df41c1829b076d0f663b680970cbd0f5e1ec83d703060604020463f8ee6025c33040998132027404d86808867027435f44318862026c049864888631a2c04b863e871b10cc218838c8f831f043fa47d38226045405044cd8c5613343a746d18fa609a2350c4ab107d19b6025881a8c030fac44540998d42026436845e98bd20274300460b809211322f2c5e5002e005433645e58c1600642f243df82fe0f7a061c30b0342030a447c34d04f122361f285bc91170f943a2482d847e20b231cc0210c71222642588878e8a22161f287169107008440b47f985561fe2440c1470999048e0a6818f024521b6026884290970fac41cc3e30e3d20b6425885a8c7300ac2d1463790721dd2236c22d08da204231ac3e50c710db631b83e10c6907960f28040860f0dfc15b40dd81ba00f20fac307005608c2086c1f502190cde173823d0032087426f830709b5037606e80df066e0102037c06b00de0db407d461980a2186207ac0f5015d207613e88048f8f094c0214483837e0cb4070428f87060c620f3c1e704190a1e143828e88ef125c10e416382c6056c106447586be0d9c13b446f80a21132187c30f05bd0e161a3841f070a09e2229c253046d0a3e147838682eb045c0ba40c38056030a043c1b1010d0dce02787c6837306e41b941e386de078a1c0c2590701107e1d5882c88030eac40e437b86ba107a064c1f101910ce608e886c844f083c11341c5838a0ce20efc36b03bd0c7e0098243043907f6006803f012a02640f2c1c301bd0696185822e825b0584092408783ca0c7c05d8401025a03540d2847708dd00c601882c7010e0dea0bac175005e06d40fe8483028103c61d0838881af0544092408788ea114c06b80f1010d21fe1d58388888321ec01684a1045908ae15284b3045208ec13d84410455108e1b0842290fb0ccc071436586ca03f2064c0c902190c06026844c85fb0bf4180838690f700b422642cb846e0b2c03a48798746108420b486386c20a7a42dc01310c50e16164881905c6216c170438185d612ca08fc1490735046e1c283810536047c08d806c90ef11540024875837604e20dec1bd036e04e2439c161025121c61298234879300f402182d502f90dce0db8126859b084410983c9059a0ada0f1c37506e614240fc8538820f01c40f1810690df0cbc193823682b3057c0ac820c82af055c0ae820c874b0e941c4486d828e200c093885706c704e40f781b703a50cc61b18426844f0cd4198822681ff0db407f486b825206f4092486985a60f7209dc16b0275219e1b3838690cb04940eb812685770b2415d4863847e086a430c0d10075217e19487ea90bb0aa4136449f82920e7208ec11f023a051c01e446d893e12ea1ebc2d307ad030e061823108da128242dc327070d20b61a38276876f014c04483e700da077407d432b8656) (ReplayFast.packedGroup 6 0xf6600c801307b1161e10a87d88b07161c00c80170026160a2c3c5870b36003c2f04587802a00442c3477f809e21721afc2e3058b0b7c165835f10de08320eac23f110506ce3ec83da81a706cc05d80d2836f07540db4061858a0182079c42f057e03ca3bac2c90419015e02b8384861f09041e142ef85de0c3a3b9c28310b50b56154827f0901036606c8043007a0b5412f4771860620dc10e476d84fa081a3abc2a504fa21323a1c3e907ca1e3a07cc2fb108d02be07c80ae8e130d1c170466d85e208a21bdc0170cd909d617d82748227044c1ae885106f50e5e0c0839710d11bf6202820c8deb0d9c37a46f780a60f9c0ee806c83df07540f48140837b07bc0de40c183460c2c06046f5859e083236ec5bf047a170236cc24104861d5a36bc2d504191b1617d82de819b033408746bd87d616ba35ac37d080d1ac639c827f0e4d02c604b82f90ab502b600380d9015a019c0ee80b084df0d7c17582b1041a09bc40440e38196033c19980e28127024c06c80ca8d570b2412ac25504491a8e17b855a8c3708542bb44638422035c0a880a708c6094e12980408ab70b7c2ad861a837b156c0de43278ab60c9a0dbc55b036d18f62ad863c8afb156c2be43638ab60d8a34fc55b0ee50ac62ad82b0870b156c1c242878ab60a1a0b1c55b02c50bf62ad82fc82af156c0ab41598ab605620e9c55b03a515ee2ad87f28a8f156c2a3449b8ab61fc20e3c55b038d11ce2ad87ea870f156c2bd426f8ab609ba106c55b070d05062ad820c805f06c405d802f01a611cc0a0439f87de0e7a0ddc0270935038e0dd80e28497092c18982368d1b110c25387f68d030a9c240457984f6206a19ec33d0f9500c61928030895f012c257403990ee00e2150c2f7054115d612484b28ab715d41f285788937126c2ad4441844a08ec2204231855608c233dc227080d19e613f87c288f7037c196c32d06660b7a16bc12107ed03360f880cd021503b602b800c816302c407b40eb81da03ac006408f85ae023a1b4c09d05bd05ee0bd884883cf0bcc1704109827e090408441b7836e079a0b2c131027e11ec0b240b1815a02c41b480fc8cef0df418c467585ae0f72339c36901f5023e0c1808e8ce30fdc1f983350382101a051c0d10022028a333c2f705bd1986090839a8c37186c259464b8f420fd2322c04b04fe09aa321c1f1035518fe1f286ec8c7b217c144857b04f1186e114885f05c10c9e2598225064e219a30cc28d0449183e39481670dc9182e0b3871c8bd3065c093403b802200ea1e1c0110785175e1d3878684ef224c13b438587560e122eac04f0c3105ae02e816a8b0301742c04031822e00c22e2c0e10161167e10887b888271084209431f8ffa0c7a169c2d3104d1676109887e8b330844006459782a2049a2cac2b300e9164e21087de82d70eac0b545818756223a2bfc149027115f60938129028a055a2b9c111022a02fa218c4310c0915c600b860a88ef21ec23b43b786fe0eda0b2c01902c9151622487cc87db10841f6887888a710841fb40c5803a034406040a7814e114c0a880c50f8d04c600f8130899f052409244c58026133a218c13d025910ae34683e50d0d102e1ce871687f31b5c37a43c79112026c3478889013618ca1cec60110710ba60d082e886db0eac13c411d823a1d0a064c3cf0a8902664258098814f054412980a701921f1a0e8c33d04d5029e0a88127014e1f1a08dc3e50ba5026604c8886819307141ce409981320744005887f012e196404b800b10fe082a04cc42b03a2025c04d8099075a032432185730c8a09f402883630862046c2c983c71025046e009801f100903260e88097075a0fe4064801302360db41e3809707b316641f2859e878f002c1e3838886db204c2ce411b83a2026431f809706d903261fc81d1012e027404c83ad000e085c064840b0236131436283d8898b025c005827d00a2201400e802907120f1c2ca440b875a19cc409827d00a220ac2ce40c98ce219e413e8051100a008c014860f0192192a1fcc1d1012e02641d683c10816004c1fc8661102616621fcc40b00260f040e88097075a0fe4409859688170f040e8809701320eb420583d90cc2204c13e805110561662205c3c103a2025c1d683f90eee09f40288805003a00a4409857106c616521fcc1d1012e02641b6c3e50cf507461b681d100160ea20e8c00b06da074443f8787001621fc1d3c3e507d21ec21b6c42b03a2006404d8099075a002c003821708160db434f86a70d46046c13e80510d0e201400f8389078e168a1b6c40b03a2006404e809900160e2426283f9074e225c38f836d07c220743b843f9875a204c2e483f90edd131600583890efa13141d383e10efd102e0e8809b0016102c1f283e907121ad41d386b6878f21c41e38822898b02743d4879704fa01444028023005218f406487088817074400c809b0132002c1f283e9071213142be83a70f3a160413e805106c6102c402457d875a204c3cd83f90bad13163d484c10f550d8e4018149024e0d8c092441d87ca1d2a0e8c41d001621fc0e882da897f0f9425ac3e90ea9107620e842b813a226435f441d813210720dec1bd03a510761e0801901360eb40038217083a1c5413e8051100a10ac35188130b46007c08d86868857001c00e80290856204c08d85aa88571bdc2be87430b89))) (q (ReplayFast.packedGroup 6 0x1f740e0835080eb06d403a418f8486007c40b417383da08da047c31303d501f60a8887108c6208c129807d011d048e00c8476815b1f9404981f10356063c056812281830b943f1409f81a2030203ac1830f7a05cc04f8074836b0c3417b81c1036a08320f9c0250a8907be18f813083d7026c0f541ed83ae08d20f5c2c50995056e0ad86ce83d30d040f341b184b606c20f2c23b103d078e1ff83fd07f615b201fc1e5007d078624783ae83b70fa43d541d7861a0ac20eac3e90d6d03361f48698815f0bec05740cb819a032a0e9c24f0419074604d83130466091415782de839f026c3e841cb87ea072c1f941cd83be109c0ed81288397076c213418385ee0b720bcc829030605e20e4c2cf04bd071e126809180b6041c1068273050e206404e8090838b016c0408061046904e60d0813883830ec41b587bc836f0bc43bc4139818a04e41e141b5848a088c164880c8363095c106419f8492207a0cec3590f7a18f440f4091810202444208201105d046602d811883030bdc0044177895605da0a2c2cb028a08da0bcc82907be0814037414584a208320a1c143028a02ec2be40d981121bda03dc04f089500c6013804f0061010e021803d00f605e421c405d80ba02741c240b9817203620bfc443089a129c0bbc497107903b610980ec8067001c3e7861908ea00ca0b9c247061a08da0b1c1730052058a0b9c1730c22007c2c54173804a008c0b94175838621d20b9c01b0b41058e011801d0b19056e1f286da82b30f94370412187ca1caa08bc0150889044e1f286d480ef067403b41118c1e1892083c33f041903fe1728008818f07c406340f782ee05e403740d385fe192a017c0d3005d03ce00981d481df008441640c180520302073c6d90db90356016882c81a702d417440cf80a2074205ec0210ffd02e604b82ee816f026c2a3409f86c21dd2043c32f0de901fe14b816110e60494114822507e20efc1de83a1072d01de0d0870080e718bc311407185560a9c3cc406186521b5a01ac1830ce900ce197820c80630a9c421402f8cfe067c341400b809e1c52004c3a30712114c03b81d708420fcc0e083a30426083c10a80ef001200bc005817f02b60ee4203837d07060a72005c1c1028207b40058412805f0e8c20b800b8d6a0d3a004c45300ee075c21083f3038204840bf814103c20e4c1ca83d3076a10141c5800901de0854005821107460eb42048197025a03dc019841503e60b3407f8315086a020c067808f038a00d403f802f09ea148c28f851b09fa1474192842f057e044a017c02f09e213bc27384eb09d202f404f8640805f0d4c018842f03f60de429a850f0a32140c27d809f005d00c608b807109b2106c29585130a1e1464281852f09f60c740b981b1039a00c4030407180e601c40e7852a80ff078c1b8850680e701c4286817509ed01c608b831d058d00d61a985090a5a14dc299853109e614a4290850102220dd4073832101e500ce03b8121076a1084077845303ae065c1f98395025a03dc1a981c102fe05041c983d3080a085410983ad081207b40f581b703d2104c1a782150016084410981c1060e0c5403f80cf011e0714019841b09ba138c23c8471006a1424288851709e614e427c8377016e041a01ac0350a4e13fc28a84f70636034a01ac31d0172184c0398071006a06d406a40338a5614ec289850f0a3214dc27d8033010d0486210845307e6070403b820f04260e8c1dc82d702b204b41cd82cf053a0d8421181ed082503be229807703ae10841f981c1074606041dc81c702c6048407740ff83ee074a077c00b001217a40ac812d01fe07b40fc80ee82c7083c10983a30842105420981c906c2058c14e41c788420e8c1f98453038201dc0eb818107720e0c167835c83030e8c210817f038e050420b841508520d140c0838307aa101a0c0c6fd07b902ee0ca814080ff0024041807f02f207ba03bc593074610841dd82d107e601dc1e9840508d20fb203bc57708420fcc22981c1024a08542c983a308420eec1688181032a0f740a08429082a104c0e380ba80e701cc2a0853d00ee14fa05dc2d1039602ec23281e9079902ee1b087e0817302e405e80bb0a9615242a1836f0a9902e622784db06e202e41aa85530aaa155c21682c10225136e2b385650ad20dbe1b782c1085e044a234c361041911961ee820103950cce12d84b3066600fa21ec49b05b91036010823f054a210a1e2c197016505960ce816486bb19842034261866a09820dec24903790d6e20683c4821b107c1d5834704f609e4151884c810301fc086808086b3001c35143558ab202f42a742c7858e10f21a9c35306b20d541ab855e86b30d4c2ae835d0add0d4e1a9835906b61582019c033006a139a038c50509da01c428540d3813e034a193c7f509be0c9a209c3a308250c9e11e84da834b00ac0d2431780b60e12157c2f104190a4e0b082930b2508be1f285ae8277005c09d4119855e04620dec237046a1aac19341158ee208ba01bc115022e00443e9803708ae119209cc45508d104de09c8127026e06f4092423983ba08e208dc11b000e0f6400986bd062d170e00387d7032e0bec03380b2862f0d8c2e983170b85174e1f285d3062f065c3df82fb062e1b1208dc0130f0e1e542e1801302351e5600986bc8f0f08541ec85e1812e00322cdc88d0b5d) (q (ReplayFast.packedGroup 6 0x394007809703d6167c1af8173061a08341278055015d025600e822e811b0484388407787ca1c4202ac17501c1003e00782db097e003e2ce800f0499006e0ba8436801f003c2c3801b04ca081200dc01b004a015403b80190c9901de3888055804a006c02a80770032005c13c40778036009402a83e50c1200543354055804a0154059801a80ab003c260800f012a047402a8077015a006c088805500060004189809b0996036c19d849b049e02341198041054604f413684a508fa04bc1654077816a04740d6816f0222042c03b8634804b033401287d680ef044c03b81030ac502b61f286ac812b02543888121012b006c04a80130b5d0256009888c81270f642df80110cb5008e1ec85b10022193a007c01b001e02dc04a8023023a084404d800d0626006400b8093096e02b410580b380321c1a049c5dd023a0c4c04981670fc90256011801b001e0c4c13a83d8804b025c0598598801f006c04a800f004a0404065875f003203343344101901e139414882ae81970f8438f4025801e025400d81fb004a0f8430380170ebd00963ae80170c09003e04a801b04ca032c2e6800f0022004c30386690ebe025c17c80250aea06aa065c19f012a006c1f0875d0026172a04ac01b012a0fa406583e503f61e3c00c8659019b025c2e1859881970fa400d83e503f6183400b878e8167025c17d87db032e08e4059409580360fa40cf809500261d0a04ac3e50bb101ee03d85cf002e162203dc00f0026182203cc585002e16c2012c2f904120254241836880471d0c166401b8036188c317801b8046186c080801b04ca032c102807b009e00942268163095601e407186b304fa1ab203dc1010036013c012807b08fe058c32481330eb9032e0808023009e006c0128265040a05ec06683130136132c41982df04ea07a419d80cb05da0834127868d046503360278025019905ee080801b034600941f281d08203130401140cd87ca1a6c17f86a480f30094027844308c207cc03c81990202073a011c0cd0046006c265833b009e009422684ab0efe175a05bc09b06260b8c05b855a819b033425f86a882cf06e432140cd8036008c066804f004a11340bd81a30f0a1e240b3818e82f7013c00d81f30bad04ce0278025089a12ac03d847f02f604cc0d1878505aa10c4429417b804a013c17f821703a2068c3c14133804a182c09940cd816a013c066801a81e3049c0bd81288047008c078819f0e2103c60cf8742804703c410d8217009e006c01283c1004503c600d8025009e084407882ff112101e60278025055201e2125c72b05fe1d42102c25f00e9033606683a702ce1fea0e8c04f03e61e0417f875a828b0df41868144831f0aa425584c906b61dfa0bbc04b009e176a05bc26f05d6074200dc01b05ea02dc0bb86230c5e05de03a818f040a013c047811d057605da102c2110aee1c6a0c7c075011e063c08e82e9009e0bfc090418f842215dc448417785fe1c42011c21100460bfc3ae41638f1a0bfc3d640d387ca1e92011c78501e21e0a00dc17705ae0814011801b0496058c0c780d305970f94380424b8496023c165424b8036008c02783e5085616b4189809b099620cc16f833b01b60b9434f86790f8617ac13e82930e15081616b804f089a12ac18a824b0de213043de82050df5092e16b8315009e113425584c107ca1c04125870c862b0b5c371804f05fe113425584c107ca1c3438580e305aa09ec2f581610b25092e3de820584f6038a0c7c3130136092c41980b10195058e0b181fb0d1105de310861e81a71bc412585aa816f0d8c05b40a7832e053c17d80d30b8901f6053807c819f09fc067407d842201f400640b785ea06f405b861b031e197c342861b037a014437586e502ee18720c7c84705ca1bac37286850c3a09f4011804f103503de009818e81eb081407b4095812a03d2142c28504510abe17582ae839b0dac0e641f980a207e2188c21501e10a26144866c860f09fc1bd43018026103216bc30105ae1bfa180c3e90c6d0bfe04c817e82ef0c0404c817685d3008c17442f585ea1d541f2872085eb0f841f4871e85e31a5c1f2868e85df1d341f0874a85d30f942d3801b0c2d0b5e1f2870e83cf02741a181e6859b1d741f0875e8597187c011868685770aec2c880230b450aee00d801d0c29097e40582bb0f7901b6114867300d907260e483b704bd0b2604b8202858f1d8c04d869c858b1c8c04c8738849b1cf41f2824c858301242f842bf8eee1c52004c3a300121084172857907710ac60f4857b02e50a8614e817f0bed0a7622684ab04fe191441d881a852f011c2f8428d85ee211a143c0090e5d09e61f285e284430e8c004842104420ee2087c27b100206ba071c2a90901032e18982df0196038c43e81ff021d094e1f2861684a311243dd424d8b3a1c52049c3130125030e08180c2849300243a041ed889a07b2123c27f05ce0dea11bc3470756001c20f8279046e0a2416e8387096509162f683e50bf5090e1a3819c846f0a141b3828b0541046607f881a80d301a404040db8622036c0654033851a046401942258f260f943b4419d833a060a111c09b087507ee17b880e83f3012c2f341f7805a00842d441f1847609ec368419f833e01d20f6c4ab0c8907ae1a082f4834b08f40d241c184820a9423641b590f61a820d5c2f70cce) (ReplayFast.packedGroup 6 0x117444b8433000500560448333002a02241998053041e07f412b81b105fa1de200ac06d05220a54106400f80aa1c4c02a871500aa02440338015001e006c01685ed009609fc08c82f481230054388401b80aa006a014c2e50431006e00d8015005a00a43ac82470c0500a600a802d0bda012c269871080371c6c00a85ed0096019c0078281036a1c7400a82810bda012c0168067001e006c35f833d0e2e161c390401b80ce005400785ed009621ec255810f005a1c5c04e82b902fe18c200ac01500aa1c5200ac01507c6015438f401580aa03842f680150096006c3b387630d461ef40c0809d013609ec3b586cd00520cf200dc5ed002a012c00d80910e2d030625584a1018103c60a6882481c3015441c80550e2e0eb435187bd05ee026c07884b2814b085405240df912e1afa052c09b0f71018603087b8803f004400f88770075021e1c180de80ef084c1d2406f868e0382031c05302ae01bc0a0400f801e177c00c85fe80ab01541f2806700c6080c00a85fa80c70f9400d82f500c6180408b80f301221cca031c3e50bf6006c1f282f50c021ccc01680670226018c02e874b0d9203f4395406380ba035c2cb86c90cae05540c48049010e110c233845f014a01dc031411381e60f942c3873d0ea606d413f872a81231ef417b84b310f6096c239809081e7038415c808a81330024079401b8226026438882f5003603cc205411380aa044a091c23b0191044e08982f501e6180208bc2370d4503ce0c080f282270f9404c872a81ff0a940da827b088103ce17b86a30f7a12cc04d823701e30b3c431829f0cee060a077c32906a2060a04cc09901de01541f287330133166c04c824481ab0fa41f2860c8133026403383d905ea004c06a80e101aa08fc016821701e203cc32882830d6203fc09140d5847e00b41a380a9000e107c06a836c81fb0434003811281e309fc226843f0956125c181864504320cec41a409980ce05c41ce809907b21cd42f986530b6a012c11f80f08133019c0b8839d07b217cc32985b5013208fc360804901e300b4091881705ca0a0c12440eb847a03f2033c067022e03c407540f9824a21943f7803c81e303e40cb87db02ba21cc19840eb842a1f6c0a280eb01e1057617d819707ed0356151827b01a903c63eb87db028a03c40af836481e3065c0788144805300b4014869c822f019c0b840fd847e16da07cc19302ba04a2033c88903d603e43eb814503ba03f40338116828b025c17d83c48227005c089413f8e460a94394413382ae0492098c02d054a04be11687c504cd038607081f902b5022e0bb82970c4d004e009808a822f08542f0411585a205e2089c5710005041e04782f7033a0a14144810703960cd440f40b7804e08c2001c497094202da000c00300020bdc3de81f10965043e15384ae814f06c42594047808e029a085c4c70e7501de13d80768203084c1d440ef8e2603bc00d40fb84fa20fa07bc0090e2503be44480ad80121a2a045c23f004202b2037c08b00dd039615284ae81c3014416040db803a0344235881481b3022406e40c5888e0312019c317075600cc11b40cd805611ba065c13f0381030617b810f0f7902de11e8114816b0a4412a40b384fa03ba054c2e301520b82057c215096102b6419884701530c0c060407d804e01f2053c0270ff102662c0816b054609ec077406d80a6022406c806c812b0eac1214091894206ba047c28b0f79021e024811680fb0aac43640798042090421f407785ca1002035c01703d90186003808902c221cc1f3806b0532076405480fa803720e400d405587d6006a021c84b0037002444287450013023c004400f802e005432d40098012006c16d81bd0c36003c38d80550e21006e00483e500360754007861b037a1acc02a86ac80370f9400d8009008600a425a873d001e084430d81bd0ea21cac04c807d0f7201842fd804b054101d604b80a680c3003c011801300c1010e0078145056608d443881c68013010c004858705b5016e00b829c808700242c384be801301d4004402587ca1c3200dc01b0c7d002602d868f00b6002403c871f03460b6c3888719108e01dc17281ef0b5d002603c805b0e3e068c35f87110e32010c38a8897004a16bc004821a804b04c4262847e801300a4012864d0032094417f813d0e362094004803501b901e602d801b0dc5016e02d863280c3024403c405b80c2016a03bc09d03ce021a02dc0770087003c02d82b30b2a071419f82f3008609ca03bc777003601dc25f82110aee0f9437686c90e561d2c2de875100a209f407b4077803612fc108857700ee0f9437686c90e56195c01480510032092a03bc1eb00ee09d2048c0970b3d021e1af8077861a003c0e981728037006c03b80610d7d01de00d83e50d92018615c800e80ab0264158401b80aa006c178405581ca003c02d82b30b2a08d418681c506fe0cfc048827310e2021c021c36b0761006e0cf82f5042201542bb801b023a0b14011805100ee16f400e824a8037003c10887b900aa0d7c00d80430b060c0c2bb80af00c216f439e801d00a2092a030c211001e1ee41af801b00860394007835f04221ee42bb81e903ae05cc0308081008a025405640af8b62193c39587110e46007406881a100a21eca021c84f028e010c006407780ee02641f2871a815b0f94150871480ab)))) (q (q (ReplayFast.packedGroup 6 0xb82019c00705c50036003800c805f00ac0214011801202e2003c84b0016221c0168007005e00cc01c8011003b0d8c20e4011802204744464011878e00ac120804301a204dc09e830f003a116422d8455009a014423387d5090a12ec24c8391071e0e3405e822d05860c240088305031606340c28403017e15cc26884d7020a12b424683d10559004600883c701a200dc05180a106ae03a41918451030e13540cd4039910e226400340338592221a017c63f000f221c01686e3110e025c003864d003200043884007910e000400383c7005611342508363078e1c6438881a50e3d001e1b18719078e00ac443809d000e0b6c388810d01bd00b605680f6804b1f0441f401d803a0f0c0088876801f047c13083988003002417b80010812003c3de802d001612cc1948024805b0fa4000400f8002102417b81830452014c0074025805a1b8a007c667013a000417b8229030610241b0835080031a8c007800105ee002425987bd004a00b616783630f7e098c42b81df00c1009617b84b3013a0094000837d01dd0096007800105ee023c08387bd04e20b740e683630761003e00586ef0003002c00082f70966095c12d843d0d46026c0048318800307940008073012a0bdc42380b1001200940ad800f0d46026c01682ab0e7a1a440618714805b01343b086af0f22174433781a10206036a012c7bd04f6000403982f7001200b41b1802501c6081c25284a3091612f414380c90e5900b600080730f7a09ec004820700b100960398009098e081c112400f812a042a000c18105ee211c1ac80b1001200cc04c86a304461ef4259827b059e08ec01d81ff0002131c1b1816904c619c433d832908320adc16e808301020cec20780c7010a04d409e800f005e18e40168719004a171c3318277002200e2016c76f0b921df433286d30d4e1e140288011005900be01980990d461ef413d82f7096608ec00084c706c600240588847059e00ec338835902d20adc04180c7026a04f420c818107ca1d4c3a58751004b20441e781e10971003e17b884700120ad417b818101620024017800f004a078c3c8402f85ee02c400482d90cba1da43b382c70b82225c3b285510095009600787910ba219bc09c86ae801f014413584a9050e1cb402587308003026410782f709661ef416782230066211c058800907f200043ec8259087a0c0c37384b30476003c028822b004a1bea007c00f0d7219fc0178647018a16a2000c03307f2083c0c082f7013212cc3de82cf001202c4423803b040206cc0ff823b04f6088c1ac82630ce2019c0a98329083205b4214812505ba0f2c0aa833b0546099c25284a309561ed425e8063000201540fb822c80c70ecc381403b896600ec1318671044e10941fa819100c5019e10081ff059e054c09282b700d1016638283e50de50156028844d019a201a029c271020d012e26184bb045212cc13d812280870c2c0d080c4807f012c035402d861601e2011c1bf0386049a00dc7bf028604ca00ac0dd0792021c0be40138e9208f4394400f83ee1aea005c00b042621fc17a400b8016019c101400b8086002c3bb87150017003c17a800b002a00b4009807f07461084096816105260eec0a883970aee0f94399872b0ea616f415b82a5047e1492009c00b0d16003c00a802d0036053c005801302a2008c01f804f0c02019c029862e80470064090401385ea00b400d800b00ce008c01f80510c020f9439585bd00261b2201fc87b07ca2244255872b01f61d4a00dc00f05ea00b400a800b016a006c345803f0c020bdc1468381093606bc250887b00a20d3201fc0110b761af415280010b6900ee0a78157026604a40a580ba805b0bd400585870c010056005868b0016180400a800b001e0bd4033801f0c3600ec01f82bd005a1c943a387490c52006402a402d805a016400c823d006218b43ab862a80b304ac0b7872702221ca409f83cf07ae15aa01dc61b00761c943a385b700da1d2201dc0670046186c016803b00b2029404d80eb0152000c1a585d510f500ee02c803b04fa16e40b28692807700b43fa884d09260a9422b85bb00761a5202cc02d0e4e16c40658728803f161c17a4015801e002c00a860105ee06dc0534015801e002c17a860100ce01fc01682d90d461ef417b8359051a026c13d82910966045411d8263044e0ca41f983f5030610942078191067604c409782a3054e00542dd87490d8e1694028801e802b019c1e580f5028205b431482530b1e175400f400b8e26003c17a801500b21c4400c808901ae058438d827d081605440a780670b0e014c38e8623001606d2044c00f05ea005402c8711081616bc2c3871d0602225c00986be80b301fc26380b50036083c2d7871d00220a9407f8897009e1afc31184b10d1e0a3438b81f5093a1f5404f871e8037035c0a8859710420974413839e802b1c4c00a802d001e019c00d87190e22006411e80310c4600fc044871705ce0cdc10e84e10d1e125c151805901be21ea00dc01500ce024c00d87190c46039c018401b802a003c38c85af0e22102c052801b0d1d005600a862300160a9c20580c1000221ea00ac00f00ce005400787190b5e1c7c2058109014a1a3a036c2a50165018633d83f280ab09f402781b480a7029406c403f842a029415c808900c20a6c0e4803e80370064016803b003e) (q (ReplayFast.packedGroup 5 0x1ca003c003000e08f43618013004e1cda009c007002e0a0c01282e5043e1254253821701ca007c0094007802e0a0c01282e5043e12542538003000e191434080e5067600cc181801f0e9218b41938695015e1b1a013c05d05dd001e0018017042a00840038027005601cc01a84b105ea01540ad4021806e0f84010802902b500de36483490e790096012803710aa104417a4029868e1b2a012c00300720fcc1fb832b00460bd442386be80430d2c014401d805e01e2001c01d0016000c371401d800600bc38d801d00420154029807305ca009c09d402185060d8c0018049002e1c6438a8067054a007c38e401d85b6000e17a800b0092005c0108003003a008c3744021805e2244013807300aa002c024801705061ddc0138073004218fc446836311020f943a580250ea500d6002868e805f186c17a40238016008a014c3490e7d008e1b1863e802b015417a400587ca01fc00280150292049c09684cf07d21d540a480090b0e01b41f784050069005610a8005008601cc1f4807f015a001401180150c6600ac000802900a21d52014c029089a01843cb80030f1500a6027873c802b0f9403f811b00021caa002c00500fe0fa41f28015000201ea00ac147000200542f485e4800b00140008120800b00ec017807f007a00a401f8339029218cc056802b000a124403f80450b661dcc39c40458886129c13f883f0d020164266403f807a02b4319802b0076000c017805b0e6d00a601e803b005e00a41f280ad0c6600ac0018443094e1e5c13f883f0f52161c0ed402980fe02b401e8633005600ec01783390c360f943aa83110e7a110c2538005092209fc01f883f019e0cec2dd86c7108a08fc014403d807600bc319807f015a00ac1f28003000a12443a5833900ee16f43b9875080770114079803b097d00be01e8045005e01a42f7402f807a00bc2fa8633015a00ac11e83e9000e17f41a5806e805f01fc05686330672161400080750bde177411f802f0bf500f606a807f015a18cc01580010bde000c2fa83390b0e16742c285f9060217c2001c44d0005008e0a38215001a00243f3885700ca00f4011804d009602ac01ac319007100562c381470672215c07885e9002a013406e805510b203e401a822080ff002c31f407991161be2030c2a7009e1284255848900c209b2036c49f05a60e62035c1a703520502034c20f0019019e3e0826880c7009c027805880c30c0c19d8032800f001c0544003800e000a02dc00700b50166003817e80af001c0764055800e0c5a029c0070e1101460038056809b001c23d404b800e0cb2021c0070f7100ee00383848073001c16f4037800e) (ReplayFast.packedGroup 3 0x14069877a800b000c0178215047a004c2fb871b0e9e010c00280110c56121c018807d00ae056a008c005042e00bc08d8019028e004433e401380160072001c003000e00bc38d4003800e000c00b802f07d2004c11e8159000e00bc002801700be005402e80af00e6022c03881ba802b001c01787ae802700bc00a86df0f4e20cc1818012802b00bc01187a2802700140178047004618ec05786de800f005c141802505ca087c24a84a7000e1a04072801f000618b436380af0d2a00ac1834007800600840038025002e0a0c172821f09261ed4001801300461c52009c10100261b1c02e85d6802700cc18180b7002a))) (q (ReplayFast.packedGroup 2 0x16004819507de01ac14780388007000c0048713015a000e000808d0022000c00586e8800700440018005001a1cdc02882ee801b0854021862904fa1db40318373047603ac00c830310b2051c0068655007202ac02080650fd90046008800380060912008c057047a001410a8043057e1db40394005805e) (q (ReplayFast.packedGroup 1 0x8c00586e280030004003800100060524017800900360804267812700da00141ed800c800f000c0168023005e1c6c38880070bd900360a48339001d) (ReplayFast.packedGroup 0 0x444801f0016000400180230afe1b8a000c0010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12771 : (runProg 6 (evenMask 217) (s12771,get4 s12771 0) p12771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h66 h67 h82 h85 h89 h111 h114 h115 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s12771 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1645 96),Z3018,(R Z6985 u89 89)⟩,⟨(R Z349 u67 67),Z1934,Z3506,(R Z7296 u89 89)⟩,⟨Z724,(R u122 Z2179 122),Z4168,(R Z7595 u123 123)⟩,⟨(R u96 Z1245 96),(R u112 Z2480 112),(R Z6710 u123 123),(R Z7723 u89 89)⟩⟩,⟨⟨(R u1 Z92 1),Z1749,(R u122 Z3189 122),(R Z7105 u123 123)⟩,⟨(R Z480 u9 9),Z1976,Z3651,(R Z7346 u89 89)⟩,⟨(R u82 Z920 82),(R u48 Z2253 48),Z4532,(R (R (R Z7642 u21 21) u85 85) u89 89)⟩,⟨Z1376,(R u113 Z2708 113),Z6766,(R Z7832 u123 123)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1828,Z3320,(R (R Z7176 u21 21) u85 85)⟩,⟨(R Z536 u9 9),(R u48 Z2035 48),Z3813,(R (R Z7427 u21 21) u85 85)⟩,⟨(R Z1015 u18 18),Z2327,Z4743,(R (R Z7668 u21 21) u85 85)⟩,⟨(R u96 Z1452 96),Z2787,(R Z6830 u89 89),(R u96 Z1452 96)⟩⟩,⟨⟨Z262,Z1866,Z3385,(R Z7242 u89 89)⟩,⟨Z616,(R Z2134 u121 121),Z3875,(R Z7481 u123 123)⟩,⟨(R u82 Z1140 82),(R u112 Z2376 112),Z5176,(R Z7697 u89 89)⟩,⟨Z1572,(R u57 (R u49 Z2904 49) 57),Z6907,Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1654 96),Z3105,(R Z6999 u123 123)⟩,⟨Z380,Z1955,Z3613,Z7322⟩,⟨Z761,Z2207,Z4232,(R Z7621 u123 123)⟩,⟨Z1307,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),(R Z6729 u123 123),(R (R Z7732 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1763 u66 66) u114 114),Z3252,(R (R Z7112 u21 21) u85 85)⟩,⟨Z491,Z1993,Z3668,(R (R Z7351 u89 89) u123 123)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R u112 Z2273 112),Z4568,(R (R Z7648 u21 21) u85 85)⟩,⟨Z1403,(R u113 Z2719 113),Z6780,(R Z7838 u123 123)⟩⟩,⟨⟨(R u1 Z199 1),Z1847,Z3325,Z7220⟩,⟨Z557,(R u112 Z2058 112),Z3825,(R (R (R Z7432 u21 21) u85 85) u123 123)⟩,⟨(R u82 Z1019 82),Z2339,Z4927,(R (R Z7674 u21 21) u85 85)⟩,⟨Z1508,Z2821,(R Z6835 u89 89),Z1508⟩⟩,⟨⟨Z289,(R (R Z1894 u33 33) u53 53),Z3422,(R Z7247 u89 89)⟩,⟨Z626,Z2154,Z3980,(R (R Z7572 u21 21) u85 85)⟩,⟨Z1191,(R u112 Z2387 112),Z5256,(R Z7701 u89 89)⟩,⟨(R u96 Z1600 96),(R u57 (R u49 Z2911 49) 57),(R Z6935 u89 89),(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u113 (R u65 Z1701 65) 113),Z3139,Z7055⟩,⟨Z405,Z1963,Z3632,(R (R Z7335 u21 21) u85 85)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2224,Z4400,(R (R (R Z7633 u21 21) u85 85) u89 89)⟩,⟨(R u122 (R u82 Z1348 82) 122),(R (R Z2652 u50 50) u51 51),(R Z6737 u89 89),(R Z7774 u123 123)⟩⟩,⟨⟨Z159,(R (R Z1791 u33 33) u51 51),(R u48 (R u32 Z3283 32) 48),(R Z7118 u89 89)⟩,⟨(R Z509 u66 66),Z2010,Z3759,(R Z7386 u123 123)⟩,⟨(R (R Z960 u17 17) u51 51),(R u112 Z2280 112),Z4628,(R (R Z7656 u21 21) u85 85)⟩,⟨(R u32 Z1418 32),(R (R Z2757 u50 50) u53 53),(R (R Z6819 u21 21) u85 85),(R Z7851 u123 123)⟩⟩,⟨⟨(R u1 Z212 1),Z1852,Z3337,(R (R Z7230 u21 21) u85 85)⟩,⟨Z567,(R u112 Z2070 112),Z3858,(R Z7437 u89 89)⟩,⟨(R u82 Z1031 82),(R Z2345 u111 111),Z4971,(R (R (R Z7680 u21 21) u85 85) u123 123)⟩,⟨(R u32 Z1534 32),Z2847,Z6848,(R u32 Z1534 32)⟩⟩,⟨⟨Z308,Z1905,Z3434,Z7266⟩,⟨Z676,Z2167,Z4024,(R Z7578 u89 89)⟩,⟨(R Z1200 u85 85),(R u48 Z2408 48),Z5962,(R Z7711 u89 89)⟩,⟨(R u96 Z1604 96),(R u122 Z2991 122),(R (R Z6974 u21 21) u85 85),(R u96 Z1604 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1734 u33 33),Z3158,(R (R Z7070 u21 21) u85 85)⟩,⟨(R u65 Z443 65),Z1970,Z3642,(R (R Z7342 u21 21) u85 85)⟩,⟨(R u112 (R u96 Z813 96) 112),(R (R Z2240 u111 111) u123 123),Z4508,(R (R (R Z7637 u21 21) u85 85) u89 89)⟩,⟨Z1360,(R (R Z2676 u114 114) u115 115),(R Z6753 u89 89),Z7808⟩⟩,⟨⟨Z164,(R (R Z1817 u67 67) u115 115),(R u112 (R u96 Z3309 96) 112),(R Z7135 u123 123)⟩,⟨Z519,(R Z2025 u111 111),Z3795,(R Z7412 u89 89)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2287 112),Z4692,(R (R Z7662 u21 21) u85 85)⟩,⟨(R u96 Z1444 96),(R Z2781 u114 114),(R (R Z6824 u21 21) u85 85),(R u96 Z1444 96)⟩⟩,⟨⟨(R u65 Z231 65),Z1858,Z3355,(R (R Z7237 u21 21) u85 85)⟩,⟨Z593,Z2083,Z3866,Z7463⟩,⟨(R u82 Z1134 82),(R u48 Z2362 48),Z5001,(R Z7692 u89 89)⟩,⟨(R u96 Z1557 96),Z2888,(R Z6883 u123 123),(R u96 Z1557 96)⟩⟩,⟨⟨Z326,Z1923,Z3460,Z7279⟩,⟨Z719,Z2171,Z4100,(R Z7583 u89 89)⟩,⟨(R u96 Z1235 96),(R u48 Z2466 48),(R (R (R Z6486 u21 21) u85 85) u123 123),(R Z7717 u89 89)⟩,⟨(R u96 Z1608 96),(R u57 Z3000 57),(R (R Z6978 u21 21) u85 85),(R u96 Z1608 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u96 Z1647 96),(R Z3075 u58 58),(R Z6987 u89 89)⟩,⟨(R Z352 u67 67),Z1943,Z3512,(R Z7305 u123 123)⟩,⟨Z735,Z2189,Z4184,Z7600⟩,⟨(R u96 Z1247 96),(R u112 Z2481 112),Z6714,(R (R Z7725 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z99 1),(R Z1759 u114 114),(R u122 Z3190 122),(R (R (R Z7107 u21 21) u85 85) u89 89)⟩,⟨(R Z483 u9 9),Z1977,Z3661,(R Z7347 u89 89)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R u48 Z2254 48),Z4548,(R (R Z7644 u21 21) u85 85)⟩,⟨Z1380,(R u113 Z2712 113),(R Z6768 u89 89),Z7833⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1834,Z3321,Z7180⟩,⟨(R Z538 u9 9),(R u48 Z2038 48),Z3816,(R (R Z7428 u21 21) u85 85)⟩,⟨(R u82 Z1016 82),Z2328,Z4904,(R (R Z7669 u21 21) u85 85)⟩,⟨(R u96 Z1456 96),(R (R Z2808 u51 51) u53 53),(R Z6832 u89 89),(R u96 Z1456 96)⟩⟩,⟨⟨Z272,Z1869,Z3399,(R Z7243 u89 89)⟩,⟨Z617,(R Z2135 u121 121),Z3876,(R (R (R Z7567 u21 21) u85 85) u89 89)⟩,⟨Z1141,(R u112 Z2377 112),Z5223,(R Z7698 u89 89)⟩,⟨(R u32 Z1580 32),(R u57 (R u49 Z2907 49) 57),(R Z6915 u123 123),(R u32 Z1580 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1656 96),(R u57 Z3106 57),Z7000⟩,⟨Z382,Z1956,Z3617,Z7325⟩,⟨(R Z772 u111 111),Z2209,Z4260,(R Z7625 u123 123)⟩,⟨Z1310,Z2628,Z6732,(R Z7746 u123 123)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1786 u33 33) u51 51),(R (R Z3262 u111 111) u123 123),(R (R Z7113 u21 21) u85 85)⟩,⟨Z501,Z1996,Z3670,(R Z7352 u89 89)⟩,⟨Z936,(R u112 Z2274 112),Z4584,(R (R (R Z7650 u21 21) u85 85) u123 123)⟩,⟨(R (R Z1408 u89 89) u123 123),(R u113 Z2724 113),(R Z6807 u89 89),(R Z7842 u123 123)⟩⟩,⟨⟨(R u1 Z201 1),Z1848,Z3326,Z7221⟩,⟨(R Z560 u67 67),(R u112 Z2061 112),Z3830,(R (R Z7433 u21 21) u85 85)⟩,⟨(R u82 Z1028 82),Z2340,Z4929,(R (R (R Z7676 u21 21) u85 85) u123 123)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z2838 u115 115),(R (R Z6837 u89 89) u123 123),(R (R Z1513 u85 85) u89 89)⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1896 u33 33) u53 53),Z3427,(R Z7255 u123 123)⟩,⟨Z651,Z2164,Z3984,(R (R Z7573 u21 21) u85 85)⟩,⟨Z1193,(R u112 Z2388 112),Z5562,(R Z7704 u89 89)⟩,⟨(R u96 Z1601 96),(R u57 (R u49 Z2913 49) 57),(R Z6969 u123 123),(R u96 Z1601 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u113 (R u65 Z1704 65) 113),(R Z3152 u121 121),(R (R Z7056 u21 21) u85 85)⟩,⟨(R u65 Z434 65),Z1966,Z3633,(R (R Z7338 u21 21) u85 85)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2230,Z4416,(R (R (R Z7634 u21 21) u85 85) u89 89)⟩,⟨(R u82 Z1350 82),Z2671,Z6748,(R Z7792 u123 123)⟩⟩,⟨⟨Z160,(R Z1812 u115 115),(R u48 (R u32 Z3284 32) 48),(R Z7121 u89 89)⟩,⟨(R Z510 u66 66),Z2016,Z3762,(R Z7390 u123 123)⟩,⟨(R (R Z962 u17 17) u51 51),(R u112 Z2281 112),Z4652,(R (R (R Z7658 u21 21) u85 85) u123 123)⟩,⟨(R u32 Z1419 32),(R (R Z2759 u50 50) u53 53),(R (R Z6821 u21 21) u85 85),(R u32 Z1419 32)⟩⟩,⟨⟨(R u65 Z221 65),Z1854,Z3339,(R (R Z7231 u21 21) u85 85)⟩,⟨Z588,(R u112 Z2073 112),Z3861,(R Z7440 u89 89)⟩,⟨Z1040,(R u48 Z2359 48),Z4992,(R (R (R Z7683 u21 21) u85 85) u123 123)⟩,⟨(R u32 Z1535 32),Z2867,(R Z6867 u123 123),(R u32 Z1535 32)⟩⟩,⟨⟨Z309,Z1919,Z3436,Z7268⟩,⟨Z695,(R u122 Z2168 122),Z4028,(R Z7579 u89 89)⟩,⟨(R u32 Z1209 32),(R u48 Z2409 48),Z6170,(R Z7712 u89 89)⟩,⟨(R u96 Z1605 96),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R (R Z6975 u21 21) u85 85),(R u96 Z1605 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1735 u33 33) u50 50),(R Z3179 u58 58),(R Z7071 u89 89)⟩,⟨(R u65 Z447 65),Z1971,Z3644,(R Z7343 u89 89)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2243 48),Z4516,(R (R (R Z7638 u21 21) u85 85) u89 89)⟩,⟨Z1363,(R (R Z2677 u114 114) u115 115),Z6754,(R Z7813 u123 123)⟩⟩,⟨⟨Z165,Z1818,(R u112 (R u96 Z3310 96) 112),Z7158⟩,⟨Z522,(R Z2027 u111 111),Z3799,Z7414⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2295,Z4732,(R (R Z7663 u21 21) u85 85)⟩,⟨(R u96 Z1445 96),(R Z2782 u114 114),(R (R Z6825 u21 21) u85 85),(R u96 Z1445 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1859,Z3357,(R Z7238 u89 89)⟩,⟨Z600,Z2113,Z3868,(R Z7466 u123 123)⟩,⟨Z1137,(R u48 Z2363 48),Z5061,(R Z7693 u89 89)⟩,⟨(R u96 Z1558 96),Z2890,(R (R Z6889 u21 21) u85 85),(R u96 Z1558 96)⟩⟩,⟨⟨Z329,Z1924,Z3498,(R Z7281 u123 123)⟩,⟨Z720,(R u122 Z2172 122),Z4116,(R Z7584 u89 89)⟩,⟨(R u96 Z1238 96),(R u48 Z2471 48),(R (R (R Z6488 u21 21) u85 85) u123 123),(R Z7718 u89 89)⟩,⟨(R u32 Z1640 32),(R u57 Z3002 57),(R (R (R Z6980 u21 21) u85 85) u123 123),(R u32 Z1640 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u96 Z1649 96),(R u122 Z3092 122),(R (R Z6990 u89 89) u123 123)⟩,⟨Z353,Z1951,Z3559,(R (R Z7320 u21 21) u85 85)⟩,⟨Z736,Z2198,Z4192,(R Z7603 u123 123)⟩,⟨(R u57 Z1258 57),(R u112 Z2485 112),(R (R Z6719 u21 21) u85 85),(R (R Z7728 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z100 1),(R (R Z1761 u66 66) u114 114),(R u122 Z3191 122),(R (R Z7108 u21 21) u85 85)⟩,⟨(R Z484 u9 9),Z1989,Z3663,(R Z7348 u89 89)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R u48 Z2260 48),Z4560,(R (R Z7646 u21 21) u85 85)⟩,⟨Z1385,(R u113 Z2713 113),Z6772,(R Z7835 u123 123)⟩⟩,⟨⟨Z194,Z1845,Z3323,Z7182⟩,⟨Z542,(R u48 Z2045 48),Z3820,(R (R Z7429 u21 21) u85 85)⟩,⟨(R u82 Z1017 82),Z2331,Z4909,(R (R (R Z7671 u21 21) u85 85) u123 123)⟩,⟨(R u96 Z1458 96),(R (R Z2813 u51 51) u53 53),(R Z6833 u89 89),(R u96 Z1458 96)⟩⟩,⟨⟨Z276,Z1871,Z3413,(R Z7244 u89 89)⟩,⟨Z618,Z2136,Z3881,(R (R Z7568 u21 21) u85 85)⟩,⟨(R Z1145 u85 85),(R u112 Z2378 112),Z5248,(R Z7699 u89 89)⟩,⟨(R u32 Z1581 32),(R u57 (R u49 Z2908 49) 57),Z6916,(R u32 Z1581 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R u96 Z1658 96),(R u57 Z3117 57),(R Z7036 u123 123)⟩,⟨Z392,Z1957,Z3619,(R Z7330 u123 123)⟩,⟨(R Z773 u111 111),Z2217,Z4276,(R Z7628 u123 123)⟩,⟨Z1313,(R (R Z2650 u50 50) u51 51),Z6735,(R Z7764 u123 123)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1788 u33 33) u51 51),(R u48 (R u32 Z3274 32) 48),(R (R Z7114 u21 21) u85 85)⟩,⟨(R Z506 u66 66),Z2001,Z3680,(R Z7360 u123 123)⟩,⟨Z941,(R u112 Z2275 112),Z4600,(R (R Z7654 u21 21) u85 85)⟩,⟨(R (R Z1410 u89 89) u123 123),Z2734,(R Z6816 u123 123),(R Z7844 u123 123)⟩⟩,⟨⟨(R u1 Z205 1),Z1850,Z3327,(R (R (R Z7227 u21 21) u85 85) u89 89)⟩,⟨(R Z562 u67 67),(R u112 Z2064 112),Z3837,(R Z7435 u89 89)⟩,⟨(R u82 Z1029 82),Z2341,Z4935,(R (R Z7677 u21 21) u85 85)⟩,⟨(R u32 Z1522 32),(R Z2839 u115 115),(R Z6838 u89 89),(R u32 Z1522 32)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1897 u33 33) u53 53),Z3430,Z7256⟩,⟨Z653,(R u122 Z2165 122),Z3988,(R (R (R Z7576 u21 21) u85 85) u123 123)⟩,⟨Z1194,(R u112 Z2389 112),Z5706,(R Z7705 u89 89)⟩,⟨(R u96 Z1602 96),(R (R u57 Z2916 57) u58 58),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u96 Z1602 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u113 (R u65 Z1705 65) 113),(R Z3153 u121 121),(R Z7057 u89 89)⟩,⟨(R u65 Z437 65),Z1968,Z3635,(R (R Z7339 u21 21) u85 85)⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z2236 u111 111) u123 123),Z4476,(R (R (R Z7635 u21 21) u85 85) u89 89)⟩,⟨(R u122 (R u82 Z1351 82) 122),Z2672,Z6751,(R Z7801 u123 123)⟩⟩,⟨⟨Z161,(R (R Z1814 u67 67) u115 115),(R u112 (R u96 Z3300 96) 112),(R (R Z7126 u89 89) u123 123)⟩,⟨Z512,Z2022,Z3764,(R Z7393 u123 123)⟩,⟨(R (R Z983 u67 67) u81 81),(R u112 Z2285 112),Z4668,(R (R Z7660 u21 21) u85 85)⟩,⟨(R u32 Z1430 32),Z2776,(R (R Z6822 u21 21) u85 85),(R u32 Z1430 32)⟩⟩,⟨⟨(R u65 Z225 65),Z1856,Z3351,(R (R Z7232 u21 21) u85 85)⟩,⟨Z590,(R u112 Z2074 112),Z3863,(R Z7451 u123 123)⟩,⟨Z1095,(R u48 Z2360 48),Z4994,(R (R (R Z7687 u21 21) u85 85) u123 123)⟩,⟨(R u96 Z1546 96),Z2878,(R Z6872 u123 123),(R u96 Z1546 96)⟩⟩,⟨⟨Z310,Z1920,Z3439,(R Z7270 u123 123)⟩,⟨Z702,Z2169,Z4080,(R Z7580 u89 89)⟩,⟨(R u32 Z1218 32),(R u48 Z2410 48),(R (R (R Z6450 u21 21) u85 85) u89 89),(R Z7714 u89 89)⟩,⟨(R u96 Z1606 96),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R (R Z6976 u21 21) u85 85),(R u96 Z1606 96)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z1736 u33 33) u50 50),(R Z3181 u58 58),(R (R Z7095 u21 21) u85 85)⟩,⟨(R u65 Z450 65),Z1972,Z3647,(R Z7344 u89 89)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2247 48),Z4520,(R (R (R Z7639 u21 21) u85 85) u89 89)⟩,⟨Z1374,(R (R Z2678 u114 114) u115 115),Z6760,(R Z7817 u123 123)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1821,Z3317,(R Z7161 u123 123)⟩,⟨Z531,(R Z2029 u111 111),Z3810,(R Z7421 u123 123)⟩,⟨Z989,Z2315,Z4734,(R (R (R Z7665 u21 21) u85 85) u123 123)⟩,⟨(R u96 Z1450 96),(R Z2785 u114 114),(R (R (R Z6827 u21 21) u85 85) u123 123),(R u96 Z1450 96)⟩⟩,⟨⟨(R u65 Z238 65),Z1860,Z3359,(R Z7239 u89 89)⟩,⟨Z612,(R Z2130 u121 121),Z3873,(R Z7472 u123 123)⟩,⟨(R u82 Z1138 82),(R u48 Z2364 48),Z5158,(R (R Z7695 u89 89) u123 123)⟩,⟨(R u96 Z1559 96),Z2891,(R (R Z6905 u21 21) u85 85),(R u96 Z1559 96)⟩⟩,⟨⟨Z330,Z1930,Z3500,(R Z7285 u123 123)⟩,⟨Z721,(R u122 Z2176 122),Z4148,(R (R Z7586 u89 89) u123 123)⟩,⟨(R u96 Z1241 96),(R u112 Z2477 112),(R Z6510 u89 89),(R Z7719 u89 89)⟩,⟨(R u32 Z1642 32),(R u57 Z3011 57),(R (R Z6981 u21 21) u85 85),(R u32 Z1642 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z1651 96),(R Z3103 u123 123),(R Z6991 u89 89)⟩,⟨Z379,Z1954,Z3572,(R Z7321 u89 89)⟩,⟨Z749,Z2204,Z4224,(R Z7610 u123 123)⟩,⟨(R (R Z1275 u9 9) u17 17),(R u112 (R Z2487 u111 111) 112),Z6721,(R Z7729 u89 89)⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1762 u66 66) u114 114),Z3208,(R (R Z7110 u21 21) u85 85)⟩,⟨Z488,Z1990,Z3665,(R Z7349 u89 89)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R u112 Z2269 112),Z4564,(R (R Z7647 u21 21) u85 85)⟩,⟨Z1394,(R u113 Z2718 113),(R Z6777 u123 123),Z7836⟩⟩,⟨⟨(R u1 Z195 1),Z1846,Z3324,Z7189⟩,⟨Z550,(R u48 Z2048 48),Z3823,(R (R Z7430 u21 21) u85 85)⟩,⟨(R u82 Z1018 82),Z2338,Z4923,(R (R Z7673 u21 21) u85 85)⟩,⟨Z1502,Z2816,(R Z6834 u89 89),Z1502⟩⟩,⟨⟨Z281,(R (R Z1892 u33 33) u53 53),Z3417,(R (R Z7246 u89 89) u123 123)⟩,⟨Z621,Z2145,Z3976,(R (R Z7569 u21 21) u85 85)⟩,⟨Z1167,(R u112 Z2385 112),Z5250,(R Z7700 u89 89)⟩,⟨(R u96 Z1599 96),(R u57 (R u49 Z2910 49) 57),(R (R Z6934 u21 21) u85 85),(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 (R u65 Z1695 65) 113),Z3134,Z7047⟩,⟨Z403,Z1959,Z3620,(R (R (R Z7332 u21 21) u85 85) u89 89)⟩,⟨(R Z774 u111 111),Z2219,Z4308,(R Z7632 u123 123)⟩,⟨(R u82 Z1347 82),(R (R Z2651 u50 50) u51 51),(R (R Z6736 u21 21) u85 85),(R Z7768 u123 123)⟩⟩,⟨⟨Z158,(R (R Z1789 u33 33) u51 51),(R u48 (R u32 Z3280 32) 48),(R (R (R Z7116 u21 21) u85 85) u123 123)⟩,⟨(R Z507 u66 66),Z2007,Z3756,Z7362⟩,⟨(R (R Z959 u17 17) u51 51),(R u112 Z2279 112),Z4616,(R (R Z7655 u21 21) u85 85)⟩,⟨(R (R Z1412 u89 89) u123 123),(R (R Z2755 u50 50) u53 53),(R (R (R Z6818 u21 21) u85 85) u89 89),(R Z7848 u123 123)⟩⟩,⟨⟨(R u1 Z207 1),Z1851,Z3328,(R (R Z7228 u21 21) u85 85)⟩,⟨(R Z564 u67 67),(R u112 Z2067 112),Z3854,(R Z7436 u89 89)⟩,⟨(R u82 Z1030 82),(R Z2343 u111 111),Z4936,(R (R Z7678 u21 21) u85 85)⟩,⟨(R u32 Z1523 32),Z2841,(R Z6846 u123 123),(R u32 Z1523 32)⟩⟩,⟨⟨(R Z296 u66 66),Z1899,Z3432,Z7257⟩,⟨Z665,Z2166,Z4004,(R (R Z7577 u21 21) u85 85)⟩,⟨(R Z1197 u85 85),(R u48 Z2406 48),Z5800,(R Z7708 u89 89)⟩,⟨(R u96 Z1603 96),(R u122 Z2988 122),(R (R Z6972 u21 21) u85 85),(R u96 Z1603 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1712,(R Z3156 u121 121),(R Z7066 u123 123)⟩,⟨(R u65 Z441 65),Z1969,Z3641,(R (R (R Z7341 u21 21) u85 85) u123 123)⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R Z2238 u111 111) u123 123),Z4492,(R (R (R Z7636 u21 21) u85 85) u89 89)⟩,⟨(R u122 (R u82 Z1353 82) 122),Z2673,(R (R Z6752 u21 21) u85 85),(R Z7806 u123 123)⟩⟩,⟨⟨Z163,(R (R Z1815 u67 67) u115 115),(R u112 (R u96 Z3306 96) 112),(R Z7127 u89 89)⟩,⟨Z518,(R Z2024 u111 111),Z3794,(R Z7397 u123 123)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2286 112),Z4688,(R (R Z7661 u21 21) u85 85)⟩,⟨(R u96 Z1440 96),Z2780,(R (R Z6823 u21 21) u85 85),(R u96 Z1440 96)⟩⟩,⟨⟨(R u65 Z227 65),Z1857,Z3352,(R (R (R Z7236 u21 21) u85 85) u123 123)⟩,⟨Z591,(R u112 Z2076 112),Z3864,(R Z7459 u123 123)⟩,⟨(R u82 Z1133 82),(R u48 Z2361 48),Z5000,(R Z7688 u89 89)⟩,⟨(R u96 Z1556 96),Z2887,(R Z6879 u123 123),(R u96 Z1556 96)⟩⟩,⟨⟨Z320,Z1922,Z3452,(R Z7276 u123 123)⟩,⟨Z718,(R u122 Z2170 122),Z4084,(R Z7582 u89 89)⟩,⟨(R u96 Z1229 96),(R u48 Z2411 48),(R (R (R Z6452 u21 21) u85 85) u89 89),(R (R Z7716 u89 89) u123 123)⟩,⟨(R u96 Z1607 96),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R (R Z6977 u21 21) u85 85),(R u96 Z1607 96)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1737 u33 33) u50 50),Z3182,(R Z7096 u89 89)⟩,⟨Z472,Z1974,Z3649,(R Z7345 u89 89)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2249 48),Z4524,(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123)⟩,⟨Z1375,(R Z2680 u114 114),(R Z6762 u123 123),(R Z7828 u123 123)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1822,Z3319,Z7175⟩,⟨(R Z533 u9 9),(R u48 Z2032 48),Z3811,(R (R (R Z7423 u21 21) u85 85) u89 89)⟩,⟨Z999,Z2326,Z4737,(R (R Z7666 u21 21) u85 85)⟩,⟨(R u96 Z1451 96),(R Z2786 u114 114),(R Z6829 u89 89),(R u96 Z1451 96)⟩⟩,⟨⟨Z247,Z1865,Z3375,(R Z7240 u89 89)⟩,⟨Z614,(R Z2133 u121 121),Z3874,Z7474⟩,⟨(R u82 Z1139 82),(R u112 Z2375 112),Z5163,(R Z7696 u89 89)⟩,⟨(R u96 Z1560 96),Z2892,(R Z6906 u89 89),(R u96 Z1560 96)⟩⟩,⟨⟨(R Z348 u67 67),Z1931,Z3505,Z7294⟩,⟨Z723,(R u122 Z2178 122),Z4152,(R Z7587 u89 89)⟩,⟨(R u96 Z1242 96),(R u112 Z2478 112),(R Z6518 u89 89),(R Z7722 u89 89)⟩,⟨(R u96 Z1644 96),(R u57 Z3015 57),(R Z6982 u89 89),(R u96 Z1644 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12771 ok12771)
