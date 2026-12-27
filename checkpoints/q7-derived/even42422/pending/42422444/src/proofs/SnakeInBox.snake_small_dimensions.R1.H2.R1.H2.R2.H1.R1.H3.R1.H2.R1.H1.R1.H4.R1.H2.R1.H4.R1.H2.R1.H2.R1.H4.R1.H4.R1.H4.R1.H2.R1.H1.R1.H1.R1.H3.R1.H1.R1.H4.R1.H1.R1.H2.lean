import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s19350 : Store4 := (node (node (node (node (node (node (lf 188431) (lf 270348) (lf 188431) (lf 188431)) (node (lf 12819292335) (lf 16375513110) (lf 12819292335) (lf 12819292335)) (lf 778333) (lf 3506497)) (node (node (lf 1269787) (lf 17248436274) (lf 1269787) (lf 1269787)) (node (lf 128657491853515) (lf 97867675353126) (lf 128657491853515) (lf 128657491853515)) (lf 1639378441600843820) (lf 3277175)) (node (node (lf 15637749927) (lf 4563582988) (lf 15637749927) (lf 15637749927)) (node (lf 119861130461395) (lf 1126008766681628740) (lf 119861130461395) (lf 119861130461395)) (lf 139654621749430) (lf 8855355975473992138780)) (node (node (lf 135801968418983) (lf 130851414065166) (lf 135801968418983) (lf 135801968418983)) (lf 67626341195851) (lf 1056889) (lf 9372080991117006307372))) (node (node (node (lf 109962438312080) (lf 1157552657113350158) (lf 109962438312080) (lf 109962438312080)) (node (lf 1548449) (lf 1071972167417741334) (lf 1548449) (lf 1548449)) (lf 2105553) (lf 3342667)) (node (node (lf 1286173) (lf 17248993398) (lf 1286173) (lf 1286173)) (node (lf 14765654221) (lf 115460666966066) (lf 14765654221) (lf 14765654221)) (lf 140203907735727) (lf 3506557)) (node (node (lf 105015105872015) (lf 14093533196) (lf 105015105872015) (lf 105015105872015)) (lf 134154915848402) (lf 9445854497302006923448) (lf 9298077834343338311710)) (node (node (lf 16711622839) (lf 10334978068) (lf 16711622839) (lf 16711622839)) (lf 138003407855819) (lf 3244301) (lf 9298077847537477845046))) (node (node (node (lf 95668115996815) (lf 2105366) (lf 95668115996815) (lf 95668115996815)) (node (lf 5839118407) (lf 135250265948186) (lf 5839118407) (lf 5839118407)) (lf 1621361843598065704) (lf 3408225)) (node (node (lf 999903581619609742) (lf 1157559257941311558) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 131406606491791) (lf 127556637229126) (lf 131406606491791) (lf 131406606491791)) (lf 1153054011328954544) (lf 8855211853688846254096)) (node (node (lf 16174686377) (lf 1044950569250865164) (lf 16174686377) (lf 16174686377)) (lf 135804653068499) (lf 1144052860663447738) (lf 7600869300864496861228)) (node (node (lf 138001260109979) (lf 16509747220) (lf 138001260109979) (lf 138001260109979)) (lf 8389369885) (lf 3375389) (lf 9372026963314640552008))) (node (node (node (lf 46732801155093) (lf 1157559254988521498) (lf 46732801155093) (lf 46732801155093)) (node (lf 15638077641) (lf 13556596772) (lf 15638077641) (lf 15638077641)) (lf 8255299691) (lf 3244397)) (node (node (lf 1324087980348211239) (lf 1157560360539963508) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027448521) (lf 134155988795496) (lf 14027448521) (lf 14027448521)) (lf 1135043461982617780) (lf 9372026936926361485336)) (node (node (lf 134702859460787) (lf 1107963581577740302) (lf 134702859460787) (lf 134702859460787)) (lf 8120901705) (lf 2089087) (lf 7527172396562072010796)) (node (node (lf 12685058205) (lf 91262015537174) (lf 12685058205) (lf 12685058205)) (lf 6376054863) (lf 3326245) (lf 9298239990318203011150)))) (node (node (node (node (lf 581655) (lf 17247535116) (lf 581655) (lf 581655)) (node (lf 17114325167) (lf 108856349327382) (lf 17114325167) (lf 17114325167)) (lf 1056861) (lf 3227973)) (node (node (lf 50031738740763) (lf 13288874054) (lf 50031738740763) (lf 50031738740763)) (node (lf 42336231399437) (lf 115459861659686) (lf 42336231399437) (lf 42336231399437)) (lf 69826572574827) (lf 3424633)) (node (node (lf 4094009381) (lf 134148203397132) (lf 4094009381) (lf 4094009381)) (lf 1744981) (lf 66528440393833) (lf 9298239962830412316700)) (node (node (lf 1107986675685277862) (lf 9076707889463073259534) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 67626072629275) (lf 2105593) (lf 7896161322331974303790))) (node (node (node (lf 42334217805837) (lf 141297579147284) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450145) (lf 1108016358136594454) (lf 1450145) (lf 1450145)) (lf 1925349) (lf 3227987)) (node (node (lf 85837127663781805736280076) (lf 1157559256599134258) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 61028197556239) (lf 135251876560946) (lf 61028197556239) (lf 61028197556239)) (lf 131407411798191) (lf 3441023)) (node (node (lf 1071961176731410598) (lf 16778215436) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 65426915254355) (lf 69827377979451) (lf 8855211866882985787432)) (node (node (lf 16711622825) (lf 108856349065236) (lf 16711622825) (lf 16711622825)) (lf 9224371956933029675210) (lf 3522833) (lf 9298077849736501100602))) (node (node (node (lf 113261375897743) (lf 141302814277654) (lf 113261375897743) (lf 113261375897743)) (node (lf 13826064583) (lf 1071941381092048922) (lf 13826064583) (lf 13826064583)) (lf 136904835899561) (lf 3514795)) (node (node (lf 270361) (lf 1157555959674814538) (lf 270361) (lf 270361)) (node (lf 1712209) (lf 137452242026566) (lf 1712209) (lf 1712209)) (lf 66528305913909) (lf 6346382606463792283672)) (node (node (lf 168229171806259) (lf 1108013059601661964) (lf 168229171806259) (lf 168229171806259)) (lf 1108007568621101266) (lf 2072701) (lf 8855247897879028072492)) (node (node (lf 1126004373065261210) (lf 108856349327380) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14832853149) (lf 3490077) (lf 8855392030659290234956))) (node (node (node (lf 1243039680132513813) (lf 141300800765988) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 50033081294923) (lf 16375513124) (lf 50033081294923) (lf 50033081294923)) (lf 16040943819) (lf 3285391)) (node (node (lf 12215189671) (lf 9529573388) (lf 12215189671) (lf 12215189671)) (node (lf 16174948557) (lf 135255903092846) (lf 16174948557) (lf 16174948557)) (lf 69827109511255) (lf 6641602571436743295004)) (node (node (lf 134153036538034) (lf 909805195020763150) (lf 134153036538034) (lf 134153036538034)) (lf 14564384969) (lf 115457138711704186634616894) (lf 8855355984270085161004)) (node (node (lf 16980091037) (lf 115454224138262) (lf 16980091037) (lf 16980091037)) (lf 6375989279) (lf 3162419) (lf 9372026969911710318676)))) (node (node (node (node (lf 1646737) (lf 141301337702412) (lf 1646737) (lf 1646737)) (node (lf 1056825) (lf 134148203773974) (lf 1056825) (lf 1056825)) (lf 1827025) (lf 3293511)) (node (node (lf 120407194837147) (lf 13557047370) (lf 120407194837147) (lf 120407194837147)) (node (lf 6241755205) (lf 135251071254566) (lf 6241755205) (lf 6241755205)) (lf 69826438094895) (lf 3187075)) (node (node (lf 12617908397) (lf 91262015537164) (lf 12617908397) (lf 12617908397)) (lf 64327135043605) (lf 113643749955257345633878072) (lf 7527046288075924013086)) (node (node (lf 3825639465) (lf 4563582996) (lf 3825639465) (lf 3825639465)) (lf 104576584825608357357895706) (lf 3285391) (lf 8855355988668131672116))) (node (node (node (lf 1171471) (lf 141299189956628) (lf 1171471) (lf 1171471)) (node (lf 46734412161093) (lf 97866870046746) (lf 46734412161093) (lf 46734412161093)) (lf 1908841) (lf 3424597)) (node (node (lf 120958896832669) (lf 141301337702468) (lf 120958896832669) (lf 120958896832669)) (node (lf 114912858267791) (lf 14093533252) (lf 114912858267791) (lf 114912858267791)) (lf 1080995317913600174) (lf 5756068777307456864272)) (node (node (lf 7583703087) (lf 135247849619468) (lf 7583703087) (lf 7583703087)) (lf 65426781003799) (lf 13946306041455445884986) (lf 9372026945722454507560)) (node (node (lf 11584834534455804051482) (lf 11945787412) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1810525) (lf 3326229) (lf 8855419042361449857082))) (node (node (node (lf 82209907429036952849072140) (lf 141304022384662) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 57729259987013) (lf 91264028819492) (lf 57729259987013) (lf 57729259987013)) (lf 1117024664621449384) (lf 3228003)) (node (node (lf 1319065) (lf 1157552661676752978) (lf 1319065) (lf 1319065)) (node (lf 5436465169) (lf 134153975529546) (lf 5436465169) (lf 5436465169)) (lf 1675407238955171892) (lf 9371648634557661675544)) (node (node (lf 12483723443) (lf 1126034055449444364) (lf 12483723443) (lf 12483723443)) (lf 1777753) (lf 114852675792889672658288700) (lf 7527091331768779194412)) (node (node (lf 4094124077) (lf 1126008766681628692) (lf 4094124077) (lf 4094124077)) (lf 16980353229) (lf 3440927) (lf 9298140910026889052236))) (node (node (node (lf 3691192343) (lf 11140382753) (lf 3691192343) (lf 3691192343)) (node (lf 1486246157188972619) (lf 135247849619492) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 8389484621) (lf 3506545)) (node (node (lf 31338833174565) (lf 4563566604) (lf 31338833174565) (lf 31338833174565)) (node (lf 16174948497) (lf 137455463252086) (lf 16174948497) (lf 16174948497)) (lf 1684415537923153974) (lf 9371720694350722990108)) (node (node (lf 30239992635415) (lf 7305658328797149446158) (lf 30239992635415) (lf 30239992635415)) (lf 16711885013) (lf 9445881521099734106334) (lf 8855364991469339918380)) (node (node (lf 8523341883) (lf 909818389160312854) (lf 8523341883) (lf 8523341883)) (lf 17114587355) (lf 3326259) (lf 9298239996915272777818)))) (node (node (node (node (lf 11342651537) (lf 141296773808142) (lf 11342651537) (lf 11342651537)) (node (lf 1564857) (lf 945866977925742614) (lf 1564857) (lf 1564857)) (lf 2105565) (lf 3162443)) (node (node (lf 119857371906203) (lf 17248878696) (lf 119857371906203) (lf 119857371906203)) (node (lf 120960239378634) (lf 9224281855247157641254) (lf 120960239378634) (lf 120960239378634)) (lf 13503584176538449985582) (lf 3375485)) (node (node (lf 61026049777679) (lf 11945787404) (lf 61026049777679) (lf 61026049777679)) (lf 134705007206611) (lf 136905641238745) (lf 8855274911780210950174)) (node (node (lf 8120639513) (lf 130849265860628) (lf 8120639513) (lf 8120639513)) (lf 121510733373595) (lf 3482023) (lf 9371783759039157452854))) (node (node (node (lf 96217938927759) (lf 141304022384660) (lf 96217938927759) (lf 96217938927759)) (node (lf 178126521466949) (lf 115459056353306) (lf 178126521466949) (lf 178126521466949)) (lf 66527500509225) (lf 3490139)) (node (node (lf 105014032031887) (lf 141304022384708) (lf 105014032031887) (lf 105014032031887)) (node (lf 122609439694991) (lf 16509747268) (lf 122609439694991) (lf 122609439694991)) (lf 7584211049) (lf 6346391609265000529936)) (node (node (lf 11879702697) (lf 1071965570347876364) (lf 11879702697) (lf 11879702697)) (lf 119311441748167) (lf 140204713140443) (lf 6715425585324827770924)) (node (node (lf 138001394393267) (lf 14093533204) (lf 138001394393267) (lf 138001394393267)) (lf 6241869853) (lf 3473689) (lf 9150503904843137646664))) (node (node (node (lf 14026940559) (lf 891797397272313882) (lf 14026940559) (lf 14026940559)) (node (lf 128107132035271) (lf 1125991174495322148) (lf 128107132035271) (lf 128107132035271)) (lf 1925227) (lf 3178857)) (node (node (lf 160532187643941) (lf 1157555961688080488) (lf 160532187643941) (lf 160532187643941)) (node (lf 7583965257) (lf 130855977467986) (lf 7583965257) (lf 7583965257)) (lf 139104664330421) (lf 8855211858086892765208)) (node (node (lf 64324987412517) (lf 78067741671438) (lf 64324987412517) (lf 64324987412517)) (lf 5973401625) (lf 1153060609606975708) (lf 8043618180232095678508)) (node (node (lf 8389107741) (lf 10334978070) (lf 8389107741) (lf 8389107741)) (lf 6376087639) (lf 3178789) (lf 9298276018015710412876))) (node (node (node (lf 48932092846101) (lf 141298384797734) (lf 48932092846101) (lf 48932092846101)) (node (lf 129207314800843) (lf 1071965570347876388) (lf 129207314800843) (lf 129207314800843)) (lf 8389533741) (lf 3309941)) (node (node (lf 11879653543) (lf 137447140917260) (lf 11879653543) (lf 11879653543)) (node (lf 185823237144659) (lf 9076870038840868192306) (lf 185823237144659) (lf 185823237144659)) (lf 140204444672183) (lf 8855247889082935050268)) (node (node (lf 101717107957927) (lf 108861181181966) (lf 101717107957927) (lf 101717107957927)) (lf 16711884953) (lf 9445881518900173848766) (lf 9150666019036560490540)) (node (node (lf 12819325111) (lf 13556596758) (lf 12819325111) (lf 12819325111)) (lf 14967038111) (lf 3350935) (lf 9372081028500401651824))))) (node (node (node (node (node (lf 319503) (lf 1318924) (lf 319503) (lf 319503)) (node (lf 12819292319) (lf 16509747222) (lf 12819292319) (lf 12819292319)) (lf 1056863) (lf 3522881)) (node (node (lf 32437673631771) (lf 557089) (lf 32437673631771) (lf 32437673631771)) (node (lf 128657491869899) (lf 11140628518) (lf 128657491869899) (lf 128657491869899)) (lf 1639371844128178220) (lf 3309943)) (node (node (lf 15637815465) (lf 108856348950540) (lf 15637815465) (lf 15637815465)) (node (lf 14363033811) (lf 1126030756914511940) (lf 14363033811) (lf 14363033811)) (lf 136356019486902) (lf 9298077833243826683932)) (node (node (lf 135802505322663) (lf 134149948997646) (lf 135802505322663) (lf 135802505322663)) (lf 67626072694859) (lf 1056881) (lf 9297996778346138517550))) (node (node (node (lf 24740957921293) (lf 1157555955648282638) (lf 24740957921293) (lf 24740957921293)) (node (lf 2105533) (lf 1098993765584617494) (lf 2105533) (lf 2105533)) (lf 1712289) (lf 3457357)) (node (node (lf 15944730714125) (lf 16778215457) (lf 15944730714125) (lf 15944730714125)) (node (lf 1695823) (lf 127555295051826) (lf 1695823) (lf 1695823)) (lf 132507191861423) (lf 3359103)) (node (node (lf 131404458746023) (lf 15972810764) (lf 131404458746023) (lf 131404458746023)) (lf 134155184283858) (lf 9445854496202495295672) (lf 9298239963929923944478)) (node (node (lf 12416622761) (lf 1071941381091704852) (lf 12416622761) (lf 12416622761)) (lf 120410684874907) (lf 3293453) (lf 9372026953419035902006))) (node (node (node (lf 113260302041231) (lf 141299189956630) (lf 113260302041231) (lf 113260302041231)) (node (lf 1468220762757857351) (lf 137449289236506) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 136905372803301) (lf 3440993)) (node (node (lf 1318945) (lf 1157562556476244038) (lf 1318945) (lf 1318945)) (node (lf 8781650092566125297862) (lf 130855172161606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007157) (lf 9298239956233342550032)) (node (node (lf 1466419) (lf 1098993765584617484) (lf 1466419) (lf 1466419)) (lf 135804116164807) (lf 1144052860663316666) (lf 7822230229749414133804)) (node (node (lf 855787295844221082) (lf 16778215444) (lf 855787295844221082) (lf 855787295844221082)) (lf 14832853205) (lf 3391773) (lf 8855365009061525962828))) (node (node (node (lf 46732801187861) (lf 1157562553523453978) (lf 46732801187861) (lf 46732801187861)) (node (lf 15638143177) (lf 14093533220) (lf 15638143177) (lf 15638143177)) (lf 7449960523) (lf 3309933)) (node (node (lf 100617059377319) (lf 1157562559563251828) (lf 100617059377319) (lf 100617059377319)) (node (lf 16174948559) (lf 135255500439656) (lf 16174948559) (lf 16174948559)) (lf 1117027413064843444) (lf 6346391615862070296604)) (node (node (lf 103366442524850) (lf 84671925010446) (lf 103366442524850) (lf 103366442524850)) (lf 5973286937) (lf 69827243729007) (lf 8043681230626878980140)) (node (node (lf 16980091061) (lf 294934) (lf 16980091061) (lf 16980091061)) (lf 8523604055) (lf 3326247) (lf 9372026966613175435342)))) (node (node (node (node (lf 581671) (lf 141300532297740) (lf 581671) (lf 581671)) (node (lf 17114325151) (lf 111055641018390) (lf 17114325151) (lf 17114325151)) (lf 106390194915959185433296928) (lf 3260741)) (node (node (lf 1270046982769180699) (lf 17248600134) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 5167996941) (lf 127554489745446) (lf 5167996941) (lf 5167996941)) (lf 69826572574799) (lf 3449251)) (node (node (lf 3020201997) (lf 135247849242636) (lf 3020201997) (lf 3020201997)) (lf 64327135158341) (lf 113643749955258445950943320) (lf 9372026939125384740892)) (node (node (lf 1107989974287311014) (lf 9224281842053018107918) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 104576584825608357357961290) (lf 2105585) (lf 9298239972726016966702))) (node (node (node (lf 1207006483456327693) (lf 10804822036) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 2105521) (lf 10335059994) (lf 2105521) (lf 2105521)) (lf 1917156) (lf 3277139)) (node (node (lf 85837127663781805736230924) (lf 1157560356110778418) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 100949364644900102929465414) (lf 137450899849266) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203773255855) (lf 3473791)) (node (node (lf 1071961176731410574) (lf 945853783786012684) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 65426915254295) (lf 68727731871803) (lf 8855355982071061905448)) (node (node (lf 16711622809) (lf 135247849357332) (lf 16711622809) (lf 16711622809)) (lf 8191345281055680184474) (lf 3178773) (lf 7896161328929044070458))) (node (node (node (lf 26939175854093) (lf 141303216979990) (lf 26939175854093) (lf 26939175854093)) (node (lf 14362935495) (lf 8781541976481743814682) (lf 14362935495) (lf 14362935495)) (lf 136905372803273) (lf 3539297)) (node (node (lf 270353) (lf 1157559258209747018) (lf 270353) (lf 270353)) (node (lf 5436465229) (lf 115462277578826) (lf 5436465229) (lf 5436465229)) (lf 68727329169461) (lf 7526974227183351070744)) (node (node (lf 102816619602099) (lf 1126027458379579404) (lf 102816619602099) (lf 102816619602099)) (lf 1108004270019068102) (lf 8389615733) (lf 9150395803058917769260)) (node (node (lf 1126003273486450842) (lf 135247849619476) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 14832804045) (lf 3522845) (lf 9298113888429124780108))) (node (node (node (lf 2080579607) (lf 141301337702436) (lf 2080579607) (lf 2080579607)) (node (lf 12175328519692063703115) (lf 16509747236) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 16846250187) (lf 3441009)) (node (node (lf 12215238823) (lf 1044913185854963724) (lf 12215238823) (lf 12215238823)) (node (lf 14027432081) (lf 137454926381166) (lf 14027432081) (lf 14027432081)) (lf 69827109511223) (lf 7527046286976412385308)) (node (node (lf 134153036562613) (lf 1107963581577854990) (lf 134153036562613) (lf 134153036562613)) (lf 16711885015) (lf 115457138711704186097745982) (lf 9150503889449974857772)) (node (node (lf 4228341815) (lf 137447141048342) (lf 4228341815) (lf 4228341815)) (lf 8523603999) (lf 3195187) (lf 9298239994716249522262)))) (node (node (node (node (lf 1384601) (lf 141302814277644) (lf 1384601) (lf 1384601)) (node (lf 1056817) (lf 135247849619478) (lf 1056817) (lf 1056817)) (lf 2105567) (lf 3424585)) (node (node (lf 120409073885339) (lf 17248632906) (lf 120409073885339) (lf 120409073885339)) (node (lf 5167947789) (lf 137450094542886) (lf 5167947789) (lf 5167947789)) (lf 13503584177088541573198) (lf 3219847)) (node (node (lf 1540269) (lf 294924) (lf 1540269) (lf 1540269)) (lf 102762089264516544363790356) (lf 136905775554793) (lf 8043555122140730982430)) (node (node (lf 3825639449) (lf 108856348950548) (lf 3825639449) (lf 3825639449)) (lf 121510733439179) (lf 3350935) (lf 9298077846437966217268))) (node (node (node (lf 5301739535) (lf 17247535124) (lf 5301739535) (lf 5301739535)) (node (lf 1459212463857270853) (lf 10335322138) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 66528037642313) (lf 3424599)) (node (node (lf 52228882915351) (lf 141302814277700) (lf 52228882915351) (lf 52228882915351)) (node (lf 122609439695047) (lf 15570108484) (lf 122609439695047) (lf 122609439695047)) (lf 1144046262788145326) (lf 6346364587667236257808)) (node (node (lf 3288670225) (lf 137447141310476) (lf 3288670225) (lf 3288670225)) (lf 65426780905495) (lf 13946297033705294348346) (lf 6641611587432091074604)) (node (node (lf 94905178124558541550665754) (lf 557076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6241869909) (lf 3211543) (lf 9298239979323086733370))) (node (node (node (lf 10035389090458612408334) (lf 10335035418) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 99135754527527676485877828) (lf 909818389160312868) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1080992018976014504) (lf 3260771)) (node (node (lf 1319057) (lf 1157559258746617938) (lf 1319057) (lf 1319057)) (node (lf 5436448841) (lf 135253487173706) (lf 5436448841) (lf 5436448841)) (lf 139104933028053) (lf 6641602569237720039448)) (node (node (lf 12483739827) (lf 9529622542) (lf 12483739827) (lf 12483739827)) (lf 5973401685) (lf 139105067245757) (lf 8855256905078282829868)) (node (node (lf 4094124061) (lf 1126027458379579412) (lf 4094124061) (lf 4094124061)) (lf 14832738461) (lf 3473695) (lf 9150666036628746534988))) (node (node (node (lf 47832447000599) (lf 11141390374) (lf 47832447000599) (lf 47832447000599)) (node (lf 120410416455883) (lf 137447141310500) (lf 120410416455883) (lf 120410416455883)) (lf 8389484589) (lf 3539313)) (node (node (lf 57727112241189) (lf 111055640625164) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 945853783786160178) (lf 1728595) (lf 1728595)) (lf 1684412239320891446) (lf 6862999529118679597084)) (node (node (lf 65424633258023) (lf 7453232281387094294542) (lf 65424633258023) (lf 65424633258023)) (lf 14564368537) (lf 9445881521099734106302) (lf 9298086849239174463532)) (node (node (lf 8523341879) (lf 11945787414) (lf 8523341879) (lf 8523341879)) (lf 14967070879) (lf 3359035) (lf 9372026973210245202010)))) (node (node (node (node (lf 13490135185) (lf 1157516373229092878) (lf 13490135185) (lf 13490135185)) (node (lf 2105535) (lf 1044946171204288534) (lf 2105535) (lf 2105535)) (lf 1810593) (lf 3195211)) (node (node (lf 981886983952629915) (lf 17248927854) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 13960323274) (lf 11945934898) (lf 13960323274) (lf 13960323274)) (lf 140203907735787) (lf 3391869)) (node (node (lf 11142328850567594819598) (lf 557068) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1098999269854716114) (lf 136905641238713) (lf 9297996769550045495326)) (node (node (lf 12416639157) (lf 134148203397140) (lf 12416639157) (lf 12416639157)) (lf 122610245066955) (lf 3514795) (lf 7822338321638029361206))) (node (node (node (lf 113810124972175) (lf 141298384551958) (lf 113810124972175) (lf 113810124972175)) (node (lf 1630279) (lf 127553684439066) (lf 1630279) (lf 1630279)) (lf 1621361844068098120) (lf 3539291)) (node (node (lf 122606218076303) (lf 1157536168196784198) (lf 122606218076303) (lf 122606218076303)) (node (lf 131405532717199) (lf 16778215492) (lf 131405532717199) (lf 131405532717199)) (lf 111225898279995991730552880) (lf 7526983229984559317008)) (node (node (lf 11879702673) (lf 1107994367903711244) (lf 11879702673) (lf 11879702673)) (lf 135804250415315) (lf 139105067163867) (lf 6862999537914772619308)) (node (node (lf 138001394393243) (lf 15570108436) (lf 138001394393243) (lf 138001394393243)) (lf 8389369941) (lf 3522841) (lf 9298077857433082495048))) (node (node (node (lf 936845490254913678) (lf 909811795781828634) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 14027399367) (lf 11945787428) (lf 14027399367) (lf 14027399367)) (lf 909419) (lf 3211625)) (node (node (lf 160532187676709) (lf 1157559260223012968) (lf 160532187676709) (lf 160532187676709)) (node (lf 5436416017) (lf 134154512400466) (lf 5436416017) (lf 5436416017)) (lf 134705544077493) (lf 8855355973274968883224)) (node (node (lf 64324987412501) (lf 747675606019391502) (lf 64324987412501) (lf 64324987412501)) (lf 5973385289) (lf 1153060609606975676) (lf 8855274919476792344620)) (node (node (lf 12685107381) (lf 84666958954518) (lf 12685107381) (lf 12685107381)) (lf 6376087631) (lf 3227941) (lf 9372081008709192351820))) (node (node (node (lf 10330573028833030774806) (lf 1157540564095877158) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1053962173398221003) (lf 1098987168514752548) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 7583932461) (lf 3162487)) (node (node (lf 128104984289447) (lf 84664140349452) (lf 128104984289447) (lf 128104984289447)) (node (lf 185823505580115) (lf 9224443991430813040690) (lf 185823505580115) (lf 185823505580115)) (lf 136905775308983) (lf 7822338307344378200092)) (node (node (lf 135802102669479) (lf 111060204470286) (lf 135802102669479) (lf 135802102669479)) (lf 1794139) (lf 2105473) (lf 9298239971626505338924)) (node (node (lf 12819325103) (lf 14093533206) (lf 12819325103) (lf 12819325103)) (lf 17114587343) (lf 3375425) (lf 17247535137))))) (node (node (node (node (node (lf 581647) (lf 2105356) (lf 581647) (lf 581647)) (node (lf 17114325175) (lf 16778215446) (lf 17114325175) (lf 17114325175)) (lf 761945) (lf 3547567)) (node (node (lf 50029859676187) (lf 2105412) (lf 50029859676187) (lf 50029859676187)) (node (lf 1679437) (lf 108862791794726) (lf 1679437) (lf 1679437)) (lf 1639378441197944876) (lf 3375481)) (node (node (lf 1044936280432255142) (lf 115454224023564) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 14631469267) (lf 139654554370230) (lf 8855401011470265925660)) (node (node (lf 855785096552530086) (lf 135249460641806) (lf 855785096552530086) (lf 855785096552530086)) (lf 50033349713947) (lf 2105599) (lf 9298077843139431333934))) (node (node (node (lf 42333143965709) (lf 1157559254183215118) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515697) (lf 1071984262045827094) (lf 1515697) (lf 1515697)) (lf 9445732885817342951584) (lf 3457359)) (node (node (lf 85835946946058649289785356) (lf 17249026170) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 61028197556295) (lf 130853829984306) (lf 61028197556295) (lf 61028197556295)) (lf 140203773485263) (lf 3383707)) (node (node (lf 131403384938639) (lf 16375513100) (lf 131403384938639) (lf 131403384938639)) (lf 134155184308437) (lf 2056315) (lf 9372026940224896368670)) (node (node (lf 16711622837) (lf 91262015537172) (lf 16711622837) (lf 16711622837)) (lf 138003407855771) (lf 3326221) (lf 9372080996614564446262))) (node (node (node (lf 113261375783055) (lf 141300532297750) (lf 113261375783055) (lf 113261375783055)) (node (lf 118211393167559) (lf 8781451904489196240922) (lf 118211393167559) (lf 118211393167559)) (lf 132506789388457) (lf 3473761)) (node (node (lf 270367) (lf 1157540566511796298) (lf 270367) (lf 270367)) (node (lf 8191291231262545068174) (lf 134153707094086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727597867093) (lf 9372026932528314974224)) (node (node (lf 168228903354419) (lf 1108000964973576204) (lf 168228903354419) (lf 168228903354419)) (lf 9076798002144061571270) (lf 1135045110511911098) (lf 7896017206044386557996)) (node (node (lf 1126004373065261234) (lf 891810587452260372) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 14832853197) (lf 3440925) (lf 9298086866831360507980))) (node (node (node (lf 1243022086335823893) (lf 294945) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1044953874766045382) (lf 15570108452) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 8255266891) (lf 3211631)) (node (node (lf 100067236446375) (lf 1157562559697469558) (lf 100067236446375) (lf 100067236446375)) (node (lf 14027448465) (lf 137454523727976) (lf 14027448465) (lf 14027448465)) (lf 1135041811574325428) (lf 6641539521041959993372)) (node (node (lf 1098981675520925874) (lf 747675606019506190) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 8120901657) (lf 69826975227967) (lf 7600977387255553949740)) (node (node (lf 12684992669) (lf 4563697686) (lf 12684992669) (lf 12684992669)) (lf 6376054815) (lf 3522857) (lf 9372081009808703979598)))) (node (node (node (node (lf 1253521) (lf 141300800765964) (lf 1253521) (lf 1253521)) (node (lf 516153) (lf 115454224400406) (lf 516153) (lf 516153)) (lf 1827037) (lf 3293509)) (node (node (lf 1270064574955225115) (lf 13556596769) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 5436448837) (lf 130853024677926) (lf 5436448837) (lf 5436448837)) (lf 69826572574767) (lf 3473785)) (node (node (lf 12617908397) (lf 137447140933644) (lf 12617908397) (lf 12617908397)) (lf 46734814781461) (lf 113643749955258445950812216) (lf 6641602572536254922782)) (node (node (lf 1107989974220161190) (lf 2416099348) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 104575551798932480008470554) (lf 3187075) (lf 8043618184630142189620))) (node (node (node (lf 1207006484530069517) (lf 17247272980) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 2105505) (lf 91269800181786) (lf 2105505) (lf 2105505)) (lf 16443580645) (lf 3293523)) (node (node (lf 120957017759898) (lf 1157562555134066738) (lf 120957017759898) (lf 120957017759898)) (node (lf 114912858300615) (lf 13288128580) (lf 114912858300615) (lf 114912858300615)) (lf 1144046262788374734) (lf 3506559)) (node (node (lf 3288719401) (lf 108856349327372) (lf 3288719401) (lf 3288719401)) (lf 65426781003847) (lf 69827243499579) (lf 8855419032465845207080)) (node (node (lf 1531963) (lf 137447141048340) (lf 1531963) (lf 1531963)) (lf 9224371956933029675162) (lf 3195157) (lf 8855392020763685584954))) (node (node (node (lf 44531361898509) (lf 141303619682326) (lf 44531361898509) (lf 44531361898509)) (node (lf 14362984647) (lf 9076689881661633511450) (lf 14362984647) (lf 14362984647)) (lf 136905372803241) (lf 3162467)) (node (node (lf 1319071) (lf 1157560357721391178) (lf 1319071) (lf 1319071)) (node (lf 5436465225) (lf 127556905664586) (lf 5436465225) (lf 5436465225)) (lf 1675407239156768820) (lf 8043483061248158040088)) (node (node (lf 102266796671155) (lf 1099009158747635724) (lf 102266796671155) (lf 102266796671155)) (lf 1108007568621101254) (lf 8389615709) (lf 9297969755648862617644)) (node (node (lf 1126004372998078618) (lf 1071965570347876372) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16980353237) (lf 3359007) (lf 8855401037858544992332))) (node (node (node (lf 30238650343447) (lf 141303619682340) (lf 30238650343447) (lf 30238650343447)) (node (lf 1486246156383649867) (lf 16778215460) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 137454927306954) (lf 3457393)) (node (node (lf 1384489) (lf 84664140333068) (lf 1384489) (lf 1384489)) (node (lf 16174948553) (lf 135256305746036) (lf 16174948553) (lf 16174948553)) (lf 69826975031351) (lf 7822194192156302082076)) (node (node (lf 1499191) (lf 1125977980355772430) (lf 1499191) (lf 1499191)) (lf 14564384921) (lf 115457138711701987074490430) (lf 9371864818334892130348)) (node (node (lf 4228341807) (lf 11140382742) (lf 4228341807) (lf 4228341807)) (lf 14967070935) (lf 3277107) (lf 9372026971011221946454)))) (node (node (node (node (lf 1646745) (lf 141303753916428) (lf 1646745) (lf 1646745)) (node (lf 96718788214909369626001440) (lf 137447141310486) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1810649) (lf 3457353)) (node (node (lf 120409073901723) (lf 14093533217) (lf 120409073901723) (lf 120409073901723)) (node (lf 100344237589254090412032012) (lf 909818389160558630) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13503584177088541573166) (lf 3244411)) (node (node (lf 12617908397) (lf 11140382732) (lf 12617908397) (lf 12617908397)) (lf 102762974726248130400518164) (lf 136905775554777) (lf 6862999530218191224862)) (node (node (lf 3825541145) (lf 111055640641556) (lf 3825541145) (lf 3825541145)) (lf 138003542139091) (lf 3416479) (lf 9298239976024551850036))) (node (node (node (lf 25840603766799) (lf 141301337702420) (lf 25840603766799) (lf 25840603766799)) (node (lf 178125984563269) (lf 108861986488346) (lf 178125984563269) (lf 178125984563269)) (lf 66528037642281) (lf 3359067)) (node (node (lf 86441664369572614550798358) (lf 141303619682372) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 131405532717255) (lf 15972810820) (lf 131405532717255) (lf 131405532717255)) (lf 1144045712696787118) (lf 7526956208386795044880)) (node (node (lf 7583703081) (lf 945864778902454284) (lf 7583703081) (lf 7583703081)) (lf 103367511432038939215151174) (lf 13946306040904549089338) (lf 8855220876281263800364)) (node (node (lf 11585104751533025091610) (lf 13288128532) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 6241869901) (lf 3408153) (lf 9372026955618059157562))) (node (node (node (lf 10035389090458612408332) (lf 17248239642) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12101532535098593321030) (lf 1098969576328445988) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 1117020815994978472) (lf 3309923)) (node (node (lf 29140078370853) (lf 1157560358258262098) (lf 29140078370853) (lf 29140078370853)) (node (lf 7583965261) (lf 137452510462026) (lf 7583965261) (lf 7583965261)) (lf 139104664461525) (lf 7527046284777389129752)) (node (node (lf 1482805) (lf 909805195020632078) (lf 1482805) (lf 1482805)) (lf 5973401673) (lf 139105067049149) (lf 9371765739143089799212)) (node (node (lf 4094009373) (lf 1126030756914511892) (lf 4094009373) (lf 4094009373)) (lf 16980353181) (lf 3490079) (lf 9298239989218691383372))) (node (node (node (lf 47832447049751) (lf 17248337958) (lf 47832447049751) (lf 47832447049751)) (node (lf 129206509478091) (lf 909835981346619428) (lf 129206509478091) (lf 129206509478091)) (lf 7181279277) (lf 3178869)) (node (node (lf 57727649128485) (lf 115454224007180) (lf 57727649128485) (lf 57727649128485)) (node (lf 50033618231379) (lf 9002902918560800620594) (lf 50033618231379) (lf 50033618231379)) (lf 1684415537855774774) (lf 7527082315773431414812)) (node (node (lf 65424633258007) (lf 97866064740366) (lf 65424633258007) (lf 65424633258007)) (lf 16711885001) (lf 9445881521099733975230) (lf 8855419034664868462636)) (node (node (lf 8523341871) (lf 557078) (lf 8523341871) (lf 8523341871)) (lf 14967038159) (lf 3473723) (lf 9298276037806919712880)))) (node (node (node (node (lf 13490266257) (lf 10805690382) (lf 13490266257) (lf 13490266257)) (node (lf 1548473) (lf 1107996566926999574) (lf 1548473) (lf 1548473)) (lf 1777873) (lf 3244363)) (node (node (lf 119859250954395) (lf 17248977012) (lf 119859250954395) (lf 119859250954395)) (node (lf 120960239378634) (lf 108863597101106) (lf 120960239378634) (lf 120960239378634)) (lf 132507192090831) (lf 3416479)) (node (node (lf 97318524477583) (lf 13288128524) (lf 97318524477583) (lf 97318524477583)) (lf 120960776315090) (lf 9445854497302812360920) (lf 7822338308443889827870)) (node (node (lf 12416639145) (lf 135247849242644) (lf 12416639145) (lf 12416639145)) (lf 138003676356819) (lf 3547567) (lf 7896125297933001785398))) (node (node (node (lf 113811198713999) (lf 270358) (lf 113811198713999) (lf 113811198713999)) (node (lf 47834058006599) (lf 130852219371546) (lf 47834058006599) (lf 47834058006599)) (lf 1621361844068098088) (lf 3318163)) (node (node (lf 999903581619609754) (lf 1157552660871446598) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 122609439662223) (lf 111063962566726) (lf 122609439662223) (lf 122609439662223)) (lf 1153054011731607728) (lf 6641602564839673528336)) (node (node (lf 16174686383) (lf 945866977925742604) (lf 16174686383) (lf 16174686383)) (lf 135804250415303) (lf 138004481663163) (lf 7379508371979579588652)) (node (node (lf 138001528610995) (lf 15972810772) (lf 138001528610995) (lf 138001528610995)) (lf 6241820701) (lf 3162395) (lf 8855419050058031251528))) (node (node (node (lf 29139004497941) (lf 1157536165243994138) (lf 29139004497941) (lf 29139004497941)) (node (lf 128107668906183) (lf 557092) (lf 128107668906183) (lf 128107668906183)) (lf 1007723) (lf 3309929)) (node (node (lf 1368103) (lf 1157560359734657128) (lf 1368103) (lf 1368103)) (node (lf 7583965201) (lf 137453047332946) (lf 7583965201) (lf 7583965201)) (lf 1135043461982748884) (lf 9298077831044803428376)) (node (node (lf 64324987297813) (lf 9529638926) (lf 64324987297813) (lf 64324987297813)) (lf 8120901717) (lf 1153060609606779068) (lf 9297996777246626889772)) (node (node (lf 12685107357) (lf 1044919782924828694) (lf 12685107357) (lf 12685107357)) (lf 8523604059) (lf 3260709) (lf 8855419053356566134862))) (node (node (node (lf 10330573028833030774804) (lf 1157560355305472038) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 119860593524939) (lf 1126030756914511908) (lf 119860593524939) (lf 119860593524939)) (lf 8389238829) (lf 3211639)) (node (node (lf 12416524455) (lf 2416099340) (lf 12416524455) (lf 12416524455)) (node (lf 185823505596499) (lf 1071965570347876420) (lf 185823505596499) (lf 185823505596499)) (lf 140204310192311) (lf 7896125283639350624284)) (node (node (lf 105015642841255) (lf 115458251046926) (lf 105015642841255) (lf 105015642841255)) (lf 52232909905995) (lf 1056895) (lf 9372026947921477763116)) (node (node (lf 12819325087) (lf 15570108438) (lf 12819325087) (lf 12819325087)) (lf 14966972575) (lf 3440961) (lf 141300800765985))))) (node (node (node (node (node (lf 319511) (lf 10805084172) (lf 319511) (lf 319511)) (node (lf 12819226783) (lf 1071954575231434774) (lf 12819226783) (lf 12819226783)) (lf 761937) (lf 3178821)) (node (node (lf 50031738724379) (lf 13288128545) (lf 50031738724379) (lf 50031738724379)) (node (lf 5167996997) (lf 111061815083046) (lf 5167996997) (lf 5167996997)) (lf 1957999) (lf 3408249)) (node (node (lf 1417261) (lf 127550328324108) (lf 1417261) (lf 1417261)) (lf 14631485651) (lf 2039929) (lf 8855419025868775440412)) (node (node (lf 1107989974287311026) (lf 137448483930126) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 67626072694811) (lf 2105597) (lf 9298086850338686091310))) (node (node (node (lf 42334217707533) (lf 1157560353694859278) (lf 42334217707533) (lf 42334217707533)) (node (lf 2105529) (lf 1099009158747635734) (lf 2105529) (lf 2105529)) (lf 2900074) (lf 3162451)) (node (node (lf 85837127663781805736280084) (lf 1157552659529269298) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 43435743043599) (lf 134152364916786) (lf 43435743043599) (lf 43435743043599)) (lf 140203773485231) (lf 3408255)) (node (node (lf 855780697969049742) (lf 16509747212) (lf 855780697969049742) (lf 855780697969049742)) (lf 1761367) (lf 69827377979483) (lf 6641602578033813061672)) (node (node (lf 12416524441) (lf 294932) (lf 12416524441) (lf 12416524441)) (lf 138003407790235) (lf 3457297) (lf 8855355991966666555450))) (node (node (node (lf 927837191354318991) (lf 141300800765974) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 117661570236615) (lf 891797393312874522) (lf 117661570236615) (lf 117661570236615)) (lf 136904835899593) (lf 3490145)) (node (node (lf 270365) (lf 1157552661139882058) (lf 270365) (lf 270365)) (node (lf 8781650092566125297806) (lf 135253218738246) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727597867061) (lf 5829873772398985314328)) (node (node (lf 168229171789875) (lf 1071984262045827084) (lf 168229171789875) (lf 168229171789875)) (lf 999917878962176198) (lf 1144052309766652090) (lf 8043591158634331406380)) (node (node (lf 9224227824150620029082) (lf 1044932977064558612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16980353243) (lf 3473693) (lf 7896161338824648720460))) (node (node (node (lf 1243039678521868309) (lf 2105380) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1663051) (lf 15972810788) (lf 1663051) (lf 1663051)) (lf 16846282987) (lf 3244399)) (node (node (lf 11678318759) (lf 78067741605900) (lf 11678318759) (lf 11678318759)) (node (lf 14027432137) (lf 134156391448686) (lf 14027432137) (lf 14027432137)) (lf 2023543) (lf 7526983236581629083676)) (node (node (lf 134152768102578) (lf 9529753614) (lf 134152768102578) (lf 134152768102578)) (lf 14564384981) (lf 115457138711704186634747966) (lf 8043699245025388494892)) (node (node (lf 16980091053) (lf 111055640756246) (lf 16980091053) (lf 16980091053)) (lf 8523604047) (lf 3457327) (lf 9298239993616737894484)))) (node (node (node (node (lf 1384593) (lf 115459526115340) (lf 1384593) (lf 1384593)) (node (lf 466993) (lf 130849266237462) (lf 466993) (lf 466993)) (lf 1827033) (lf 3342661)) (node (node (lf 102815008792731) (lf 13557309514) (lf 102815008792731) (lf 102815008792731)) (node (lf 44535388872717) (lf 134151559610406) (lf 44535388872717) (lf 44535388872717)) (lf 62129856700463) (lf 3506553)) (node (node (lf 1441965) (lf 84666958954508) (lf 1441965) (lf 1441965)) (lf 64327135158293) (lf 113643749955258445145505848) (lf 6862963501421172195358)) (node (node (lf 8120639543) (lf 180244) (lf 8120639543) (lf 8120639543)) (lf 104576584825608357357961242) (lf 3252619) (lf 7822338320538517733428))) (node (node (node (lf 1207006484530167821) (lf 270356) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 9445588753034933305504) (lf 7305658335394219212826) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16376463589) (lf 3342675)) (node (node (lf 990895282853224602) (lf 141300800766020) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 114912858300559) (lf 13556596804) (lf 114912858300559) (lf 114912858300559)) (lf 1144046262788374702) (lf 3539327)) (node (node (lf 3288719377) (lf 111055641018380) (lf 3288719377) (lf 3288719377)) (lf 47834326425623) (lf 13946306041455445885018) (lf 9298239969427482083368)) (node (node (lf 67623924949019) (lf 11140382740) (lf 67623924949019) (lf 67623924949019)) (lf 9224371956933029609626) (lf 3227925) (lf 8855401027962940342330))) (node (node (node (lf 10035389081661512728588) (lf 141303753916438) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1646665) (lf 11140382756) (lf 1646665) (lf 1646665)) (lf 1117024664621449416) (lf 3195235)) (node (node (lf 1319069) (lf 1157562556744679498) (lf 1319069) (lf 1319069)) (node (lf 7583965263) (lf 130855440597066) (lf 7583965263) (lf 7583965263)) (lf 1675405039931916340) (lf 9297861658262689251352)) (node (node (lf 12215287987) (lf 1108019656671526924) (lf 12215287987) (lf 12215287987)) (lf 1108007568553951430) (lf 8389615677) (lf 9371756731943835041836)) (node (node (lf 1548349) (lf 1098987168514752532) (lf 1548349) (lf 1548349)) (lf 14832803997) (lf 3408159) (lf 8855419052257054507084))) (node (node (node (lf 47830836387863) (lf 141304022384676) (lf 47830836387863) (lf 47830836387863)) (node (lf 1486246157188956235) (lf 891810587452260388) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 7584178253) (lf 3482023)) (node (node (lf 26940786663461) (lf 163852) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027399313) (lf 137455329034356) (lf 14027399313) (lf 14027399313)) (lf 1684415537923154006) (lf 8855211860285916020764)) (node (node (lf 34638307680295) (lf 91268994875406) (lf 34638307680295) (lf 34638307680295)) (lf 14564368585) (lf 140204578889967) (lf 8043708252224643252268)) (node (node (lf 4228341791) (lf 891803990382395414) (lf 4228341791) (lf 4228341791)) (lf 14967070927) (lf 3309875) (lf 9150666044325327929434)))) (node (node (node (node (lf 1646761) (lf 141304022384652) (lf 1646761) (lf 1646761)) (node (lf 1564861) (lf 909835981346619414) (lf 1564861) (lf 1564861)) (lf 1810641) (lf 3490121)) (node (node (lf 102265185861787) (lf 17248698450) (lf 102265185861787) (lf 102265185861787)) (node (lf 120960239378634) (lf 9002920926362240368678) (lf 120960239378634) (lf 120960239378634)) (lf 13503521126143666798638) (lf 3277179)) (node (node (lf 1433647) (lf 909818389160312844) (lf 1433647) (lf 1433647)) (lf 134704738771155) (lf 136905775456473) (lf 8043591150937750011934)) (node (node (lf 8120639529) (lf 115454224023572) (lf 8120639529) (lf 8120639529)) (lf 121510733439131) (lf 3449251) (lf 9372026952319524274228))) (node (node (node (lf 43432789811215) (lf 141303619682324) (lf 43432789811215) (lf 43432789811215)) (node (lf 178126521434181) (lf 111061009776666) (lf 178126521434181) (lf 178126521434181)) (lf 62129453998121) (lf 3391835)) (node (node (lf 86441664369572614550798350) (lf 141303753916484) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 113813078204559) (lf 16375513156) (lf 113813078204559) (lf 113813078204559)) (lf 1974385) (lf 5829873768000938803216)) (node (node (lf 7583703057) (lf 1044943972181000204) (lf 7583703057) (lf 7583703057)) (lf 103367511432038939215052822) (lf 140204713140459) (lf 9297942734051098345516)) (node (node (lf 103916399648923) (lf 13556596756) (lf 103916399648923) (lf 103916399648923)) (lf 8389369947) (lf 3424537) (lf 8855355999663247949896))) (node (node (node (lf 11879456911) (lf 141297579491354) (lf 11879456911) (lf 11879456911)) (node (lf 12101532535098593321028) (lf 1107976775717404708) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 1117024664621220008) (lf 3342691)) (node (node (lf 160531650773029) (lf 1157562557281550418) (lf 160531650773029) (lf 160531650773029)) (node (lf 5436448785) (lf 127557442535506) (lf 5436448785) (lf 5436448785)) (lf 139104664461493) (lf 7822194189957278826520)) (node (node (lf 29140480991253) (lf 693632409685639182) (lf 29140480991253) (lf 29140480991253)) (lf 8120901719) (lf 139104664395965) (lf 7527109346167288709164)) (node (node (lf 8389107757) (lf 747682203089190934) (lf 8389107757) (lf 8389107757)) (lf 1826911) (lf 3522847) (lf 9372026965513663807564))) (node (node (node (lf 10256777044239291973655) (lf 1157522971909570598) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 129207314784459) (lf 945864778902454308) (lf 129207314784459) (lf 129207314784459)) (lf 8389533773) (lf 3277173)) (node (node (lf 10920940896786848227366) (lf 135247849226252) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1522266157846528083) (lf 8560235103986494619698) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204444672215) (lf 8043591149838238384156)) (node (node (lf 65424633159703) (lf 9530015758) (lf 65424633159703) (lf 65424633159703)) (lf 14564270233) (lf 9445881521099197104318) (lf 9298140892434703007788)) (node (node (lf 8523341855) (lf 13288128534) (lf 8523341855) (lf 8523341855)) (lf 17114587351) (lf 3522875) (lf 9372063014101892137072)))) (node (node (node (node (lf 13490266265) (lf 17248141326) (lf 13490266265) (lf 13490266265)) (node (lf 1548465) (lf 1044950569250865174) (lf 1548465) (lf 1548465)) (lf 2105561) (lf 3293515)) (node (node (lf 119859250970779) (lf 16509747233) (lf 119859250970779) (lf 119859250970779)) (node (lf 14765629642) (lf 111062620389426) (lf 14765629642) (lf 14765629642)) (lf 140203907735759) (lf 3441021)) (node (node (lf 131403519221927) (lf 13556596748) (lf 131403519221927) (lf 131403519221927)) (lf 1098999269854716114) (lf 9445854497302812229816) (lf 8855355976573503766558)) (node (node (lf 12416639129) (lf 137447140933652) (lf 12416639129) (lf 12416639129)) (lf 122610245001371) (lf 3178765) (lf 8855355989767643299894))) (node (node (node (lf 113811198828687) (lf 1318934) (lf 113811198828687) (lf 113811198828687)) (node (lf 5839069255) (lf 134150754304026) (lf 5839069255) (lf 5839069255)) (lf 1621357445551554600) (lf 3375457)) (node (node (lf 8191210140627843104910) (lf 1157555959406379078) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 131405532684431) (lf 115462009143366) (lf 131405532684431) (lf 131405532684431)) (lf 9445818464106941382832) (lf 8043555114444149587984)) (node (node (lf 11879653521) (lf 1107996566926999564) (lf 11879653521) (lf 11879653521)) (lf 122609976631495) (lf 1144052860663447770) (lf 7527082324569524437036)) (node (node (lf 138001528610971) (lf 16375513108) (lf 138001528610971) (lf 138001528610971)) (lf 6241755165) (lf 3244315) (lf 9298239987019668127816))) (node (node (node (lf 46731190542357) (lf 1157540563290570778) (lf 46731190542357) (lf 46731190542357)) (node (lf 15638012103) (lf 13288128548) (lf 15638012103) (lf 15638012103)) (lf 876619) (lf 3178861)) (node (node (lf 3691323431) (lf 1157562558757945448) (lf 3691323431) (lf 3691323431)) (node (lf 14027448525) (lf 130857453863016) (lf 14027448525) (lf 14027448525)) (lf 1135043461982748852) (lf 9371927857734559154200)) (node (node (lf 134702591025331) (lf 891790796242731022) (lf 134702591025331) (lf 134702591025331)) (lf 5973385241) (lf 1153060609204125884) (lf 9371783753541599313964)) (node (node (lf 16980091067) (lf 1107970178647539734) (lf 16980091067) (lf 16980091067)) (lf 6376087583) (lf 3309861) (lf 9150666037728258162766))) (node (node (node (lf 118759605141657) (lf 11945787425) (lf 118759605141657) (lf 118759605141657)) (node (lf 128656686547147) (lf 1126035154961088548) (lf 128656686547147) (lf 128656686547147)) (lf 1639378441600843852) (lf 3252619)) (node (node (lf 128105521160359) (lf 180236) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953392339) (lf 1098987168514752580) (lf 120410953392339) (lf 120410953392339)) (lf 139654621749462) (lf 8043699236229295472668)) (node (node (lf 135802505322675) (lf 127552879132686) (lf 135802505322675) (lf 135802505322675)) (lf 67626341195859) (lf 1056893) (lf 9298276000423524368428)) (node (node (lf 17114325179) (lf 15972810774) (lf 17114325179) (lf 17114325179)) (lf 17114587295) (lf 3473729) (lf 8657207308))))))
set_option maxRecDepth 524288 in
private def p19350 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1db22c7c465071209c229ac5350b1e1a523dec3870fd91cb62c585890f7a1fbc21c872c90430c7426e45e18bc220ec427817510ed1fa62c585890b0e1fa23fcc22b044e088c10d800b10e51fde45e800910911fce461800910a11fb659b82fc8bc3213c0b985e08933158c24c46658d26199232bc657084d1fa63fa872f08721efa3f1c52d01651f4642288728f870a1c42b47a98f4e11e43d447c184a208d2248c491091e01b23dac3890f2f119458e477d8fa21f3c23c87668ecb1db42c585870f861d56245876508f21f12398c50911391c96063805f032a01f2385c4d5085507960f280b08dc30fc42bc4435892a10d427846c585ce0f1421244bb8b0612ea34fc0d101811a6e177805a8163033c05845d7833e16722e4c40d08220a722dac36907ea0b8421241d3818e074c04380a68157032c01283bf0155169e0ac815d138916761b6807e816708ac1118b670165165e41288210a12209a028c13705ba0142295c42d08550a3e32485c8845b215445281af110101ce2ce85d680db088c20c822d0b0a162c03680b10e1501b6036842108321df414e876c80db161c2c2858b0ff207641e085890fee107c116822700da020403987e90b2e071e1ae80c70332017c147407380da162c2c280730fe60e8c20f8419063902ce0888b088143107c2098249068d01ce1bd806d014202741bd806d01022104050858b0b0a107c209822d044e086c059852b0132030403f81c70dc201743cb814b0eaa01cc3f685890b0a108420f8419082614041a682b70b370a8413e452b8446086c0e241c78b16161420f822d044e01fc2cd86e081670dec2c385850a5501b6420858b0b0e1614209822d043602f439280b30fe602145b486e100da1d542cd805d0f2e071c431852b88d614fa0e3c5870b0a162c3fc82230436149429587b50296071a2cdc5850b12162c3fb819906ca161c3fc81d907821656063828f96da029a059c5850b16107c11682270b2e16142c580b30b2a1fa402f8828816716142c5821b0826210411680bd0e4a088c05980830f6a166c3f48b690dc2017c14785250391166e2c2858b045a107c11385950b2f01fc37045958b0a162c10d8413108208b405e87250b0e1fe42c487f70af6107c20c8365033201bc3f682ff06920eb427385250b2a130c18d459583b20f042a88b630a190a3e2c385850b161fe40ec83c1018e16243fb857b098a0d742a8869b0d3e1a842ca85970b3616d432086310b92102c18a85a7051e1db413987e305a20b3436287c1003a006c39886e1032e01f23bec22b044604443be4b098efa1db2455c5890b0a2c222e1c0c90b8516de34585b6915321b441b81571151180630080a88f03162c2c28125095d169e0ec80aa8b3316642d345cd8d4a17322e1c07d0b8602aa2f5c5eb0cfb1a4c33e423f847e08da3bec58b0b0e16143be87810ff121f645b828711991e0623d87808efb162c2c2877c909f22ac427887c8efb11dc23e877c8f4b08e43d280d88fb7162c2c4810108a116a62ce85a88faf16242c384de8edb088c11585850b161f5c2c387db08f204443b64b718c0e08e2326c64d084d2c9e2138b2704d92dbe11a87a501ad2db603e85c38b861a742da466d8b3219b25b5c22b0446043230ac66f0c2917962ce85e496d3107c116822700fd2d9e210841905412d961c488c496c71a1c34e869a96c32d7c11c458d884e16343264b5f8c1e2d762ec80da8f4b177c306c63d0c1916ee2ce85ba8f4708d4303c4270c0e1a4432647558b0a162c3d185870f4a08ac111847902221d525adc1c102a52d562c283fb084917f610a850f0d1217f21d9c57d076614b42058b550ad12d662458b5788162cfc5aac6a30c7d13062c582ed098120264038809045d0a661e58298905b162c260482b905a20ac1174b538972125a5a8c27305392d3e236842a969b0d5c3004b4b8b3a192a344c5970d11180620585c30d3a1902052c6010149191e2cd864708152d2610a8b3f0bf61a8e35286a28b671a4c2d945bf8cfe16fa5a3c1af15352d160de817d02a518062e482150b36180243ac3d10abd21ce4398875045d2d0e30e86288be71a942f94b4188ce10aa2b6c57d07ce15b259fc57d0ad91f9634e85c28bff160c25d82150cda19bc2ff47858cfe1a5232fc6910cbd193e32784268e6f162c2c385850fca12343f046118b0e1cdc3c241198232207a2f1c63d0c21164e2c985e29087119c329c58b0b0a12b2315c45f1645187633f861c8bc305dc42145d98b2617822c8c4270ca6164431582fb113a0c2c442458d8b1a176406d4b3d84722cee58c86268b571a442d5462d8c7a18b259bcb37084d2ce621382fb166f194c59ac6690c552cce3298b1e9663238418588b6964b109c592814880d3028c034484f82e2213a597c653084d2cb634885d896572c942134b298b12161c113822302c6137a2cfc6910b3d2c9e586861c964b194c2f6c6690bd92c8e58d8270962b109c15286550c3e09c239bc58b0b0e2c5439b461f8c7a187a590c651163f116c2134b1d84de2c6e2c7861c96331a443034b178b1216141a184fe962b162c2c3847b08fa1e2a39bc73708ee1cd2589c0071081163e2c78b118ca2109a587c47b08fa1fc2586c67f0ca12116003800b10892c2e17e8896961306042804b0785b204d421b84ba960b108420f824504c9) (ReplayFast.packedGroup 6 0x1fd4404845d0826086c3f1864d0fe2197c23f8481050a041c613824b0492308415f84a909ba030460486110b2e1c8c01a86c2984f10c43ec480988ba2c5c326865f08fe1f66405828b10111dae3ec843308f211dc2c48421083208ac111810d052e1daa5becb7d049113be2b184ee8fb3224c21985890b0e108420c8c2708f60a5c3ec4c298706225a613c465184a2ebe5d78484984b0a1c44246558caa193243ccb1310f1308e05b80530b32174a41ac15d01b120ce41a88b1061e20ca610c41908260bfc1d442338c0e08ca60fc781103e30760008840983714244654c198cce12625fbcbf7113522062c585850456086c0948127057612b20e1c2230436070a43ac32d05f9070e44088750385305e28484ee982b11842134823856e208a609c58b0b0a0ad42564823904600044254c118616192243dc0ed01e6039c43d4c0f86160bda606c46318170a245934c09884208ac02d4c07889e2262602c607046d300e5fd84f49803122c3c54bff8a12158c5fec4f117f71a045974b2b9656051246dc8d10616236a41ac30b062220d25fcc0eb0b1616241158227020a097c22741198456089c111821b023221ca5fbc8a50ac622825fac8df0ac623725f9c489084d2fc633686aa9027149c591480b918e22ec12888ae901308ac11382230436204c405825110112fbe12887a297db12ac2bc4beb87860eba07fc0ff01d12fa609e84bc8e431c84041870297cf12e45d7848297cb0e94182443d8a1210f25f1c2a504d92f861fd82c297bf093c1254bb9850e2ee25eec30906f60c125edc16d01d1281e0048a0697b30e941834bd782ea0522408c24906d20d22407c811101e08ba5eac50908812f4e26c8544899b14242664bd185d220b25e7c37300fd28860048a20854f0a9c1364a09800e28225e6c2e304912f2e30e826e96e70e1458884270c3a18b45b94bc9864e09325e3c619178b2c6433a4bc385f22f061278327049529de53b800913d12efe3528270977b0c141818339073915062a28541040a1b825ddc5470a7e077c2af418d8342147a0c4c18d043206225dcc26f06f60c141848238976f05d45924bb584b209741ce8307060a0cfc18c842497670a1c5d6439d872a0e742124bb18a8a157c10b8578975f197c3264bad884e2d963068b8d05462d925d5c4670a552ea617184bc974f09c45a182fa974b04945d1c10101cd2e863288542973f12e421f4b9d81f6039a5cdc30f05f116962d2860e9733066410a4b978ac2150a5cac2a504852e4e12f824897231a243544b8f84be092a312c6250c892e361438b268353114c22781a917170dac28f4b898d2215aa5c3c16d01da03a25c2c509099d19263248426970706e40a84b8181d6039c05c81bf833a061a0ddc1bb037d2dfe322861504a92df61518b2696f7056c0a241bf837e08ba1eac3d503d202c25bcc2e3028220b25bbc287061a08e25bac0ed01ad2dce30282710cef0c9c33b4b6d870a092412582a3064e09c45a1860496d304940734b6584922d2e1278234967b0afc1244725849e1a9615182488c7b0c3431e469d8a1213ce327867d09e51a4e18582f88d23191c356468b849e092233fc549096e11fa33bc2a3049919d614382388cdf0a8c136466983820542324c62d05f118f659e82f88c73055406d4605870a0bf2052c0c701490ece0f883b2838f0ef40e3457f86be1c92288c5810a21143e2c0850e8a17160428540a9818e02a2053c0c7014d15a62be85688ad715f42b545678afa159a027c0cb009d14362c0850c80ab032c02a407d819201f203dc0c900f515462bf85508bef18142fb45cb8c0a172a30bc6490c7117e632486168bab19242ea45f18bf217c22d8c5f90b6116962fc85a48b4718f42d146258cde1892311c66f0c45179e33785e68c671a2c31946318d1618c2309c68b0c2518de34e86368c6b1a9431a46618cd219da32dc67f0cc1168633f85a08cb31a4c32d46558d2219d2325c6910cb1109e32a84268817192c20546458c8a102a321c64308151906320840a8c7f18fc205438b8afe0f7429383b7071502d606280b4816f031405b40538196014a43ac46b109d1a7e1fc869e8dc31614370469b81a61a6a2cec0d10b390146065805083a70ee40e9429985ce0a6239bc58710e912462488736815f033c057405b81a6016a056c0cf0159030606680c0817b033405e44bf8b1612fa25ec58b09792c1e2c18b0680ff034403f455f8b0e157a291c5890a4515e62c285788a431624290451f8b12147a28ec5890a3902fe06680be8aef16142bb45758b0a15d22b9c5850ae515c62c285708abb161c2ae455b8b0e156a2acc5870ab1175e06885d68c07093c21d4215842a102c5a586028bf717ec10a4b63842a18143014b1f865a2c361c1827116860bf2333c427161a199a24cc46109312c5619387ec961300240028818938b06bc22e8b249187118c59148bd801e0102440c5870b0a1502427c5870b0a213a43bc4db0649218e445889904a2221242fc50909e5215e1d1828290a3161c2c283a10a7d1a0633486808d2f19a434b484f874e14fa424c897065a222a414c4631629209e4138b6510bd209e1c3838310b920962c5858700da1fc429487b08ca30dec17e438b871615a431c86490d5914ce230854b163e14cc3c286508fdf19fc333476d88c2158c29a469588ee)) (q (ReplayFast.packedGroup 6 0x88c115810d0386108420982c311361064383847d0db11c1e111822b021a070c21084130586226c2c584190ee211dc36cc2970ec91a96127823689df2fec27746038bda05122c8c1c31125153e58d826a8a530a1c11a838b8c1a117c21341c38852162c2c281c3182612b415d8b091115070e0e1889a85ef10dc06b41c38e0a070a0e4c0b30b16161c6008786838702cc0e482f70716116c21481c311a212e4241828510d609fc1518b110c9a1fbc596849701ae045c43d41c38392070c17b838b08b608ac1138223043610b445888d30a961214149880e8717196c59042f785ee0e2c0e1845b0a52149c5d745298b0a162458a84fe871716142c482f709fe0c9c22d8429050a0a041bd87ec85ef070c17b80b30ac622dc149881485ef0bdc2b180b285ef116c3268be70cbe2374242842d0a9623820e1c5850b0e10a40e1853f1149070e0e1837b0392225c22d88a1071610b444c84b900da193c5978659166a0bf419382f710910e2e22d859085ef092c274860283870dec22d81c90b12161427f832703861fb446b41c38b12161427f81c90852107c209821b16260bdc1a380bd038622ac440883b0002206c15b804885ef10a4427427386621fb20e4c70705ee09cc21488510446086c0e4838b0a521fcc25c86a50a9e10b43fb46a5844608ac08685870a961c143ae45298852214417b8487162e13ca1c5c42910a20bdc24386d884e714a417b84870d4a10a4428822304361c1c0e4838b04e61b642c585870456088c3d987a708fa04343ad438b8e0e01b40fb838b08522144384806c87170c14183842910a2086c11181c905e6099c20f841908260d34273838b045a21dc0a8438b80da162c2c387b307161ec2294c5290e0e2152294c0b30852214410d82230102072420980bd05ee162c2c387290e361c8c38c85290fe51c6e10d8081082602f424384b90fe6086c11181c90b0e1b6444c871b085a152c44e472988522144384c2f7090e2c5c5fb470788522d9c37742f7983a0bda377c3a305010bde35287070dde0bdc35282bb103d1c1e42582bb10311bbe35284291826208a36cc22b044e088c10d822d09e62c5c45587d08d8310b425c88988d4b10a421084190ca70a8413f44f397ee02ca17bc009117d07ce0f980a10862108420f84190456088c17b8297110a0994143810d0ec10bde2188421083e09940f980a10842106414b8885050e162c2c387b708f21eea162c32d0c9107ce45d8009108d02862c585850842104c0ea80a103e6119c25682c50f021fe444541f383aa004c21084130586226c218880b03e607d6152888a83e7162c2c484b90fbd028605088a483ab093c05081d5058e233c22f8b7c83ab075423386530546224c22f81f283ab224c12786a503aa07ce5c6888483ab117c22d88c8820b05d427940138866004c218822b044e041421c858b0446043438287288027004c21981d503e6039c111822b021a01b41ee83610b16161c2bd8419001e02c438286c10ef61cd436c86ef01960b6c09783b703ea06640ec821483e710cc21c822304560434009806d03aa0f741b080a10b16161c2bd842108320a74382877b0e521b643b483b701c6032416986470ea61ab40f984eb0ad1004e17b801301d11c16433810b10091b0e2a188a485ef093c17b85d7049518060ac8b2a8b2f1cc4450454f91820024426454d8842106414e42f78862218a0f2c6850d4615a20eac1e5041a0752163c8cf050e22e2106cc251125079622f889283ab2c742108419052e10cc12784310b1616242c387cf165e2cd440588af04960c9c0ea88c5162e0bfc26e8c1b119907562c4858705ee303c18482c6814316242c385250ed601b422e80a10a4e152c0ea81e5041a2c74163c4dd119508362c5842108320a5c3268b190f9e01b42c485850612308427f87cd09d208e445b41e58b1616242108419053a1f4a0eac0a10ed6162c2c4847d03aa2dac3bc41d581421dac03685270a4a106420982230436075404083af039220920eac76b0142117403681d507ce07940368813115d0796143829310190756050820d058e0d84169854d0af619040ea87e503c90b1e3fd82870ff908363e1885c83cb1494127876b00da0284293854d0a9e07942a584310b12161c10682871016232c26e8c2104950836036858b0b12161c2c288af116a0a2c26e80a9184213fc38284e910f907962c5870701520a4c14588ae83ab02842a683610af60b4c323854b0ed60754050847d0ed601b4293858b0832083404981e50ee90836050854b0ed601b429385290a4a162c2c48587104a21f427487af184213743d682311169075634786ad00da1494273850d041a2cfc2438b4e814311743b5806d0a4a093c2c585890b0e16142bd841908261fd41b0859707521fc43f183dd104e19343d980810cbe11fc24082d3076a1b0c27381d50e12023c39180a109fd075606381d500521802050c57b0842104c06281f70c8e18fc35685cd167e02dc2438031058e0282361c58b0b0e104c03685890fea107c43e84e906921faa308c0b500e6102a2cbc5870b161dac21584310a4a108420c8223043611b42cb87b30392184414e87d90fa91846040858b0b0e01b412784130436092415f84a9018230243c587230d8607d41f582db006a04bc61145978b0e162c3b5842b0a4a11b4218824f0b12) (ReplayFast.packedGroup 6 0x106420f831b08260d2414688d516621c743e380750f350a3627484eb0f39005e0368b29002d094e3d084790f3d005e0f98b17002e178410d8227030e224c22f80a104a622b441c88e304e3056c595425383e601b42c585890456086c5a0889b02522fe422888990b16088c115810d09721c143a94017802e03d60368b28802f07cc10d8227162e061c07480ed00da10ac050858b0b12107c20c822302ca094c192830506f6005c227824501ea22b441c88e310de0b1c45c815b06221e9207ac41f08320c941828421052e01b4215808f0166161c115822316822f9429e889b021a02bc106875502c603d4430401783e603a407581171126117c00b8249054612a444d82710c3619945a9889884a7107c20c83250605075e3278659173d058e2c5858702c61ea42c585870e4211e438f80830e01058e3ab86eb01061c4208ac28d0dd502463718713010e1c3a047c0a10b0e1614209821b017a045404780910d8504560eb842108320a5c08a889308be02842c3841f044e058c16388b900fe20e436e805f0472182432d881710de042c2424163883e089c03f842108320a5c08a8413043602f42c3820d0dba01b42c3822b044e088c10d81631056076433487d70f2620c40ac883683b301b42c48587083e1064113822304a605aa0b1c587083e1064113822300ba017c3c981630f95075e08a88930b0e108420c8297184a1c0a08ac413043602f414781d703b21314263854d014208ac11183b7058e045437543b780da16242c3841f0832089c11184cc851f104c10d80bd016601b42c48587083e10641138223051e153426284c7076e133626f825389ba058e18e825302c50ede26184cd0102028420f8419058e22e437f83dd076e154434c8635071e0bcc41c831d061a1bea266c0a103e601b42c485870832104c1d48b1711ca0b1c26e84e918421bf2263c419044602c2262c413043602f42c385850782131404780910a8513161e08413043602f42a68227044613140b584c70cd222a2262c58b044e088c0b586f908ee1bd21e0c0a111490a3e20f822700fe0f04209821b017a020405088930b16108420c822b04460a7426684c50aa21a8414780a70152017c14586db08f2045436a450d898e1e3a26dc3310c911336209821b017a108420c829d0782020405980a1112608ac1138223022a13342a886990d4217cc14780a90516136c0aa8163028614340e087050eae07c40d9450d91260a2c050886f0216036c2ef860d047222e226dc06d0fae224c14580a111c621b4334810b11521cfa266c58b044e088c26184c702d613343a4847d0f21133623b84790e7d1206054844180a210e62cc85c684a7161c2c283a50382150a119c0ed0881041e2c58587020e1d9c3bb84770ee9041e083858b0b0e2c3c12940a18b12162c03680a1089e097c0f940d583320d9428784bb0cda1a32050c0d5113201b4050889308ca16242c3889d09ba22141848287046503560f98439162e226403680a1112611942a588a10a12193c59786590cc2110426685890b0e08ac111810d10ce03543bf44398872224c6128796887330a444941f3908a01b40f987f70872086c1138223045621ca21cc06d0fb50b0e0368b408523199c5a9406d885201b411582270446086c5898c1f10e50a36042871084a7162c2c3877c8387197c30c406d838601b444941f5965a036207ac58b0b12161c3ea87d3098e1e42036c8670e0a117c3268b2d16ea162c2c4889b00da12e407a8457113103d6036889b097207d412f889880db01b407a81f50476070c2c585890b0e161421084190fea1f843978197051a139c27f824508ae1efc3f48361118e143c346861504a60a5c3ea425385a60a1c129428d8842070c2c3858b00da03d43f085890fea02cc0fa8419051a10b414b87d510fa13a43f58591160a0a1c3f488b2851b162c2c3828d0faa161c2c4858b0fea02cc0e1842f10fa115c27482450fd50a360e1854c80db07d42c5858900da0a34217406d91361b04036859101ea0a4444d406d80da10b42c884210386106414b80f503ea226c22d858b0b120b0c5fa84390386116c2b1852710fa153a161c06d085a10840e18419052e162c2098b1707520b0c45988df050e149c3e742c38832070c2098b17075216142c484ff00da108414b845b0b160b0c293843991720b1c21c42c38b161f74122872c852316142c384290a7e0dec46140f58522309407a429191360a8c0fa845b0492093c303823511090a3612f845682131a2432140f591360a8c0fa81c30b16161c3fe8869058602cc24583e70e5e092412788af01ea097c46340f58b16161c21081c308320a5c3ea828d052216243fa819708b610c407a842f02120c2426d82370f2a182406a865b0901042626185870b12162c3fa80b30af61f9c270835d02aa191c205868f0a1a15942c6810916c50b0e44d81c30842106414b82c309161a52161c1c310d222bc44d845b0b16162416188cb085e115c12787a308fa195c32685d91632036c26582368587226c0e188af0842106414b82a308b6162c2c4842d118e0b0c23e84398e561f4c21c87a28587070c457886903ea226c22d85890b0e19342c68b1902aa1384184868b046d07d60e1889b058607d444942c3844608ac08681c30842104c161858b0b0e106436c87730fc211ec14b87c48db3))) (q (q (ReplayFast.packedGroup 6 0x2f1431347038302053a303c45f0c0e2dda380c45b1301182e305824a8dff0f0c1e5828084d70a1c13546fd800e258236ec6dd12e10b1e1638282841b0e840ea820d05051bee1e180e08cc3001c4ae460b864e1922191c965000e2562190c323082a0c82268c15901b111d622f8473850e2dc2238c6fd08e208e4307860b0bb2198423980da88e311d423880db0df6134237ecb2f0cae2dc433085d909a211f406d46fb8cc2177237ccbcb0c111bde1c1846516711bd628b84568dd7002c37544cf82da158428240a18142133a375c00912b51b76003895e856b0ad4124824d04fe089c14146db88ba261a36cc37b050a0a02345c0c90d150a4622d829089df118427745fd819217f225fc1f9097d075e22d81d687670f741d946a187961b62084c0c90211164e1668592840304c410041cd88be07322cbc3650d41153e233854e833f067c03f41d588d607522c3c2030b2d082e105858682c706ac0b141bb86d606ea0b2c1ab02c91b6618e841d05411b161e6855c8d870d84219850e891f04c425d4201891e12ea093c1390402038c09346c187e215da350c1990a1d1a7e29681f10ad11a6604186f68d2b118460c468d86860c1a345c365173119e62b184f4887302a421c80548ccf10b4289844e8c3710b42898450892b199424a44f388ba13ca2fec19906ca17f22dac5b50a3d186624384bc8c2b128425e44fd8b6e01f2114c15309fa0c1a084c58103320d94084850e84431134416410d844208a40864449889210aa2f0c249049a093c1938476836f06dc0a845b58aea2eac2bc459787f202f22c9c35507c2102a2c8c24b05c20932239c47309a1162e14082df0505086634f836d043201fa2c4c60b166a15ea2c3c3ff0ae916162358bba841b0b7c0948307041a0c122bdc30d05f5159622d864c8aa3042c06b454f8ade12b22a6c45b17cd14f606980cd0a670adc021450d8a26137a279c54b175d07de1f581f7016d1336216851308a9131e07e839d004104ee172813a898b068c0cd80e889830e1c17e44bf816606dc0c34113879202c2087c10f043e044a258c46317c50d3e09b82dd09750d2e1a7840f069512a607580e9029e054c0fd813903460584059449186de0d9c1254479867e093223bc2f9167608da212c20507ee13f42bc4421856e09fa20fc24d096212cc233816684db09b45e684be883313045e6882c843704f410d826d0491104e23482bb04fd0f1619782f8878316c430743b7878e15721cec19f01d104ee09d803d00b508be104822e87170fec1028574869312d409e882c858f0924126822787da089a161c4b909050a7e1c18ba685370e0c17d428f87a602c2146c367069909b617684be84a704940754243853e105c14d422f87f62fb2116c3ef07ea0c1a115c3a1060d089e1b481068447080c1fc80c083fb07f4060421b85c6128c09e84be841b0d9c0f9c3f501c1076625784b516f2039a0eac3a105010736143826c839707f41f98095017907262358280837713ec0c6416986d614820b3c3f7040a13f42ba416586f201fa0b1c3790a4504a61e283cb0609004e0098bb48233004c5de411580260e72088c0130375041e00986c481eb004c2da40e180261092059c013045d023e0e58217039901b60b4821d02cd004e009808f08d601b2050c62d0cf1023e050808f00db01b421540a1914a028407085270165038645280a10fc6121c009858b0b0e08ac1138223043602cc5fb80e1091a12443d981c5115621cc08c82b71089038624380b317ee01b42c585890b0e08ac10d80f502521e2c25c80e1180d03d624380b301ea2fda070c5850b1213fc243822b044e088c10d812910e603840058245111503d645280a10fc61174036858b0b12161c2c2822304361404455816d038a1e0c3d980e30972114459288a681c312440e440a1890e13cc05088a508ba16242c2822b044e088c10d84ff11560c9c439800b11162c5c3f688968143121c45285890b0a088c10d81c50142152c0598bf709fe1404299822d064e229422e80130cae109c2c985e30c5a038441283a3161503860b68327016601b42c585890456089c111821b09721234245889908a2113c076824f01c2090c439888b01c609140e440a181ea2272047c01308d2226a00bc4790f95004e4208017002616242c3822b0446023c23b847b021a1dfa047c0170026162c2c485870456088c3fa847d02221de200bc54d110a004c2c585890fa60f0405981f3112601b40478017089e1ee40ea82c311b1023e22f848b1719005e059858b0b121f4c127889308be08d4304860d0c3a2fcc13682a31086226a009c0171126041c4558013050e21e2009c017020e02cc04780a1110a07cc58b889300da162c2c48115046a19d41278013089e236a08ac38b1125041e059808f002e0284106806d1126117c2c585890b2e221444c8427089e18345a540a18842106414b81f300da16242c3822b04461f5c21584dd051a0c2458b80a103b204340578855041a058c29e814b020e04540b284eb114105962c5858704a50286449845f014222e41638b70802f005c0b2828d80da16242c3841f083220820b2c28d1126309400b85850b1213fc193816511a622d431e883682cb106420f831b08420a5c2c3822704460594419850d0f950a3610d8227030e005c04780b31126108420c8297184a) (ReplayFast.packedGroup 6 0x340aa8065011620042d785a1018e032c04683a3111a0a2c015408d905e00340aa80650b5a16cc06480c502da0c1c19380771079022e417800d02aa01942d785bf0192031c0628853011a0dec18383050b0e175c36381e1015d003606380c502a206b40068853011616f42d580930e420f243674093905e003404a85870125025641780c9018e031436385d701270c0c1848066801b054433488a3012602c404a800c8163032406380c301960314183830502ce175c1b386b10d8e149c11183f9079a0164070409382a206dc0498305079e02c2367c3cf06091b3618c8304801b032406380cb018a1b1c00686b68a4f032406386cd0d9e149c36843c387860fc407046ff952a0a4c48b41f38dfe07ca251c2e309462fa23c9c811069501060208793008902be1e780ae83e70d9c0f948858472042c5af488187860d9c1f680e084df0a24137453188ba14c226fc19b0342137a431c86b15091f4e18587d2841b11ac106450d885a1432167c42d10c508061678200883f117c5dc4419883e2da40a0841890fb003c0224533802214ca43dc25f08a921e6235852a8db3117c34c462f8c5e183c36c45e388c60a9421386490bc62e541188b26870b118c1c2487784a221ce196847690df18bc307830b0db11f1e23587c68ef711ac3bd45f38be606d2033c0c70192019a436c183024203aa435c00913d921a60048867801627b2431c51309b9218623484bc847f19343248b19047d21765648461158521560048a4c90a30cb42608465166d14be2b1852e909f05dc406484d87ee15c2425c9ff10931184502484788c62a92422c4651409210e23286569083118c56c47dd86121f72406c46110191ee61c186790f720bf23d9c157028a17c43d945b18b621eca3bfc77f028920ee56e846115b120e6565846515b920de56a8461159d1b9618586e49067056440d483181be0512415c5790a7d176e2ed80d6904f0c3426d4825800e27ea411c3f70aed208600089f288f711ec11a481f8002258a2eec5dd0ef1206e382865690330adc5e4460182ea180240bc2b7049920560008a029027001c4fc47b78f6e27e2407cbe908a1203659786810cf1202e4b388098002278a402c46b050516265bb83830b11178618685e08ffb144c27147fb8616136a3fcc51309fd0afe15f8b928fef0adc5c947f588d210aa3f9c1ff0af1107e15f8125083e094a0d2c4e509ba06940b447f1800e28623f6c00715190ad623482b48fd700044b547e988ba117c56a47e7800e29623f1c00715211f860d78a6c8fbf11ac21547dd82aa13920adc15b14f51f6e051878e8fab0a1c3ea47d9800627b217bc29302160bda3d9c30d0f65057609e842e80d3057418880688e4b1c945cf47d7820210ba034c28900d11f565b287ca839b2f1c0e647d3862226e23cfc45f0f3d1f46216813c8f9f0af415880e08f9b117c5d9479782ae1e5a38ac2870c1a187c38a82348f63055c22d87968e0f1ec438347cb88c6109a3e3c3a705011f160038a808f87042c017c293014600bc11c47c188be26da3dfc45b137904f609e8b8e8f770afc0928b69008a007412447b98c5a1a0a3dbc00112f50b1e29e82c68f6718bc30786e48f630c34379460b861a182c3ce46d984721b6417d47af800e294a3d6c007150d182e127860a8c4b001c54242ab8c4a0aaa3d4c1af15911e9e22d829302162f9a3d2ca8b085a2a3a210cac5085a2b0219ec1750cf1097612e833d04950b1e21082b7058d1e862d4840a8f2f195c59585d90f2d1df63be86568f3f116c567479d861a3012032c0c7019201921c2c385084e2c8c3168241848218123cdc6890b2d0f06532842d14d101a61e080688f2f2e1c3bc4795801227e22d2c45f050e2fba017c5a5005d1e4e1fe80bc8f23250c216894088e311c4477478f8526042c017477f8b5617a2339c29316e11796186877e81ef2c1c07b85e50ce51e3614987c08f1705640ab89be8f0f042c48a4783800a255a3c0c00913b11dfe18589be8efb17643bc472d86221cb2238c31108e11dee1d382828ef3055c06c47778a2a13fa3b9c00913e51dc60048a048ed70014384470782ae1c1a3b4c45b15691d9e0bd80ea8ecb055406c476188b6117453e42f7884e2c44326860d0cb62cb417b82348bb7176c241475d81fa039a3abc30d02ae1e9237cc38508be0a1c37c8b768eab0c3411b43c1878208e23a9c00913f51cd600489968a9f1cdc2a242f785ee120a1a4c42d085215bc1a4854e8e6300244fa472f86160c344e7472d82ba11c2395c00913311ca610380bc8e4700244f1443f84a22cb458c864b01ae1f0423d843e8dd705e407546dd8dd61b7238bc3ef17d51c5639281cc827b2e4c08080e701d206ec09e46f38c1a18b4372cbc3046d176e32d85da8bd717ac42f469984be2db20dfc0eb037e039a0fdc1f903f502262848104810b021404486e5010e1c5a044c0890d310216379878d010a1c52390c1dd015d124619c8491060507ce141858b03e507ee0fd80ea8e3f103420783248e3b105c20e83248e330c0c38c83068e3705b4122c10101d104f6122813d048a115c17184a309791c661e183248c070ce412e824a8bbb180c2ee4209841215da09ec13d08ad1c4e1e385588e0b17642f887048e1f2fa422b470980122572383c5df0bde1c1606c80ed17b60512313c38505f6)) (q (ReplayFast.packedGroup 6 0x9416b813300a9049e05480a7004a017400d86bc809701ec0f381e301a6017c3a081df0e7607bc0f486e90106031c0e785cf0baa1f9435680a9014e049c14e873d06ba03341e883cd0e7e1d0c012804b0d790d761b7837700b90a7603d81e703c607a4374807301a6017c3a08581018e087c1b0840b05b60b4c16c86bd0e7e1d2402d83d1097a0aec14e407b83ce078c069805f0e82077c39d81ef03d21ba404183b1080a0ef41dc87430e8e0fbc11780cd0e8a0dcc369806f033202d42e885b700f5034e0f381df03c61cec0f781e90dd2020c10b8411083a0d741df83b90e7e1d1c06982eb05d20b7c39e86bd0e921d042198037016e174c336834f090e122c3a785390aed0d7616481e703be078c0f486e90b02031c10e835d0b9a18fc1ab8365042b08543a2435d8e7607bc04180b7000202d203ac73b0106160406381cf0e860d74320840b0fca01cc053803500b9017e0f381df03c61cec0f781e90dd2020c2c080c7039e01d43a285db00be17043f286a30b9a18d405b80370d7a19743a1835d038e190436982cd00361cf232ec1e703be078c39d81ef03d21ba4041822f00461d1c1fb874f0bbb14b42b582a90721176e0f181e700ea1d140f486e9077a176c1b3874280bf078c0f380750e8a077c39d81e90dd2020c10e81cf014e017c19bc59d00b9017e0f181e700ea1d142c0821d045e008c3a383f70e9e017c1b282158b3a1b4a02fc1e703be078c39d852d03de07a43748083043e017c10a856a80eb079c0ef81e30e7607bc0f486e901061604063821f06ae17742e683370c7e0b2c03a4337843e078c0f381e90dd2077c39d808303de17742e8863306ae085c1de83b90e861d1c2ed840f06e60dbc369873d00de08f419b84e709d21d3c29c85748bb7079c0f181e90dd20ee43a383b10bb6033202fc0c70d5a175432380b705a200c402f45db83ce077c0f1873b03de07a43748083043e0fb41f887450e9e13a42ed856d0d5a17542eec0b7006200dc02f45db83ce078c10f8215890e122c25e8748824f0f5c1fd83ef07ea1d3c3a387450a5a13a42b440bf89a6147a031c083010e1c343a383f3017d012e0e780730b9a079c0f180630612017410e804b00fd03160f381e305920b4c03ac73f07a20a82025c37906ee0db43a5873d0e8a00642c087270b26065c3a085fb027604b439940358e7607bc041821d043e02d405b803100fe05942ce841d06a20ddc3a587450e7a01d439c805f0b0200c439d81ef010603140e7803505b61ccc32087e50152012c10a8197024e1c9a2ddc2d30c821f94054802500bf016c35e405d80ba1b4c02f874280bb018c02e86d68b7300d409780528b6b10a426e44f787960b9c06641ab86f206ac28f44ed89da15a2064c0c906ca191a0b4c4f706d60fdc0b4443b85ba10ea2c8ca5f0216247225ccac109722b0a29ec2df16a101ee037807a82d316d40b444f188c6042c14584b90bb506a621481a8897f002450144a9800e280a24ac473153512463e98ab1061e26ca244c5e5156d10f600389e28423121c2b5419387b60b2c057409186a20324048805d00be1d1c3a1873d0e920f641b885830816190c3a585bb0d12184c0cc84330d8601ec199825481230d44064809107b2064c205858304221d6c04385948327172c2dd81d300fa064c39d409186a2103c06487590e8e1d8c3ba81930b06165403e8081010616e42dd80910b32164c05f876f006200ec35f843b826e014a211c09903ba071220dc3f307f20c1a1e1c4b9092a193a07ec0f901fa02ca15ac3030e2e0c1a0c2c46b058d008e011818483e7008c0f9423380460f0a117c0231101089e01187ce841b008c106411980460ad208ac023097d04460118226821b008c25440138046004a083c023023103d6011811481c3008c08840d38046041a068c02301e9033e0118b54819b008c07040b3804602ca035c023049a0fbc2c8830309221bea014c6830cba14240148489087a10ec076824f01d2092c0b6832710bd00a628486830cba305c278832702da092c074824f0465009e117853e8047008c211841b0541008e29e883f01a6034408680cd100e01ac0118027004a00a4359402781a6033c06880230d92009c35840cd8a7a0334403453d907e000435a85dd0a7a207235ac8030d6a0a2444746b5907e0434011806b019b033435c4023819e034436580d301a21b5401186b4819b034c06680cf0d6e1b9c01186ba8d6f034c06680cf0052009c35b45dd8bba20fa35cc0d3019a033c38886e3004a1ae2363c46516191776004888888ef0c3423b45bf861a19222dec30d0f85018637486c900c21bb22d9c1570bb907e60fc807e8b5f0fc418345ad860e0c141b383f50699157e2ad855f072a0f3418245ab869a1c62290c52102d216861b88302827303a409c80ea8abb03e408e80e6876f156c1db86cd0ab9149e2bc86e107ee0c1a0fcc36d06e60c0a0c2c367079a0382065c4671751030e1f3857d026e122c5a440b18a0615d2057c269076a025632086370721024e24584bb17e215aa046c2690721022e17a838e80ef07e40c5406581ce0612006c83d02da003444a882f000e21c40048887019203144418865061a1ecc033887f0b5a06042d9889f066201da015c009110d0036006887f005620bc0ab8864805705b4006887f105e1dfc032400d905e) (q (ReplayFast.packedGroup 6 0x8c402a873909d6272a02ac5870102071a026c1e703c6006c39e82d3003e00dc06681df0e7607c4016874b06c2012c0f486e9018e073c205863f0b961a8c0298487167e13a427587450e72008c1b6807500ba1c3405380810b0d00ee16980c7010e14b40c983dd0b761d0420580310b9601cc02a80a90e1a009401d86bc806f079c0ef81e30e7607c400d873d005a1d2c1b0801f009607a437480c7043e0f441e3873f097a1d1c16984870a5a0f745c4403583ce078c00d873d005a1d2c1b0801f03d21ba406381df0e76139c01a80cd07a20f341e3804c806b1584016801f03c600d40298037085a1ff401184fe80a7087c25e40378862105427381e703be078c39d81f10ac21d2c24385590a4a13fc2b3836d0d521e6c369402d843e20b410f8033003e012c0f381e300361cf42268727005a1d3c21584bd090e1274233874100a600dc2ab85190199014e1f381e703be078c39d81f1003e07a437484e70a2e144c2b680cd0e261a9c1e887470c6e1cfc043852d0119013639f87430e8e0b4c1d9403783ce078c0f486e9018e08745c5851f03561d141a883710da601741f1819500fa16dc0628642805b087c0198217006e00b2025c1e303ce087c10b85830afa16043a4874f0e9600b40198035006f145c2ba8537085500d610f882c8067110c416402d843a085c06685550aae15dc291849b088610aa00fc1e703c6006c39e81e90dd2077c39d81cf043e1034207829d003e1cfc019802d0b0615f43a4874f07fe033c1f887410e8e026c134885b10c209ea019c40f081a079c0f1821d06b60d841aa87430e961d1426980bf06820c6a016c2d3053a0f5c06385bb081600c403980550e1a0fcc1ff83fd0e8e1d3c3a0852d015d007e0f181e703be1cec0f486e9053a103c1eb840d00361cf406381cf043e0a1400f86bd005a1c340f780330d5e00d401b840b059a0b643a08749019e0fbc3a78747097a14b4108403783c6079c0ef873b03d21ba414e840f081a1cf42be874f019e0fc41fb874101361d1411e824710b100d620783d703ce077c0f1873b043a0d6c1b083550e861d2c3a280bf07da0fdc27387470e9e14b42b44033843e01cc02a803100b500b614e83d7018e0fcc1ff83fd07f21d1c3a787410e8a14b42be81f1059a164c1aa86470bee172c35681b3015213b40a2802d0b3e17a200fc1e303ce077c39d81e90dd20a7400d873d018e073c16d801f0da60d8c019870d07e60ffc1fe83f90e8e1d3c3a087450a5a15f40f885930bee06d2019c40f07ae10340f78033006e1d0406783f50e9e1d142be806f0c2100ce05b85d30b9a166431f821300a5007e0f481e703c61ba40ef873b00361cf416d83d7018e087c019870d006a007c2e9804b0b321d2c21d80530e9204cc11087268067103c1eb83f307fe0fe40cf87470e9e1d1439c852d0afa07c41aa869109d9007e16d840f07ae10340638037006a1d042e680cf07ea1d3c3a2857d06aa18fa00dc1cf03c6079c0ef873b03d21ba4063801f00361af416580cd053a021405480250e7e00cc1eb821f009a1d3c1ff80cf0e1a1d040f780b705a2174c2cc843b0b721d2430a8732809b073c0f181e703be1cec0f486e9018e007c00d86bd0596033414e80850152009439f803307ae15f402683f307de044438687410e8a07dc02f82d10ba617343a5863f0b320d4c1ac843b0e861b4c3a484d30896058a026c1cf03c6079c0ef873b03d21ba4063801f00361af416580cd053a021405480250e7e00cc1eb87470a5a01341c882670b9101360f381df03c61cec0f8821f0c76185c2d486ad087615ac30c87488067033402680b50e1a0ff40198740816b03341eb81ef006e1d0406880cf07de1d143a787470afa14b414c863b0c6a185c039863f0d5a02d4195856885330e3c1c882f504ce0a643a140858e761ba4066829d07ae170435185cd0c6a021416a870d03de00dc05a874101a2033c1f787450e9e1d1c296856906620e3a16ac3d707e60ffc1fe87470e9e1d040f885dc810b170431a85cd0d46172c39d86e9053a0f5c06380850e8a015438683f307fe0ff43a3874f0e8215f40f8852d0ad20b441c7832908150b2e0f181e700361af400f81e90dd2073c1a8837506ee0d743a586d30332170c01282a10e7d018e0408062824f049c053401d8e1a1ccc01f8740803707a40f381e30dd2077c39d81cf042e006c369801d081e0d441ba835d0e9606642ca81278102020c05e870c803b078c0f3801b0da6007c0f486e903be073c10f80cd0d3600c400e8727032a0b2c093805c85971cec374829d0b2a029c1ac85c10e8a1734042429d8106021c38683f30e8d049e0f381e3043e0074393869b003e006c3698127053a0c9215ec635071d0a760f18195003e03341eb81e903ce1ba4063821f0986134c3a582a10b020d9439f829d08621444347864705960b543a08749058212f214ec265057a11e2093c01f063902161eb873b07f20fb4386808500ab07bc05b401f83d2079c0f186e903be1cec0e78217081a0f442aa83cd078e1cfc3a38087024e17142e387e50b6e166400f801b0dd21d0c369801d0afe1c9a00fc6e90e7e0a7439d8747010e1d0c06386bd004a0b5c00f86d311da23e43ff835f0a5a19043a7837f070215dc47a88f308d21bba00fc01f00aa04cc393429d80ba007c00d87270d7a) (ReplayFast.packedGroup 6 0x8cc29c836f06e20dcc2bb873d0e961b4c00d874917a2126c02f401b842e079c0f181e90dd20ee43a383f10a7215dc2ba84e7090e0ef43a18407086603540988733094e1c2c389401983d2079c0f186e903be1cec10e821700361cf400f804b005a1d2400e80350e9e00dc0668555079a155c1e385770a461d1c243874b086601cc00c8740806f079c0f180350e9e006c39e802d0e920b6400f81e90dd2077c0e78217082a00dc1b583790e8a1b4c04885390aea14542ac403783ce078c01b874306a200d43a7801d00361cf4016874905b2007c02581e90dd2031c10b874b086600ec323840b0c7e1a3c33885cb0c6a01343a280530aee15d424384e70976083c287405383d2079c0f186e903be1cec29285390e8e021c045404d83d2079c0f186e903be1cec0e7821706da1b4c02e81d3009a14e43a3403b83ce078c01a874f003e07a40ef82170076121c2bb85390e8e0f7c386809d017900ee0f381e300361cf401687490e9610cc01b80350e9e007400f81e90dd2077c39d81cf042e00ec3a2836d0da60174026853900a501362ba816713a6139c2cb814d0d0e271c3f281af014d00ee0f381e30e7a1d2c2198351082a0b6410b83d907c20f943a387410e1a14e4105857709ce12ac399848f0cd61a2403a850a806f079c0f180350e9e006c39e802d0e920b6400f821700460dc402683730e8a1d2c29c86d3086615dc2ba848709ce0354084813107c21ccc2558740806b079c0f1802d0e92007c00d873d0076033401a83710e9610cc0374035803e00ec06681e703c6006c39e802d0e920b6402581e90dd2077c39d81cf042e00d43a5843300a900d61a880c706d60de43a2805d07c6102c2e58126803b00dc0f381e300361cf4016874905b2007c02581e90dd2031c0ef873b039e085c01a874b010a1d3c0f8803b019a0d4428c836b06f20dc42ac874500ba14941f1864708161ab42e5856b014e122c2468083003a018a01dc01f0096079c0f1801b0e7a07a437481df0e76073c10f83d1079a0f1c39f87430e8e0d6c01d4085842e15dc2bc85550a2e033201ac0370862079c0f1801b0e7a00b400f804b03d21ba40ef821700aa1d3c01a85770aaa0334150873b0e8e021c10b85770a4a15e41b080c70e7e064c3a081c904ba2f8202ac1e703c6006c39e8361003e012c0f486e903be1cec0e7821f00aa03341e883c70e7e00ec3a3405583ce078c037874303be1cec0f8801b0e7a0d84016874905b2007c02581e90dd2031c0e78217082a01f43a2836d0da6017404283e707d61d0438680550e7213ac2fe8597026e04c434386bd0e661f9401e8063014d02160cc80c709fa190a03ec3e309d2191c356868f0ad2142c292807589861562037c1e703c6006c39e802d0e920b6400f83cd004603343a2837307c613a408486d2806f10c40f381e300361cf4016874905b2007c025821700de0f1c06680750da600d401b874f0e86008c1b887450e960f8c2748108806f078c0f3801b003e012c016806f078e033403a86d306a200dc243873d0e920b640f486e9018e077c39d81cf042e00d43a781f100fa14641b585590e8a14941f18b8880fb1d3c0f8848708621cf43a482d9018e1d2c2278199085217fc25781370d7a00f403181c680eb0d4424381e703c61cf43a482d903d21ba406381df0e76085c1bc836d0e961d1401a874f03e20f8c2748b5680df00dc21881e703c61d1c0378073890e079c0f1801b0e7a00b43a482d9003e012c0f486e903be1cec0e7821f019a0f441e6873f0e8608c41ad803b0e9e12ac399848f0ce217e412b406f83ce077c0f1873b03d21ba43a3808700361cf4016874905b2007c02580c7039e085c20a8351009a1d0c029837906da113c3a2842d05ea0f642ac863f0a4a0af2029c7430e761ba43a380870e7a1d2416c86d301221d141b581c70e9501360f381e300361cf4016874905b2007c0f486e903be073c10b8023009900de243843103ce078c00d873d005a1d2416c801f009607a437481df0e76073c10b8741006e1d1c00c83cd00460334026c74506e602443694037878e03341e38035095a10a4233844f0a32156201ac3c70a7215d4333855880331d0c1ad82d9018e0f6c323840b0ce2172c583834f03a61c9c35e801900b900b600f804b03ce078c00d873d03d21ba406381df0e76087410f802d0e960d8401a874f00a6126c24f8741059a00dc4168431009a1d1402f874707b6102c2e5833703a5017e1e385390a561562026c2cd047a0f845bf403783ce078c00d873d006a1d3c00f8053005a1d2c025821f079a008c066874506e61b4c0cc882d03d2079c0f186e9018e077c39d81cf0936128424f87330e8207b42c98b63085604b42228726806b079c0f1802d0e96007c0ef873b043e07c401b80cd105a12f42188487006a008c1b987450da60f8c2748b3f1722165a01ac21f03ce078c01a873f097a121c4168431003e00dc06681df0e7607c400d873d005a1d2c1b0804d0e8a0f8c2748b3f0d521a24287850b032e130c3938559088a2d02026c1e703c61d0c0ef873b03d21ba40e7836d0da6017402684eb0e7201543868083038d01360f885970d0a1a1c35187e50ada074c3a0853d0e8d00d600f8037019a00d40f381e3005a1d2c00d873d03d21ba40e7804d07d60f8c386874500460db43a186d300ba))))) (q (q (q (ReplayFast.packedGroup 6 0x6c35e82e50e820bbc39e82f10e9207a437480150e860ef420882c9018e077c39d821d039e085c1f383e107b60fa43a787450e8e1c3429c816902ce15dc2ba874b0e72121c273818f086607ac36185ff0d0e04c43f28733014e00e4031401b802a00640f181e703d21ba40ef873b043a073c10b802d0036100c019873d05ce0b84176873f0e821d2401280ab07ce0f841ed81370b8e1d3c3a287470b3214e40b4805102ce1d2c0188739031e018c0f580a48067085c0e7821d03d2078c0f381df0e76006400a802d00361ba400e8743077a0b240198063014e17142e386890c62188c01a8749006e1d0416f873f004a08c4189829508de0df45914037803210440f181e7043a085c1f383e107b60fa43a787450e8e1c3429c8169044615d43a5873909ce063c3614035839e07a40f381e30dd200543a183bd03be006401682170e7600cc03180a70b8a18c410e801b003a0b8c17487410e7e0f9c1ed82310e9e1d1c18a853909861c4a019c217039e08740f481e303ce077c39d8019002a00b400d840308220b2420b86e9018e00c4019874107ce0f841ed874f0e8a1d1c29c816902ce15dc3a58739090e063c0f580350e920ba4250873f08261ccc01283af025e02040524035826e10cc2ff403385be0b8c39f8749004a1104055401b803a1ba43a183bd0592031c01987490b06191420585990b9610ec00d80a680671d0c37482ed05d21cf439f8231004a23c2016c21d0dd2107400fc07f00b900763a1835f06a6085200ac01903ce078c10e80150e920bb439e801d06c62f3c369401d842e073c0f181e703be1cec0f486e900320b2400a874905e21af4174873f004a0efc20e82ed0e7a00741718741082e031c38e831d09a61d2c2c0840b0b260f6c3a282ff0e8d00762e585a90152013c00dc03100c5005600c82c903d2079c0f186e9018e160c00a87470772006c17382df0e7a1d041ed801d0e8a0d5411e86430c260954219871d09a61d2a00ec1e703c600543a3801900360b7c3a083db05ce1cf417586bd03be1cec0f486e9010e0ee42c1841d08220b2420b80c7042e007c3a583610866191c31f86710c6a0d3c243848b0e9e15dc29285530039007e0f381df03c61cec0f486e9002a1d1c00f81d30032006c16f874107b60bac35e83b90b0610741648417018e08740e7821709a602fc0b4831f09ce1d3c0f8848b03f2030c5ab80790da5007e0f381e3002a1d1c00c801b05be1d041ed82e70e7a07a437483b90b06107416480c703be1cec10e82170b821f94351864106c21d2c05f816909ce1a7c3a7401b83ce077c0f1873b03d21ba400a8747010e0ee400c82c9039e1cfc00d83db0e820b9435e8025026e10e200dc1e703c61cfc0ef873b03d21ba400a8747010e0ee42c180190592031c0e7801f0e96034c386801b0d7a009401680a9169a1d1200dc21703c6079c0ef873b03d21ba400c82c9082210742c180150e8e006c3a780870772105c06382ef05ca1cf43a08361086609a4323863f032619c431a852504020e342bb873305e6129c385831e805b160c0638025015212043f280310c8208641b286d2803f0064269871c8037079c0ef81e30e7607a437480150e8e021c1dc8019083a105c10e81f10a5a0f7400d874b09a602fc27385690d4e18dc00ec38f05e60c7a00dc3dd03ce077c0f1873b0a5a07c40f486e90772160c00c82c9018e0874069870d00361ab432380c906ae085200dc5690ad613a4275848b091a1d1439c87410e6600fc11140158032107420b81e903ce078c37481df0e76006c3a580150a4a154c29c874f03e2007439f83bf003e1d1417f831a803b0b2417582e705be1af439e8741026e10cc1f38092802b006420b8559002a090c00a82770e1500560f381e300361d2c00c8411082e07a437482170e7e0efc00e84d5005a0bfc1d480330e9e00d41b083650e7a0054369403584ce0bfc0f481e703c61ba439f83bf0b06006420e84110592031c01a834504760ab43a083e709160aaa01ac1e703be078c39d81f103d21ba439f83bf0b06006416480c709ce1c2c13c874107ce2d62019c7f50aed00b60f381e30e96160c00c841d08220b240ef873b039e085c3a2801f0e9e15dc058842b094a129c3a0873307c207b4098868b033e1b4a00fc3570b060064164841703d2079c0f186e9018e077c39d81f109d20f8c03e8b570866122c39e82e10e81007600c84170ab1006e2c18019082e134c2ac821d0032107405f84e709a6148c164841703d2079c0f186e9018e077c39d85250a7214ec215874f088e07c418d873d05e60bfc3a2835507c615a435486ad0c66191c19a83bf047a1cfc16f87408033078c0f381e90dd2077c39d821d043e00641d88401080e0ef41dc87430e8e006c3a781f1003a1d2c1b884d3019a02fc29183ef09ce10c43a0801f0e92122c59f86ab0cda12ec09a87130e4e14ec224401f806612f45a08712803b079c0ef81e30e76006c3a781f103d21ba400c83b90e8e0ef43a1822f0e8a0efc39f840908020ec40e7821f042e01ec274870d07e603341b783730da6007c3a48bd1003a10c429281e50b2d007e0cc873d0e8a13a439d81f108661b0c2fe8685026e04c435186bd0e662cfc01c848702550076389870b10c20a5a00dc1e703c607a4374801907721d1c1df873f077a1d0c10f821707e2) (ReplayFast.packedGroup 6 0x4465198a370222085410d4111843204440bd8a46844706b431c815082f700244ed4111843208a40fb8111146e088c5218a35084e0a1c327861f0cca0a9c0bd8963174a28f20bdc2a502f6126211ec10110f508a611481f7047a04f201dc60d007508f651c89d90316004c100881e846b0c9c119c16d101908c60668259040102160428152845f0024523406180c20c1a09cc2a5027108a63c08a34844f0a245b2422585122dc2111c465148508861448b1d17ba2dc210fc5490fb90806100824a83ef08640fb8a2f0012275a10dca3b0b4a28d2025c04b0c99086651982158f9a28da025c04b084d07ce5a281f28427039c074811702da1a5433b880c842303140a8420f81da039c074811702da10d2100c2010491082e0738be90c35062e1ca86cc80cf0b7c03340fb816603ec0c54207854a302a102c423013d080619c822683fb0fec2b841f9801627da0fbc00b1469079e0ab89c2826f04dc12441d784b603320d9c1af028d06ae15781b2809b0e8c026827c83470dbc1b4830281eb03d41804199953a1ea451a412b85ce0992026c2b7009902be057812b0491058e0ba816283032eec0698bb082d706b45cb416982320d0c06941638bd62dea060c621018105761cc828282770a4c11a412382a6076c0a741098216248207cc39b02c5028655d8b471465015e02b804080b7068c0d5401d9236007407380f9012205f40e38ba3030210bc0628151170606b40eb80e701da05b421489131252016c22e81d90c9a079c21f891c803b024400e80a10aba05f40da8929012205b40c080e3003a05440d680a116d2016e49388ff124620343b6837b064e0cc402d40a191fe0004474405b860e248200ec117012206040be8429029600740ae842d018a135c08f854103ae249c49189290ac6066200ec09102fa0074062811d024500760aa801d024a23fc492820108e2246a00ec42f086202440bc816b03c6078410f8429029605540c0816d003a15040fb805b049e04240fc405b81c6016c010819f02ca10740b4405b886205b4214813b00b2016c0b480970a0e063420a82a104fe1e7c0fc81fd0142240c482890d03d223ea0fec931128a23dc303893e81430284004893481430cc4050892d126607a448740a18616028434941f98f2224244a7833103f907de04880e3030205e40fc81f7004201640b48b8b0b4206320fbc0910302098c0088719069a106c1fa8042821304244808903121607dc48241098212002442e89350ff624b20ebc1d71295080600088e683fb2544406894c83ef0c2c43941f3818a06d20f8c1530a8a150c233842483df085c10f81b90336150c233852683d7157c0f18b82814b070433487c7074e029404e41e9865a1ef20ebc90703ae002449b41d7812206044a4816d120e075c4a3880d064e0cc40f441d7920e1eec0eb41e782ce079a0f4c0371281079e1c5824c83cb0f5404e41d7800223aa056c0ad07921b320e9c303029e13840d084fb0a410306307841e80b7081c01c80c10822016a0d1c19d0346053a0e3c0fd01cd06f62848bfc836b2e0c0a781790165066e0a9854502a2078c0cd80b283670ae406641ab820602ca00ac0150ab5069e2ce81a70739066622d83c2832f1594595864b02da03ac074811701da1c941484195800227e20c9c00113ed063e00389f48307001c505417b822e2e8a0b4c0e30e1d058e1c980cc80c3144c3fc8503040a1b0202ec05d00c1057e232829e82b71184297414d88be09aa09cc465163d04de1b784f6805700ac44a41338a2610b426e81e30ff904c610d80e6825f007c415412d85c612d2095c36905de0332093c30d0589048e48e800511d1035606a8af50b4e29ba088c85513bd0426004893a81ef17cc2fd40d581aa055c0ac89ce81ab056c4d440d387ee1fca068c2cf0cfe199a067c45b0585021e3818181010d03261f6834d082a0eba063c18302f602ca062c15f02c202ca061c3a517ca19a40e08b5b09b22f4c2a1820508ce08a429340bf8516153205bc24f03ad02d6306862d0dc902c621b80f6809b0e8c13e82b3055a0c14183804d06ce0f3c06640af80861ca402240a9932602a44ce40ab8156266c508830d144502ae055899706222832055c30f06162642054c32d132d029e248848915b502960f0828e8137104420e83468127094423b4091810e053a046c39b082210342cd408b87361044206830707ea166a043c07b02a50216281850103fe208a03dc1db03f604e403d4083844a2e2c21481a90282115203ec655170901ee26280b280f310a4271402b8056220a033c3cb019900ae41e802b105e16c4186806680eb0c2c43b40738246076410280ea80df00243c1406b92ee018e00089f480bf0d0c01b405586ea147a029c6290c3a2efa028c09f01320774147404f82961502026c09903fa0272016c3a3005a0c1a025cb190077187c20f402d88520e8c016403780d60c1a01ac3a1060900ce183802d83e60c12012c56f08ce12ba00fc1bd0a8e08140a9401d842e087c095401b950a006600389f6802b079c0f181e9043a1ba400c841d002a007c0f381e30032006c35e82ef0e7a00543a182eb0e7e08c417887490b060b940e7821d03be1cec0f486e9003a0ef420882c9082e031c012840b0c86172c31880a703a60c4c040874705e60eac1d6853b04fd00960f381e30032)) (q (ReplayFast.packedGroup 6 0x28c454d884717ca0c24239404d80d206745208487006a2b4c2318a6b009a2f6419f833900c603cc0eb419d833a121c01a879e833b05d4243803500d22c9421381ad0c1a018c03783a517ca027418483cf020e1a941004069845601a40ce89f88457020403181e7856e205c094c33f015e0e4c094827c831b06345358ae30f16065a0c6c1750cae2cac2f8878b134e2dec534416b85121ed201ec03d0041044e2438463106d0286243818d0d3a2034577406980d21fa409e816b0142044c0ba8bb716561f840d781e682272a7c48c8a5b02262a8a0b5cab914d62b8c0b1c7a7124d028604080a115762abc1c4876c820f29744d980898f2e2a6a034c22b00c600dc19380830112041c5768a6b15a627040348926820f018c01b8327010602240838463153e2b445668163136d041e0318037064e2cbc32684270bda1a0458c822f0402105c1ca8107079a05ac38a8a9e82d705d45eb816b09e908be127825b046e0c2408340898112118c557422b80c600dc19f83390316075e0eb82008113022454d422988c22a2c5488bff151d07c60f88a02826f1e2c40d406380c604dc114805f0df9018e0318137045225bc0438984845304dc3308063045204dc1158119130225bc01b8235012108ae08c8035130d04de00081370fb106ce42685af0ae106061d18032826f04dc1148063010e2054048816d006e0c9c08c800103e104de114818100c7018c09b811912f6000409b8063023227e209bc13712ea00044f98137826e260409b800113fd04de09b8967026e25740d981370456017c4c2422b82ea08ac4068327006d08ae1068986836704dc02f8063131205d40d9822f13161184595815712a906ce031845b0f2e255209bc809000600044f68001026e11840a2c797131d04de09b820d0002281209bc00100c627c40318230809b20cc576402d805a01341d1803708560c1419f8275026d04d619180030289034e0ab81b280ab01542284035874211ac02f822b006a034c385813484631ec44ca422f92e600ac4b4422980c61eda044cab3156e022455c420f88c6119457541f7885e2d3a0f8ca05101a27fa027c17902fa06d405981e3009d047e059811f038d05a61448bac820b117c01b8327020a132433a406380c605a20cec7cd13e9066e58887ef0a12158c277820f064e2f7c5ea41698f9a25da031c7cd00c504d608c816881f7067407d401f803e066a058c1350161008e206802281ff03fc28e4181823206020dacb45036907360e6809581e600dc19c8094839b017c23281cd13c2295c52a817504e226920e6c05f08ca27b45488601151d06a600089fc831b2b9456f880d15c5008e1e380230609051600089e081ff147c0c680fe81e70e5c36640f1800e279a015c007001603c40a2802b03ee27dc4ff89fd167a03cc12789f511fe0a240858b6e828b051407888ff01e613c20b7c7a713fd051601589fc825b2dcc037411388be0bda078c1ff13f1030e04b8113013d025619f82308057002c04a80f100562f640fb80c301070afc5c9825f0105030e078802b018604b40e68aac825b0bcc096409581e200ac06182f303fe2abc0b78a9e8057002c01581f7012a2ac455f82bf17260a8c0f84095805605140fb809511de246406f8463123a0afc4914095831e0a2404a830d04721824307861d0be206a40ab88310ead06a654e82bf1726211c3374095936a0afc5c989bd05463032015c14501e207fc292808100562abc54f8acb112202544db4145828a03c40d481eb800e23fa0d4c825031e19a40aa828903520c3444241a9800e263a0a2c0f103ee07fc0058669136e05144978229057e2e3c193893d0f3e16fa0a2c15515962abc1868293110903c600580f08027062c009820081e303c40fb814503d60afc5c9825f171e2ac4041c2b104020d0c08383950d9a0f3406980830351034e29f80d30a8907ae0a28a08839b10c40f58b4108421644060815916b905160a281f700322e4c15182b1045e041c18481cc845f2e4c15181f7057e03c40f8c841181624820f5cac3123a118c110416f828607fc06e8acb157a2e3c4fc8343123e043c12181710312042c1498750828f0cb407bc32f142503c60a2800b03fe01bc07886d9155903c607b842d0df203c20a2c1ff102503de2f2862681e32d044de846300161a644da40ef8bce17d206fc1570efa037c595409582ae0c3404a85df0bde1de406d80f101de03da04ac60d0c5a08e411b82f9012a0bea07bc145028e05bc07b409587b20ed41aa82d3012904b622f8aa117ca0c2424a40c397b20e9406181c103d607c2012c4670ade04b40124229800e285a112c46b023214ac0b440f581ea161210cca5f0232299a10bc2630de907fe0058019030a07da07ac579042e07fc2a7406780ce0d3407a4169806a08ac1d0846b0d1a0cfc0b441f7800619820c0c22b067e0e84346803508d604bc38581ea82d306041e6854502d214fa0e8c30d044903de0e880f682231e5c4d040cb869a0dac26e40838106032a037ca33045204440fb8a3700de086400485a513b908665d2845f043228f2114c1f7146e28d44ec881f0f76117c3ea8a3c843704745ce4219854a178c11f82f5164504f60808ba3027a097c5c9842d0946114a0bdc38304e5044651c811102f6276c02f822e82f705ec51b4215888a00920bdc45f0095) (q (ReplayFast.packedGroup 6 0xe435080f682571b1427140ff8086002407f89f281ef16d40b2851502560082032c86d0ece03ac43e8064813f21d417e809f01ed04b608084cd04c2082a094c24502022e8c05081a104c2203a07fc459028903c613c80c380a602e401f81be816f109c324862d061a13044e140499702012204fc4270c5a2ce418682fd065e267204cc1df03c901c6022800f01cd014e04f809903ba07ec0e2404d838a030a021c17714c6010c02680f108c6269c48981d114b901360218a6108c6269c5278a5d009a0c340c1404d890e021c0b84043890e044c0a08a63008604d402680430ec2014c3f38383000e05cc528829b12222d0c1374053834a01360898043009a1ebc15b881704920c9c1278007134a05cc07f8a50809b044c4f382b7102e0924193824f0251010e0cd804302e2021c536896714d6278c15483310d8d010e0cd82670ec2044c096819b0ec205c40898087016e06940388a7f009a0e0c14d815f00a60a8c0214071810e0cc40e683830ac61b1c3dc82a300e209343c981a707da1b7a0e6c331135a16fc53941a593d626342c489e48337066c0b880870ec206943f58331012205b4000880d12d906964c689e511fa0c34339419b822605c40cd8a61033b205c15b82490122161c299419b94c2062604382b70492010e008804282e3044c0b8805f028311ac163880a826304c40a0826c8307278c26d8a6a82e305c40bbc72302eb004c52f4173934a0c34528404d809a29c2034c069031905c63b0872314be269c531860b14b904a64f289e908ee2632089c72314bd041615b85e081ff0be459d875481e70ccc19e40df861619ca057c305051a0c1a046c3a3060a0c1c1b3834d07ea0232050c24503422e8c08084c708ae01645f440978ef600fc028c7c7074e0142041c16d021901a61d483c9012d012e133804a80c71e5c4dc405f805a2a7c0168a9b08be05a448c403d954200b6016803d009603c201ec04b005a00f402f806302e227e2031c7b3136d017e0258183005b00b40258aaf150e298438389b6805b00b4025c06900be018c02587e9084e187c04180df061a1bdc5364083938623bc1c1826e80d3004c02f8063124220e40b4406381fe012a02fc18f0095013618689aa8097013422f87cd14ba1e5c4d940438026093402180bb0f2500f600987f0805b004c5654023971e097c5c9803d0489004e02f8023002600b405784a91521008e0168023152200b425440238046004a01dc42d06320584272402d805a00ec5c7806301060c9c15f80690096028404a8ad513f2213c56740a1925223fc427892280972ad455d884f13e900ee016804b01e603fc11d810514da278c22e81770ce608841848a61060600ec10c83270141041608287e908b6117408c8aea820b042c14982f704422ebc5728acd0a9600ec57040ff805610f2079c18f0059012e0f5802d805a01a402540af84be2e4c5c78063012200f60808ba30bae00f2025cb930546018c5c78083057e04f43cf846d0a56012c48b8a990dfe2a5c01b84f2809724546058a82805b004c0258023150e04645418915052600dc545854d1519008e031802d0045012e00982670046012a04ac45f044100de0858a4e8047018c01b80910aba10640ce817902fa105c01180b3012a07dc1ca81ee812b031418c81d28097117c5418221122900ee0eb80ae8027025401d8063057e004c01d806913fe27e4231806913f200d602589f48027001c01a8a91006a27b40ba803b006a06240318a8d00262a4c2b180b701e603fc5438819101903fe03181cd152503ce5498a2d011e06bc3cc40b7909a07f41264013951a05d40318225150e1e7c54185651656004c58c8105151d00ee01d803500c62cf41278119016e001c4fc852913e902de5438529150502564f980350f8900ee01d89f3000e00d4540803b812a27fc04a8a030076025407f81d702e627d44fe8a0101e602dc138898e81ff025401a89ec80770254501803513da00ec0b989f513fa28040798a0508b62ffa079c0ff13f2118c3e5869d0c3e0c9c18388ff06f609ba01dc0af13ea27e401d87ca812b00d43f68035012a1f8a05bc06308b202da04ac095006a03cc0ba800704522a4a079c7e3000e03fc54780f3150d03fe03182b707422012079c17508c609c44d7409583ae025205bc113056e215a04ac095015f018c15b82c7102e10a419f80af07260c6413e83d10349025601a87ad006a001c026c7cd150500d601a8603009a03fc3e8823c809b00d4031842d047a2e8c122851b012900d60318035005b0adc40b802d025100d601a804c812b04840c3404d80c6106456787cd156900d602680b700d200d44f940698fee018a01ac04d006a02dc034811313b20254079418d830e02e404f40f39406281450086570426176407684d113c502de026803500d2018c4ec8a03140a27f42308b2f0426193c34080ed0cb2066c50080f3016e0802026c035009a00b40c681e7012a2aac5548a9f154e084c42180ed0bb2296c41a89b083cf063401a804d005a044c5558aa315522cbc32786810cb2066c0eb8aa6812b0254031418d827a116c026818d03af03cc0cec19d006d0136034806303ce01ba01ac04d090e01a40eb8487006a1e7c5f28309084e18344fc867513e9075e01a8a370f9a276a0cec33f0672075c031404d890e00d4034804d153e) (ReplayFast.packedGroup 6 0x1b62c880bf123901a63cb89b480a30034034812508ce01442b78ba303b10146092846717460142034c723002a1e7c034802f084e187c00482a513ea05342f182f508e901a63cf80658f2e26da028c073037d010e23382150855005600a8aa1002a29dc0088ad90f6226e200ac043001a005454e846b155a01a40088ac3123a2b143d388791581005600a8051008626c448c85bd153500560218011001a0054032406982b21c1443740158ed200543df40658f2e193409b8b1911de26cc43c878d137501463b9800d008601942ae846b074e014404b80b90eba071c07080990a89019651980151341010e3918011008629e2031c753157d0176563876d158501563b98a9c805f00244ff402381d61d7408a818c801b00343dd8023005e015441d8acb124205a4558402380aa26e400687bb00aa20ec5318aa115b2055c0cb802315ad01560068055005e021c3dd805d138226dc4e1898f041e05ea02ec055001a021c3dd805d041e018c1c1806504e6021c2c48ab880cb16244fa4063841e2bc4502882715750176043802f106e27e45698827155d0156006805f001a0adc124824f102e0c9c163845900aa1eec011805d137a26cc4dd87a711dd017623b808880ab0034024c7bb0086299a017c189033900360178abf005e003455e89b51592162455640318aba018a017c753005e0034018806f010e1c8c0248055070e016402e88291379017602e85ef01a61f2c552405d8c3e18b4120858e80ab2b541c28aea80631d4c017800d00de00c425f88510ee100c65698ad50fd207a2017c02f010e1c8c018804984a62da40b680ed00b900c60178087001a1c8c02c820f001205144f9402f801a00bc1a587530286020401880dd00aa121c092825316d21bac5d1855d022a05f407e8211039e029c190804900ca0cbc3d5878903da046c07781b080cb280c42282c4805f003401780550ea5017600489f30b66263a02cc837136e1e5c54f4055801227e45018a05027227fa024c0091436265450e8a0b065a024a017c1250eba094c2ae8049030e0454160820300d10036008800d022621740178087136a1e5c54e40458e5e2ab2006c011001a20ec391802f010e0112006c0110e4600bc043800d00b2021c02a8461165e014c59a838709820c9c02e89b10af62a6a02ecb2f0bda06bc0a484cf0a6901564e187b11555014e0888a308073270c3cb8aaa805f00340178abf002221745648a35158e0e1c13989f6805f1d4c008800d005e00845748039058a0c3458181e9149100e64ea81e9134500be017872300722b8c0b18ab880730044006803901220cb40b6800903e100e622d82c5065a041c05b830d134100be01c8abf00222e8c0908573007200342c88055158e014c4e68afd149624e4186802e80a7217402989f680ab043c2c8808f03322b1c3af8ac30ac62b2201cc00d0ea600e4008805d08b612fc122816d065a00244068055133d00e60088723007220ec0224039848a2e8c09081870e4604a421680650072008457d8af903d2291202cc021154a1e5c4de404593721e5c550400d801a01144fb8abf010e2b1c008885d09b626d41868aac80a72cbc59a864f0cfa0cc426d805913922744029872e80b30c345cd8b0115fe014e0418678808b014c008804514421c8c0048a0d120a1e9c50f4045802200340228021010e0162022c00d08b6021c022855d012205f40bc806280cb0024424804480a7014c3a94063822a0842029c00d010e0044029805d804201660048a29141e049c4cc405380a6003202ac32d058a0c340558a1504660432029c45b010e2e8c122855d024205e408a8211008b109c3168044809b01542294045814e0b141e28a02807f042c4774039956a00544de402188ba2baa006c00d00222b0c0088723001a2b645038ab50e5600560ab830d0f2e1c1422c862e80230aec0928070801b008400680110086121c42e85910c9e195c33285d901ae03b407480e7022e005415184b9092d005613f8141083a016417380f680230034243804c801b121c010885d0086164400686570022176413c80d700a603b401f80e6802300542ae8abf0b22043c21486570bb2035c06d80ed02aa035407480c700720dec59c801106120f5403c816500ba26d200ac591085203c402486570242176406b80db01da055406a80e9030e068426f821d0255004632b8b390bb20c2406d84e501a900360108591021e10a424380310aba04a45d18101048a048400680a1026a061c03f84bd025a114c228832101aa01b400881bb09f200543a786d30d7a1d143a687490e8615f41f1835f08760b741dd87a08043121c07f804d0086116c01082b9055e0114436857700ca06ac150828106f6018c0048b39084e02ac31682fd064e1dda032c39900a60a0401f83d301d602740b681ad00122c944f94045855e010c22d84270cae18342ec804505420a041bd809f00ca042406d81570e6901161cc80c28043121c141827f02820dec1cf841d01360164173804504120574263807f0042038c282415d8086116c031809f884e18b404f40a197460484122810104c6028422a8517030d01360808245026a2e8c0908be9028200fc029804d073208740d58217030d05060ae8652826b1074130805901ef067c0104063884e1834031806595ee2bcc3c6892a80730194029827d0132)))) (q (q (ReplayFast.packedGroup 6 0x2dc2034c0210c91019e0108b1080cb00842414063804211fa02fc02109090166010879c80af008432b405580421e8a029c0210c99014637980438042109a01ecb8b0b42147a016c0210b1900a60088022800b00145424021804200a40ff802b005900a63f48021000e212c08c81f88043014401480430042004408c86db08ba00f2021c02900a20834006402980a21e7c3f480290086008c00f8b4116d2157408081f3085d014602880530232218a029c45f150d014622d8a8c809f0034527400594be00ac5644001800a0002025c10b0095000600089ee80970a2c03c4049860a1c7c01d4045802616aa021c45f157900fe0a7807702a100f60028ac88077004c05740398aae00ea01ac0130b59007e00f8022802b005401140298f76008a006c00d0045009e23481808047009c0118966804f2024011c023004e2572011c027004600240098978804f001401180130325008e011802912f9008e011802912b9008e0138087004600a4035898506620a1c31e8952804700a4011897a8053001400089f700d61f340ca8023804625f400089fb0047008c3b58119006a25e2011c76b004e021c011898500d600a4013895d13020cc40488233130d00a64c2802708d626044ae83310052260c295897f0f4e00e2014c7011821008e0c980011406009c0358023000202440b68021140a27fc2b18c15042620342b2860d01da0c9c5888b2d01ae093412587ef0546093c23d849280470004501806b004e27dc23589ff005228042958023007100a605a8029027a06a201cc01d0fbd00d608c8192805b117c5304027805a1c24013402f8a26137409983b6805b0014013c80b004e25e40c98027805a009c4ba402d9042009e0138977002625f43838952804f00b409e8026805300a421340278232000447f89f5004705bc4fe401f8ee6003400a80230012009c10689ff13f2118c00f4027824a2da4233804280471dc40118011001a1e5423280090069008e00487230042051200ac00d0026005454e8773002b008c006801300e6008c006801500262b0c48e846304422ab2011c0150046094c5b4816d01da117c39185b30cae176401e4023802a00bc2318009003f23fc10389f4802f004c54e4015801a005400b8013003e26dc3968aae802f130c00680130022008c00680170026015200bc00d0026044c0ac80110042206a00ac015002e2b42011c46b07420754141858b0572019c20a80f4802f00340098ac5154e0044006820d00420044327867d001a08345778ae715da03cc50040158046009c00a8017153d009e00a8017155e00e41298b6902da03b42d987c1004d00e600a80170f3e005400b8aaf004f00340098abd0cae1764213860d1622196c48f82930f1a009a011c015002e0034009801f8e4629d200bc20d0019005600a8011153e005c00a80110fd2019200bc0150022298200ac01500b2007c00a80170042008c5528aa30f4e2462010c45b0041008e01180530cae17c42ec8797007206bc0a4816d01d203b401ec03f01ad008e00680130119007e216842b08da003400a8017085a10ac22c821b003e008c51884270b4626c43ed8918804710b4215845900a610b4215845900721c6c4e2401f80260e8c0118305060e048418b820501760d3200bc769020d00560bb800d801a00540c28017010e017a00bc017003e003400a81850f761e7c01e8ad91562061456582870212248411385df0cc6036c067815515ae086c0da401f94c6005e00f8015008a012c00681850f761e7c0248b45012205e409e855d026206d40f980b3048605540f18321014e013c14387c9002e2d82027cab909b627d2024ca9b0c0e26c2022c01f001a00540c287bb0f3e2abc09e8acd05ee247a013c10b0aa204ec566848301da093c21684b708a5007e024801580c6013c129816d002a00340088467024a021c0138ac7157a27dc198845f003e07642b08c02803f013c5b480ed002a00342338253010e2d140138113043603ec0f981b50372055400f80d906f6177c316804505f5013e00a8087004e00345618ac716662cd4340804f157a27dc198805700da2b02027cac3010e2b1c2b2865f08b611ac02884b913ee09cc1bd81c9100a0a1415c847f0a9204ba013c027002a044c006804f08ce04940ec8087097e15845b480ed04a605b419684f50cf62cb43b281250dd62d145c1811e809f003400a8113004e2da4076846704a6021c5a2821b01f606d40dc8155003e0dec06c85df0c5a0bf419781470af602a2013c015010e12fc00680150226009c3cf864d165a109c316832d00d2013a02bcb45043602440da816d02f2052c27a80b30ac2078c5d0404f80de18143ca4027802a021c089800d097e11ac0288027009e116c03a404f814a2d1402b81f2804f0cb423580a5010e2d14213864d0c5a2cb402b81f3036a013c0aa812301b203b407282fd06f607244028737004d015e08e805680eb01fc0048a2500ea283a03fc009144d01a65a28b5b0cd207040bc815501b203b4073811d01660784328809c80a3021c10d804f012100560348051002a2afc5658125156216945d18ad680f3033c0e184b080d3014400a8abf0f3e2b645658ab1040e2482028c051153a1dcc028c05100e601a2021c56f00860762039cb6901da094c0b68a5f00e316cc4da4069802a1e7c028806914bd) (ReplayFast.packedGroup 5 0x54009c013010e01e2007c013000a0024007801514be008c10d81f30049003e0098079000a05f40098ac715922b0c002800900462ccc10d880d0d2e0c9c183837b00ba056c0d6854b04222b12002c013158600142928a5f005e2b1c2b28031165a005c007816d101a0c9c183837b0b22088c02e400f805e004c52f80050a4a2b1c01880171586019c3c28565165a158c0a9814f035a055402e853106f60c14184800f01b611f4035402f8026001429280090062005c021842d0a260184017808506820d9c18c817f019a0984266805b020600fc10840438026297c012cac5123a014c55640098012004c48e801300122ab45618ac10f4e297a004c7230086002402f801f010e018c55a8ab9004a2aec48d820d00962aba031c013156a2ae44d9891b0096042c0878aaf041a02340d98abb146602b42b180a30de1017e0058a8280872acc004c043001223fa021c05f00860e8c03b4043808600440298a2a80bf017c18240438086017e184807c80870a4c02a829300861524031808900be042c534406380861524128824f05260c14044805f02160f040318267085614ec000846c80c70a4c2a4808900c612dc1818305002202540398011012a0fb4009809b089d010e04480110086187c04e8a3f060a0dec1d1807515a10276128824f05260044009830506060dec1f68075012a10b403980ca81370dac1a64095959a0e8c51d40898cb6019a008c011041a01de004809513f100463b8816b10d200244fc898f0046004405189ff182a026c3914035806a0ad2012cab30ac62adc03b850902da13bc0a7832702aa0094181405d80260174564407f8836072c01d407980622a72038c869013900c60388175002600c403f89b4806301c401880130c4901c600480318286004c04489f6804b0c2403c400f80262ab2000c0190026008c000825316d2007c0b680ed14be01c454e4001804604943ae82530002021c0be80308003004c007802300021b72007c013001e00641298125003e00540b6802503322ab400f8013002e2af40a485f1018100960c58b41004a15bc1a4822d019a0cec3bb40358026032401a4041883602f201fc21d03b6077c286803e803321a40098018801f004c00780410033006404ec01315090106434800f84a62da4092817d001e010204dc5a30f1d014e0298b2d02160a4c03e80db099601b204cc411083a011204bc2ed0979024e18b84e306d60c0a000c0030001023e0fa80528113007c4334083865e01a2040ca89151e0c2c03540218042037a03fc0210f2d01f6010867280f3008403e4077804206f203ac02104dd01ce01080d080db00845d7406b8042)) (q (ReplayFast.packedGroup 4 0x4006800f0056001418680130dee2812009c001001a001c0074011936e00144d9400f9506245401b800f0526019c02b802d00aa196c2ec806501ae0644058400f80020a4c3c3808100022a2401082930f4e00b403e806d0f4a087a004c001001a006a002c0050012269c01589c300ce0e0c30e807511dd002600089b8800b26bc00680018032000400f8013002a0006002802316d2049443e8001000a021c0118b69024a22f420d803b06f601fc0a8815501da009c151808f0c562982000c09102fa001404380410052008c5b48125000200d4023813f00122e8c41684b302ce16bc2ba4001800a2d040118b69005200043eb4009882e10441d7803a800b00240078153029e01ec002800b00e1003e00780050062007c540400f80160012004c005001600144358005003e008c00b8009010e00bc0be81790046086c05981b7007a003c08080090046086c0028087003a004421480090066026401280f8802301bc0088730805f05f40bc8009010e008c10d80b3000a1c8c0aa8161007a012404c84bd011e03b422b8263008a0fb438c400f810e05e401e80090046086c080800e804b12f40d18456802f0024080817d02f2086c059842d0a56031401c81f3026a024c236808b0199003e026809708a900160028013002e05b400740178122) (q (ReplayFast.packedGroup 2 0x1c00189a7061a0024000800480130144004400b8002000c531400780062972002c0030016013a001c001001a003c00a80110006001c0098009000a2574082898e800b00540028010802b0004006818f001d004e000800d0016003a008c013000227ea002c011061a00144fc8083001201645e08068800b) (ReplayFast.packedGroup 0 0x16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19350 : (runProg 6 (evenMask 217) (s19350,get4 s19350 0) p19350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h85 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19350 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R (R (R Z6053 u21 21) u70 70) u85 85),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1603 96),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2456 48),Z3618⟩,⟨⟨Z618,(R (R Z6452 u21 21) u85 85),Z618,Z618⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7567 u21 21) u85 85),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u54 (R Z2756 u50 50) 54),Z3855⟩,⟨⟨(R u68 Z1025 68),(R (R (R Z6922 u70 70) u75 75) u98 98),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7740 u98 98),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R (R Z3047 u115 115) u121 121),Z5161⟩,⟨⟨Z1401,(R (R Z7114 u21 21) u85 85),Z1401,Z1401⟩,Z2309,(R u48 (R u32 Z3283 32) 48),Z5508⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z6148,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1650 96),(R Z7379 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2484 112),Z3670⟩,⟨⟨Z671,(R (R Z6488 u21 21) u85 85),Z671,Z671⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R Z7636 u21 21) u85 85),(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R (R Z1976 u70 70) u98 98) u118 118)⟩,Z2822,Z3878⟩,⟨⟨Z1191,(R (R (R Z6975 u21 21) u70 70) u85 85),Z1191,Z1191⟩,(R (R Z2186 u74 74) u98 98),Z3103,Z5283⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2338,Z3375,Z5678⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z6248 u21 21) u75 75) u85 85),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u3 Z1783 3),(R (R Z7432 u21 21) u85 85),(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R (R Z2652 u50 50) u51 51),Z3759⟩,⟨⟨(R Z775 u75 75),Z6592,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z2023,(R (R Z7654 u21 21) u85 85),Z2023,Z2023⟩,(R Z2892 u118 118),Z4809⟩,⟨⟨(R u96 Z1245 96),(R Z7016 u70 70),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2227,(R Z3153 u121 121),Z5435⟩,⟨⟨Z1511,(R (R (R Z7236 u21 21) u74 74) u85 85),Z1511,Z1511⟩,(R u48 Z2364 48),Z3451,Z5785⟩⟩,⟨⟨⟨Z475,Z6340,Z475,Z475⟩,⟨(R u68 Z1863 68),(R (R (R Z7504 u21 21) u82 82) u85 85),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u49 Z2692 49),Z3813⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6704,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u112 Z2061 112),(R (R Z7675 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z2995 u121 121),Z5053⟩,⟨⟨Z1340,(R Z7066 u75 75),Z1340,Z1340⟩,(R u48 Z2259 48),Z3211,Z5464⟩,⟨⟨(R u96 Z1557 96),(R (R Z7307 u75 75) u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2406 48),Z3496,Z5833⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R (R Z6064 u70 70) u98 98),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1607 96),(R (R Z7353 u75 75) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2463 48),Z3635⟩,⟨⟨Z634,(R (R Z6458 u21 21) u85 85),Z634,Z634⟩,⟨Z1931,(R (R Z7571 u21 21) u85 85),Z1931,Z1931⟩,Z2789,Z3860⟩,⟨⟨(R u54 Z1113 54),(R (R Z6929 u70 70) u75 75),(R u54 Z1113 54),(R u54 Z1113 54)⟩,Z2136,Z3054,Z5188⟩,⟨⟨(R Z1410 u75 75),Z7150,(R Z1410 u75 75),(R Z1410 u75 75)⟩,Z2315,(R u112 (R u96 Z3309 96) 112),Z5566⟩⟩,⟨⟨⟨Z267,(R Z6176 u74 74),Z267,Z267⟩,⟨(R u96 Z1655 96),(R Z7393 u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2507 113),Z3701⟩,⟨⟨Z695,Z6524,Z695,Z695⟩,⟨Z1993,(R (R Z7641 u21 21) u85 85),Z1993,Z1993⟩,Z2829,Z3883⟩,⟨⟨(R Z1196 u85 85),(R (R (R Z6981 u21 21) u70 70) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2192,Z3109,Z5323⟩,⟨⟨(R u96 Z1457 96),(R (R Z7206 u74 74) u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2342,Z3399,Z5723⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6272 u75 75),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7449 u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2669,Z3763⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6616,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2030,(R (R Z7659 u21 21) u85 85),Z2030,Z2030⟩,Z2962,Z4906⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7025 u70 70),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R Z2238 u75 75),Z3158,Z5439⟩,⟨⟨(R Z1516 u85 85),(R (R Z7248 u74 74) u98 98),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2378 112),Z3456,Z5798⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R Z6372 u82 82),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1873,(R (R (R Z7509 u21 21) u82 82) u85 85),Z1873,Z1873⟩,(R u113 Z2719 113),Z3823⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z6889 u21 21) u70 70) u85 85),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2070 112),(R (R Z7683 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3005,Z5089⟩,⟨⟨(R (R Z1358 u74 74) u82 82),(R Z7087 u82 82),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,(R u112 Z2273 112),Z3234,Z5477⟩,⟨⟨(R u96 Z1561 96),(R (R Z7313 u75 75) u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2410 48),Z3553,Z5849⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z180 66) 68),(R Z6076 u70 70),(R u68 (R u66 Z180 66) 68),(R u68 (R u66 Z180 66) 68)⟩,⟨(R u32 Z1638 32),(R (R Z7359 u75 75) u98 98),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2474 112),Z3649⟩,⟨⟨Z648,(R (R Z6463 u21 21) u85 85),Z648,Z648⟩,⟨(R u54 Z1941 54),(R (R Z7576 u21 21) u85 85),(R u54 Z1941 54),(R u54 Z1941 54)⟩,Z2807,Z3866⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R Z6946 u70 70) u82 82),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,Z2156,Z3078,Z5213⟩,⟨⟨(R u32 Z1424 32),(R (R (R Z7178 u74 74) u75 75) u98 98),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2319,Z3324,Z5621⟩⟩,⟨⟨⟨Z300,(R Z6192 u74 74),Z300,Z300⟩,⟨Z1723,(R (R Z7423 u21 21) u85 85),Z1723,Z1723⟩,Z2628,Z3710⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z6544 u98 98),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z2010,(R (R (R Z7645 u21 21) u85 85) u98 98),Z2010,Z2010⟩,(R Z2836 u115 115),Z4733⟩,⟨⟨(R u32 Z1210 32),(R (R Z6999 u70 70) u98 98),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2205,(R Z3127 u57 57),Z5414⟩,⟨⟨(R Z1487 u21 21),(R (R (R Z7227 u21 21) u74 74) u85 85),(R Z1487 u21 21),(R Z1487 u21 21)⟩,Z2348,Z3420,Z5743⟩⟩,⟨⟨⟨Z377,(R Z6292 u75 75),Z377,Z377⟩,⟨Z1821,(R (R Z7491 u82 82) u98 98),Z1821,Z1821⟩,(R Z2676 u115 115),Z3769⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6632,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2039 48),(R (R Z7664 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z2971 u50 50) u57 57),Z4920⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z7035 u70 70),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,Z2242,Z3181,Z5445⟩,⟨⟨(R u32 Z1521 32),(R Z7264 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2388 112),Z3463,Z5809⟩⟩,⟨⟨⟨(R u3 Z520 3),(R (R Z6401 u21 21) u85 85),(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7529 u82 82) u98 98),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u54 Z2742 54),Z3831⟩,⟨⟨Z991,(R (R (R Z6907 u70 70) u74 74) u98 98),Z991,Z991⟩,⟨(R u112 Z2076 112),(R (R Z7687 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3021 u51 51) u57 57),Z5101⟩,⟨⟨Z1374,Z7098,Z1374,Z1374⟩,(R u112 Z2280 112),Z3258,Z5484⟩,⟨⟨(R u32 Z1576 32),(R Z7324 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2430 112),Z3561,Z5864⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),(R Z6108 u75 75),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1644 96),(R Z7370 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2479 112),Z3661⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z6472 u21 21) u85 85),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R Z1972 u70 70) u98 98),Z7611,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,(R Z2813 u51 51),Z3873⟩,⟨⟨Z1167,(R (R (R Z6971 u21 21) u70 70) u85 85),Z1167,Z1167⟩,Z2168,Z3092,Z5264⟩,⟨⟨(R u32 Z1432 32),(R (R Z7184 u74 74) u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2330,Z3335,Z5662⟩⟩,⟨⟨⟨Z334,(R Z6232 u74 74),Z334,Z334⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7427 u21 21) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2648,Z3739⟩,⟨⟨Z764,(R Z6568 u98 98),Z764,Z764⟩,⟨Z2018,(R (R (R Z7650 u21 21) u85 85) u98 98),Z2018,Z2018⟩,(R u54 Z2841 54),Z4769⟩,⟨⟨(R u96 Z1232 96),(R Z7005 u70 70),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2217,Z3134,Z5431⟩,⟨⟨Z1499,(R (R (R Z7231 u21 21) u74 74) u85 85),Z1499,Z1499⟩,(R u48 Z2352 48),Z3436,Z5758⟩⟩,⟨⟨⟨(R u68 Z386 68),Z6315,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1850,(R Z7500 u82 82),Z1850,Z1850⟩,Z2681,Z3793⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6660,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2047 48),(R (R Z7669 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2991,Z4962⟩,⟨⟨Z1316,(R (R Z7054 u75 75) u82 82),Z1316,Z1316⟩,(R u48 Z2249 48),(R Z3205 u118 118),Z5459⟩,⟨⟨(R u32 Z1535 32),(R (R (R Z7295 u21 21) u75 75) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2402 48),Z3488,Z5814⟩⟩,⟨⟨⟨Z581,(R Z6412 u98 98),Z581,Z581⟩,⟨Z1911,(R Z7535 u82 82),Z1911,Z1911⟩,(R u54 Z2749 54),Z3848⟩,⟨⟨(R u68 Z1021 68),(R (R Z6916 u70 70) u74 74),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7728,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3032,Z5123⟩,⟨⟨Z1388,(R (R Z7109 u21 21) u85 85),Z1388,Z1388⟩,(R u112 Z2287 112),Z3262,Z5503⟩,⟨⟨(R u96 Z1599 96),(R (R (R Z7335 u21 21) u75 75) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2434 112),Z3613,Z5871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R (R Z6054 u21 21) u70 70) u85 85),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1604 96),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2459 48),Z3619⟩,⟨⟨Z621,(R (R (R Z6453 u21 21) u85 85) u98 98),Z621,Z621⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R (R Z7568 u21 21) u85 85) u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u54 (R Z2757 u50 50) 54),Z3856⟩,⟨⟨(R u68 Z1034 68),(R (R Z6923 u70 70) u75 75),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7765 u98 98),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R (R Z3049 u115 115) u121 121),Z5163⟩,⟨⟨Z1404,(R (R Z7115 u21 21) u85 85),Z1404,Z1404⟩,Z2312,(R u48 (R u32 Z3284 32) 48),Z5540⟩⟩,⟨⟨⟨Z261,Z6156,Z261,Z261⟩,⟨(R u96 Z1651 96),(R Z7380 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2485 112),Z3675⟩,⟨⟨Z676,(R (R Z6489 u21 21) u85 85),Z676,Z676⟩,⟨Z1977,(R (R Z7637 u21 21) u85 85),Z1977,Z1977⟩,Z2823,Z3880⟩,⟨⟨Z1192,(R (R (R Z6978 u21 21) u70 70) u85 85),Z1192,Z1192⟩,(R (R Z2187 u74 74) u98 98),Z3104,Z5308⟩,⟨⟨(R u96 Z1450 96),(R Z7198 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2339,Z3378,Z5704⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6252 u75 75),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7433 u21 21) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2665,Z3760⟩,⟨⟨Z777,Z6600,Z777,Z777⟩,⟨Z2024,(R (R Z7656 u21 21) u85 85),Z2024,Z2024⟩,Z2946,Z4899⟩,⟨⟨Z1254,(R Z7019 u70 70),Z1254,Z1254⟩,Z2229,(R Z3154 u121 121),Z5436⟩,⟨⟨(R Z1513 u85 85),(R (R (R Z7237 u21 21) u74 74) u85 85),(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u112 Z2375 112),Z3452,Z5792⟩⟩,⟨⟨⟨Z478,Z6348,Z478,Z478⟩,⟨(R u68 Z1864 68),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u49 Z2693 49),Z3816⟩,⟨⟨Z967,Z6708,Z967,Z967⟩,⟨(R u112 Z2064 112),(R (R Z7676 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z2996 u121 121),Z5058⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R (R Z7070 u21 21) u85 85),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,(R u48 Z2260 48),Z3222,Z5468⟩,⟨⟨(R u96 Z1558 96),(R (R (R (R Z7308 u21 21) u75 75) u82 82) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2407 48),Z3506,Z5834⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z6068 u70 70),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1608 96),(R (R Z7354 u75 75) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2471 48),Z3637⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z6460 u21 21) u85 85),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u54 Z1934 54),(R (R Z7572 u21 21) u85 85),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2795,Z3861⟩,⟨⟨(R u54 Z1114 54),(R (R Z6930 u70 70) u75 75),(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2144,Z3073,Z5189⟩,⟨⟨(R Z1411 u75 75),Z7151,(R Z1411 u75 75),(R Z1411 u75 75)⟩,Z2316,(R u112 (R u96 Z3310 96) 112),Z5582⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R (R Z6178 u74 74) u82 82),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1656 96),(R (R (R Z7399 u21 21) u82 82) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z3703⟩,⟨⟨Z697,Z6528,Z697,Z697⟩,⟨Z1998,(R (R Z7642 u21 21) u85 85),Z1998,Z1998⟩,Z2833,Z3884⟩,⟨⟨(R Z1198 u85 85),(R Z6985 u70 70),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2199,Z3115,Z5386⟩,⟨⟨(R u96 Z1458 96),(R (R Z7213 u74 74) u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2343,Z3412,Z5732⟩⟩,⟨⟨⟨Z356,(R Z6280 u75 75),Z356,Z356⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7457,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2671,Z3764⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6620,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2032 48),(R (R Z7660 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2965,Z4912⟩,⟨⟨Z1281,(R Z7026 u70 70),Z1281,Z1281⟩,(R Z2239 u75 75),(R u54 Z3163 54),Z5440⟩,⟨⟨(R Z1517 u85 85),(R (R Z7255 u74 74) u98 98),(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u112 Z2385 112),Z3458,Z5800⟩⟩,⟨⟨⟨(R u3 Z517 3),(R Z6376 u82 82),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R Z1892 u33 33),(R (R (R Z7510 u21 21) u82 82) u85 85),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u113 Z2724 113),Z3828⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6895 u70 70),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2071 112),(R (R Z7684 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3006,Z5093⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R Z7093 u82 82),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,(R u112 Z2274 112),Z3235,Z5478⟩,⟨⟨(R u32 Z1573 32),(R (R Z7319 u75 75) u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2411 48),Z3555,Z5858⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z181 66) 68),(R Z6080 u70 70),(R u68 (R u66 Z181 66) 68),(R u68 (R u66 Z181 66) 68)⟩,⟨(R u32 Z1640 32),(R (R Z7360 u75 75) u98 98),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2475 112),Z3654⟩,⟨⟨Z654,(R (R Z6464 u21 21) u85 85),Z654,Z654⟩,⟨(R u54 Z1943 54),(R (R Z7577 u21 21) u85 85),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R Z2808 u51 51),Z3868⟩,⟨⟨(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z6947 u21 21) u70 70) u82 82) u85 85),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118)⟩,Z2158,Z3080,Z5217⟩,⟨⟨(R u32 Z1425 32),(R (R Z7179 u74 74) u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2326,Z3328,Z5623⟩⟩,⟨⟨⟨(R u3 Z307 3),(R (R Z6196 u74 74) u98 98),(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z7424 u21 21) u85 85) u98 98),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2645,Z3719⟩,⟨⟨Z737,(R Z6548 u98 98),Z737,Z737⟩,⟨Z2014,(R (R (R Z7646 u21 21) u85 85) u98 98),Z2014,Z2014⟩,(R Z2838 u115 115),Z4736⟩,⟨⟨(R u32 Z1218 32),(R (R Z7000 u70 70) u98 98),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2209,(R Z3130 u57 57),Z5418⟩,⟨⟨Z1489,(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),Z1489,Z1489⟩,(R u48 Z2349 48),Z3424,Z5748⟩⟩,⟨⟨⟨(R Z378 u4 4),(R (R Z6301 u21 21) u85 85),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1839,(R Z7493 u82 82),Z1839,Z1839⟩,(R Z2677 u115 115),Z3771⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6644,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2041 48),(R (R Z7665 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2984,Z4953⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,(R u48 Z2243 48),Z3191,Z5450⟩,⟨⟨(R u32 Z1522 32),(R Z7282 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2389 112),Z3464,Z5811⟩⟩,⟨⟨⟨Z522,(R (R Z6402 u21 21) u85 85),Z522,Z522⟩,⟨Z1899,(R (R Z7530 u82 82) u98 98),Z1899,Z1899⟩,(R u54 Z2743 54),Z3832⟩,⟨⟨Z993,(R (R Z6909 u70 70) u74 74),Z993,Z993⟩,⟨Z2083,(R Z7690 u98 98),Z2083,Z2083⟩,(R (R Z3023 u51 51) u57 57),Z5116⟩,⟨⟨Z1375,Z7099,Z1375,Z1375⟩,(R u112 Z2281 112),Z3259,Z5486⟩,⟨⟨(R u32 Z1579 32),(R (R (R Z7332 u21 21) u75 75) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2431 112),Z3589,Z5865⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z6120,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1647 96),(R Z7371 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2480 112),Z3663⟩,⟨⟨(R Z668 u69 69),(R (R Z6480 u21 21) u85 85),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u118 118),(R (R (R Z7633 u21 21) u85 85) u98 98),(R (R (R Z1973 u70 70) u98 98) u118 118),(R (R (R Z1973 u70 70) u98 98) u118 118)⟩,Z2815,Z3874⟩,⟨⟨(R Z1174 u21 21),(R (R (R (R Z6972 u21 21) u70 70) u85 85) u98 98),(R Z1174 u21 21),(R Z1174 u21 21)⟩,(R Z2183 u98 98),Z3093,Z5266⟩,⟨⟨(R u96 Z1440 96),(R (R Z7185 u74 74) u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2332,Z3337,Z5673⟩⟩,⟨⟨⟨Z335,(R Z6244 u75 75),Z335,Z335⟩,⟨Z1765,(R (R Z7428 u21 21) u85 85),Z1765,Z1765⟩,(R (R Z2649 u50 50) u51 51),Z3741⟩,⟨⟨Z765,Z6572,Z765,Z765⟩,⟨Z2019,(R (R (R Z7651 u21 21) u85 85) u98 98),Z2019,Z2019⟩,Z2865,Z4775⟩,⟨⟨(R u96 Z1235 96),(R Z7007 u70 70),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2218,Z3139,Z5432⟩,⟨⟨Z1502,(R (R (R Z7232 u21 21) u74 74) u85 85),Z1502,Z1502⟩,(R u48 Z2360 48),Z3439,Z5759⟩⟩,⟨⟨⟨(R Z403 u70 70),Z6319,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u68 Z1851 68),(R (R (R Z7501 u21 21) u82 82) u85 85),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u54 (R u49 Z2682 49) 54),Z3794⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6664,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2048 48),(R (R Z7670 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2992,Z5025⟩,⟨⟨Z1317,(R Z7055 u75 75),Z1317,Z1317⟩,(R u48 Z2253 48),(R Z3206 u118 118),Z5460⟩,⟨⟨(R u96 Z1546 96),(R (R Z7297 u75 75) u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2403 48),Z3491,Z5816⟩⟩,⟨⟨⟨(R Z590 u4 4),Z6424,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R Z1918 u97 97),(R Z7536 u82 82),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u54 Z2750 54),Z3850⟩,⟨⟨Z1022,(R (R Z6917 u70 70) u75 75),Z1022,Z1022⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7729,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3035,Z5158⟩,⟨⟨Z1395,(R (R Z7110 u21 21) u85 85),Z1395,Z1395⟩,Z2295,Z3264,Z5504⟩,⟨⟨(R u96 Z1600 96),(R (R (R Z7336 u21 21) u75 75) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2435 112),Z3614,(R Z5914 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R (R Z6056 u21 21) u70 70) u85 85),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1605 96),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2461 48),Z3620⟩,⟨⟨Z622,(R (R (R Z6456 u21 21) u85 85) u98 98),Z622,Z622⟩,⟨Z1924,(R (R Z7569 u21 21) u85 85),Z1924,Z1924⟩,(R u54 (R Z2759 u50 50) 54),Z3858⟩,⟨⟨(R Z1037 u82 82),(R (R Z6925 u70 70) u75 75),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z3051 u115 115) u121 121),Z5179⟩,⟨⟨(R Z1407 u75 75),(R (R Z7116 u21 21) u85 85),(R Z1407 u75 75),(R Z1407 u75 75)⟩,Z2313,(R u112 (R u96 Z3300 96) 112),Z5557⟩⟩,⟨⟨⟨Z262,Z6160,Z262,Z262⟩,⟨(R u96 Z1652 96),(R Z7384 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2487 112),Z3684⟩,⟨⟨Z692,(R (R Z6492 u21 21) u85 85),Z692,Z692⟩,⟨Z1989,(R (R Z7639 u21 21) u85 85),Z1989,Z1989⟩,Z2827,Z3881⟩,⟨⟨Z1193,(R (R (R Z6979 u21 21) u70 70) u85 85),Z1193,Z1193⟩,(R (R Z2188 u74 74) u98 98),Z3105,Z5309⟩,⟨⟨(R u96 Z1452 96),(R (R Z7202 u74 74) u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2340,Z3380,Z5707⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6260 u75 75),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1796,Z7440,Z1796,Z1796⟩,Z2667,Z3761⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6604,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2025,(R (R Z7657 u21 21) u85 85),Z2025,Z2025⟩,Z2958,Z4900⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7020 u70 70),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2236,(R Z3156 u121 121),Z5437⟩,⟨⟨(R Z1514 u85 85),(R Z7239 u74 74),(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u112 Z2376 112),Z3454,Z5794⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),(R (R (R Z6353 u21 21) u82 82) u85 85),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1865 u98 98),(R (R (R Z7506 u21 21) u82 82) u85 85),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u49 Z2698 49),Z3820⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6712,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u112 Z2065 112),(R (R Z7677 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z2997 u121 121),Z5060⟩,⟨⟨(R Z1356 u74 74),(R Z7082 u82 82),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u48 Z2261 48),Z3229,Z5473⟩,⟨⟨(R u96 Z1559 96),(R (R (R Z7310 u75 75) u82 82) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2408 48),Z3515,Z5837⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z178 66) 68),(R Z6072 u70 70),(R u68 (R u66 Z178 66) 68),(R u68 (R u66 Z178 66) 68)⟩,⟨(R u32 Z1628 32),(R (R Z7355 u75 75) u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2472 112),Z3639⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z6461 u21 21) u85 85),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u54 Z1936 54),(R (R Z7574 u21 21) u85 85),(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z2796,Z3862⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R Z6931 u70 70) u75 75),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2145,Z3075,Z5209⟩,⟨⟨(R Z1412 u75 75),(R (R (R Z7174 u74 74) u75 75) u82 82),(R Z1412 u75 75),(R Z1412 u75 75)⟩,Z2317,Z3318,Z5603⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z6180 u74 74) u82 82),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1657 96),(R (R Z7411 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2550 113),Z3704⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z6532,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z2004,(R (R (R Z7643 u21 21) u85 85) u98 98),Z2004,Z2004⟩,(R Z2834 u115 115),Z3885⟩,⟨⟨(R u32 Z1206 32),(R (R Z6992 u70 70) u98 98),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2203,Z3121,Z5408⟩,⟨⟨Z1466,(R (R Z7214 u74 74) u82 82),Z1466,Z1466⟩,Z2344,Z3413,Z5734⟩⟩,⟨⟨⟨Z357,(R Z6284 u75 75),Z357,Z357⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7459,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2672,Z3765⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6624,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2035 48),(R (R Z7661 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z2968 u50 50) u57 57),Z4916⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R Z7031 u70 70),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R Z2240 u75 75),(R u54 Z3166 54),Z5441⟩,⟨⟨(R Z1518 u85 85),(R Z7261 u74 74),(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R u112 Z2386 112),Z3460,Z5803⟩⟩,⟨⟨⟨Z518,(R Z6392 u82 82),Z518,Z518⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z7511 u21 21) u82 82) u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R (R Z2731 u85 85) u118 118),Z3829⟩,⟨⟨Z989,(R (R Z6902 u70 70) u74 74),Z989,Z989⟩,⟨(R u112 Z2073 112),(R (R Z7685 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3018,Z5095⟩,⟨⟨Z1360,(R Z7094 u82 82),Z1360,Z1360⟩,(R u112 Z2275 112),Z3236,Z5480⟩,⟨⟨(R u32 Z1574 32),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2428 112),Z3559,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z182 66) 68),(R Z6096 u70 70),(R u68 (R u66 Z182 66) 68),(R u68 (R u66 Z182 66) 68)⟩,⟨(R u32 Z1642 32),(R (R Z7361 u75 75) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2477 112),Z3656⟩,⟨⟨Z660,(R (R Z6465 u21 21) u85 85),Z660,Z660⟩,⟨Z1946,(R Z7589 u98 98),Z1946,Z1946⟩,(R Z2809 u51 51),Z3869⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z6959 u21 21) u70 70) u85 85),(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,Z2162,Z3081,Z5236⟩,⟨⟨(R u32 Z1430 32),(R (R Z7180 u74 74) u75 75),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2327,Z3331,Z5648⟩⟩,⟨⟨⟨Z308,(R Z6208 u74 74),Z308,Z308⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7425 u21 21) u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2646,Z3733⟩,⟨⟨Z747,(R Z6560 u98 98),Z747,Z747⟩,⟨Z2015,(R (R (R Z7648 u21 21) u85 85) u98 98),Z2015,Z2015⟩,(R Z2839 u115 115),Z4742⟩,⟨⟨(R u32 Z1219 32),(R Z7002 u70 70),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2210,(R Z3131 u57 57),Z5427⟩,⟨⟨(R Z1490 u21 21),(R (R (R Z7229 u21 21) u74 74) u85 85),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u48 Z2350 48),Z3433,Z5749⟩⟩,⟨⟨⟨(R Z379 u4 4),(R (R Z6304 u21 21) u85 85),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R Z1843 u4 4),(R Z7498 u82 82),(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R Z2678 u115 115),Z3773⟩,⟨⟨Z894,Z6648,Z894,Z894⟩,⟨(R u48 Z2044 48),(R (R Z7666 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2989,Z4957⟩,⟨⟨Z1307,(R Z7045 u74 74),Z1307,Z1307⟩,(R u48 Z2247 48),Z3194,Z5453⟩,⟨⟨(R u32 Z1533 32),(R Z7289 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2390 112),Z3465,Z5812⟩⟩,⟨⟨⟨Z531,(R (R Z6404 u21 21) u85 85),Z531,Z531⟩,⟨Z1900,(R Z7531 u82 82),Z1900,Z1900⟩,(R u54 Z2744 54),Z3842⟩,⟨⟨Z1002,(R (R Z6910 u70 70) u74 74),Z1002,Z1002⟩,⟨Z2084,Z7702,Z2084,Z2084⟩,(R (R Z3025 u51 51) u57 57),Z5118⟩,⟨⟨Z1376,(R (R Z7107 u21 21) u85 85),Z1376,Z1376⟩,(R u112 Z2285 112),Z3260,Z5499⟩,⟨⟨(R u32 Z1581 32),(R (R (R (R Z7333 u21 21) u75 75) u85 85) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2432 112),Z3594,Z5869⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),(R (R Z6122 u21 21) u85 85),(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1648 96),(R Z7375 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2481 112),Z3665⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6484 u21 21) u85 85),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1974 u70 70) u118 118),(R (R Z7634 u21 21) u85 85),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,Z2816,Z3875⟩,⟨⟨Z1180,(R (R (R Z6973 u21 21) u70 70) u85 85),Z1180,Z1180⟩,(R (R Z2184 u74 74) u98 98),Z3099,Z5278⟩,⟨⟨(R u96 Z1444 96),(R (R Z7186 u74 74) u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2333,Z3339,Z5674⟩⟩,⟨⟨⟨Z336,(R (R (R Z6245 u21 21) u75 75) u85 85),Z336,Z336⟩,⟨Z1770,(R (R Z7430 u21 21) u85 85),Z1770,Z1770⟩,(R (R Z2650 u50 50) u51 51),Z3756⟩,⟨⟨(R Z773 u75 75),Z6580,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z2021,(R (R Z7652 u21 21) u85 85),Z2021,Z2021⟩,(R Z2890 u118 118),Z4800⟩,⟨⟨(R u96 Z1236 96),(R Z7009 u70 70),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2223,Z3151,Z5433⟩,⟨⟨Z1505,(R (R (R Z7234 u21 21) u74 74) u85 85),Z1505,Z1505⟩,(R u48 Z2361 48),Z3441,Z5779⟩⟩,⟨⟨⟨Z471,Z6320,Z471,Z471⟩,⟨Z1852,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z1852,Z1852⟩,(R u54 (R u49 Z2686 49) 54),Z3799⟩,⟨⟨Z936,Z6668,Z936,Z936⟩,⟨(R u48 Z2050 48),(R (R Z7672 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z2993 u121 121),Z5027⟩,⟨⟨Z1327,(R (R (R Z7056 u21 21) u75 75) u85 85),Z1327,Z1327⟩,(R u48 Z2254 48),(R Z3208 u118 118),Z5462⟩,⟨⟨(R u96 Z1548 96),(R Z7301 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2404 48),Z3493,Z5828⟩⟩,⟨⟨⟨(R Z591 u4 4),Z6444,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7563 u82 82),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u54 Z2754 54),Z3852⟩,⟨⟨(R u68 Z1023 68),(R (R (R Z6918 u70 70) u75 75) u82 82),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7737 u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3044,Z5159⟩,⟨⟨Z1397,(R (R Z7111 u21 21) u85 85),Z1397,Z1397⟩,Z2306,(R u48 (R u32 Z3274 32) 48),Z5505⟩,⟨⟨(R u96 Z1601 96),(R (R (R Z7337 u21 21) u75 75) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2436 112),Z3616,Z5922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R (R Z6062 u70 70) u98 98),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1606 96),(R Z7349 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2462 48),Z3632⟩,⟨⟨Z628,(R (R Z6457 u21 21) u85 85),Z628,Z628⟩,⟨(R u54 Z1930 54),(R (R Z7570 u21 21) u85 85),(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2787,Z3859⟩,⟨⟨Z1095,(R (R Z6926 u70 70) u75 75),Z1095,Z1095⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3052,Z5183⟩,⟨⟨(R Z1409 u75 75),(R (R Z7117 u21 21) u85 85),(R Z1409 u75 75),(R Z1409 u75 75)⟩,Z2314,(R u112 (R u96 Z3306 96) 112),Z5564⟩⟩,⟨⟨⟨Z263,Z6164,Z263,Z263⟩,⟨(R u96 Z1654 96),(R Z7392 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3697⟩,⟨⟨Z694,Z6512,Z694,Z694⟩,⟨Z1990,(R (R Z7640 u21 21) u85 85),Z1990,Z1990⟩,Z2828,Z3882⟩,⟨⟨(R Z1195 u85 85),(R (R (R Z6980 u21 21) u70 70) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2189,Z3108,Z5314⟩,⟨⟨(R u96 Z1456 96),(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2341,Z3395,Z5721⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6264 u75 75),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7444 u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2668,Z3762⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6608,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2027,(R (R Z7658 u21 21) u85 85),Z2027,Z2027⟩,Z2959,Z4904⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7023 u70 70),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R Z2237 u75 75),(R Z3157 u121 121),Z5438⟩,⟨⟨Z1515,(R Z7242 u74 74),Z1515,Z1515⟩,(R u112 Z2377 112),Z3455,Z5796⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),(R (R (R Z6356 u21 21) u82 82) u85 85),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1871,(R (R (R Z7508 u21 21) u82 82) u85 85),Z1871,Z1871⟩,(R u113 Z2718 113),Z3821⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6887 u70 70) u82 82),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2067 112),(R (R Z7682 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2999,Z5064⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R (R (R Z7083 u21 21) u82 82) u85 85),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,(R u112 Z2269 112),Z3233,Z5476⟩,⟨⟨(R u96 Z1560 96),(R (R Z7312 u75 75) u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2409 48),Z3540,Z5848⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z179 66) 68),(R Z6074 u70 70),(R u68 (R u66 Z179 66) 68),(R u68 (R u66 Z179 66) 68)⟩,⟨(R u32 Z1636 32),(R (R Z7358 u75 75) u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2473 112),Z3641⟩,⟨⟨Z647,(R (R Z6462 u21 21) u85 85),Z647,Z647⟩,⟨Z1937,(R (R Z7575 u21 21) u85 85),Z1937,Z1937⟩,Z2797,Z3863⟩,⟨⟨(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R (R Z6936 u70 70) u98 98),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118)⟩,Z2146,Z3077,Z5211⟩,⟨⟨(R u32 Z1420 32),(R (R (R (R Z7176 u21 21) u74 74) u75 75) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2318,Z3322,Z5618⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R Z6185 u21 21) u74 74) u85 85),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1658 96),Z7414,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R (R Z2574 u82 82) u98 98) u118 118),Z3706⟩,⟨⟨(R Z720 u74 74),(R Z6540 u98 98),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z2007,(R (R (R Z7644 u21 21) u85 85) u98 98),Z2007,Z2007⟩,(R Z2835 u115 115),Z3886⟩,⟨⟨(R u32 Z1209 32),(R (R Z6993 u70 70) u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2204,(R Z3126 u57 57),Z5413⟩,⟨⟨Z1485,(R (R (R Z7215 u21 21) u74 74) u85 85),Z1485,Z1485⟩,Z2345,Z3415,Z5739⟩⟩,⟨⟨⟨(R Z375 u4 4),(R Z6288 u75 75),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1818,(R (R (R Z7489 u21 21) u82 82) u85 85),Z1818,Z1818⟩,(R Z2675 u115 115),Z3767⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6628,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2038 48),(R (R Z7663 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z2970 u50 50) u57 57),Z4919⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R Z7034 u70 70),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,(R Z2241 u75 75),(R u54 Z3167 54),Z5442⟩,⟨⟨Z1519,(R Z7262 u74 74),Z1519,Z1519⟩,(R u112 Z2387 112),Z3462,Z5807⟩⟩,⟨⟨⟨Z519,(R Z6400 u82 82),Z519,Z519⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7513 u82 82),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u54 Z2737 54),Z3830⟩,⟨⟨Z990,(R (R (R (R Z6905 u21 21) u70 70) u74 74) u85 85),Z990,Z990⟩,⟨(R u112 Z2074 112),(R (R Z7686 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3020 u51 51) u57 57),Z5098⟩,⟨⟨Z1371,(R (R Z7095 u21 21) u85 85),Z1371,Z1371⟩,(R u112 Z2279 112),Z3248,Z5483⟩,⟨⟨(R u32 Z1575 32),(R Z7323 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2429 112),Z3560,Z5863⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),(R Z6100 u70 70),(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,⟨(R u96 Z1643 96),(R Z7362 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2478 112),Z3658⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z6468 u21 21) u85 85),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1971 u98 98) u118 118),Z7609,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R Z2810 u51 51),Z3870⟩,⟨⟨Z1148,(R Z6963 u70 70),Z1148,Z1148⟩,Z2165,Z3086,Z5242⟩,⟨⟨(R u32 Z1431 32),(R (R Z7181 u74 74) u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2328,Z3333,Z5649⟩⟩,⟨⟨⟨Z309,(R Z6224 u74 74),Z309,Z309⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7426 u21 21) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2647,Z3735⟩,⟨⟨Z748,(R Z6564 u98 98),Z748,Z748⟩,⟨Z2016,(R (R (R Z7649 u21 21) u85 85) u98 98),Z2016,Z2016⟩,Z2840,Z4751⟩,⟨⟨(R u32 Z1221 32),(R Z7003 u70 70),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2214,Z3133,Z5429⟩,⟨⟨Z1498,(R (R (R Z7230 u21 21) u74 74) u85 85),Z1498,Z1498⟩,(R u48 Z2351 48),Z3434,Z5757⟩⟩,⟨⟨⟨(R u68 Z385 68),(R Z6312 u98 98),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R Z1844 u4 4),(R Z7499 u82 82),(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R Z2679 u115 115),Z3774⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6652,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2045 48),(R (R Z7667 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2990,Z4959⟩,⟨⟨Z1315,(R Z7053 u75 75),Z1315,Z1315⟩,(R u48 Z2248 48),Z3203,Z5455⟩,⟨⟨(R u32 Z1534 32),(R Z7294 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2401,Z3467,Z5813⟩⟩,⟨⟨⟨(R Z535 u9 9),Z6408,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1905,(R Z7532 u82 82),Z1905,Z1905⟩,(R u54 Z2748 54),Z3847⟩,⟨⟨(R Z1014 u4 4),(R (R Z6915 u70 70) u74 74),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7712,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3031,Z5122⟩,⟨⟨Z1380,(R (R (R Z7108 u21 21) u85 85) u98 98),Z1380,Z1380⟩,(R u112 Z2286 112),Z3261,Z5501⟩,⟨⟨(R u32 Z1582 32),(R (R (R Z7334 u21 21) u75 75) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2433 112),Z3596,Z5870⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R (R Z6124 u21 21) u85 85),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1649 96),(R Z7377 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2482 112),Z3668⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z6485 u21 21) u85 85),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R Z7635 u21 21) u85 85),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,Z2821,Z3876⟩,⟨⟨Z1181,(R (R (R Z6974 u21 21) u70 70) u85 85),Z1181,Z1181⟩,(R Z2185 u74 74),Z3101,Z5281⟩,⟨⟨(R u96 Z1445 96),(R (R Z7187 u74 74) u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2336,Z3372,Z5676⟩⟩,⟨⟨⟨Z346,(R (R (R Z6246 u21 21) u75 75) u85 85),Z346,Z346⟩,⟨(R u3 Z1774 3),(R (R Z7431 u21 21) u85 85),(R u3 Z1774 3),(R u3 Z1774 3)⟩,(R (R Z2651 u50 50) u51 51),Z3758⟩,⟨⟨Z774,Z6588,Z774,Z774⟩,⟨Z2022,(R (R Z7653 u21 21) u85 85),Z2022,Z2022⟩,Z2891,Z4808⟩,⟨⟨(R u96 Z1244 96),(R Z7014 u70 70),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2226,(R Z3152 u121 121),Z5434⟩,⟨⟨Z1508,(R (R (R Z7235 u21 21) u74 74) u85 85),Z1508,Z1508⟩,(R u48 Z2363 48),Z3445,Z5784⟩⟩,⟨⟨⟨Z472,Z6324,Z472,Z472⟩,⟨(R u68 Z1854 68),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u54 (R u49 Z2687 49) 54),Z3810⟩,⟨⟨(R u3 Z944 3),Z6672,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u112 Z2058 112),(R (R Z7674 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2994 u121 121),Z5050⟩,⟨⟨Z1337,(R Z7059 u75 75),Z1337,Z1337⟩,(R u48 Z2255 48),(R Z3210 u118 118),Z5463⟩,⟨⟨(R u96 Z1549 96),(R Z7305 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2405 48),Z3495,Z5832⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u75 75),(R (R Z6449 u21 21) u85 85),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7566 u82 82),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u54 (R Z2755 u50 50) 54),Z3854⟩,⟨⟨Z1024,(R (R (R (R Z6920 u21 21) u70 70) u75 75) u85 85),Z1024,Z1024⟩,⟨Z2110,(R Z7738 u98 98),Z2110,Z2110⟩,(R (R Z3046 u115 115) u121 121),Z5160⟩,⟨⟨Z1399,(R (R Z7112 u21 21) u85 85),Z1399,Z1399⟩,Z2307,(R u48 (R u32 Z3280 32) 48),Z5506⟩,⟨⟨(R u96 Z1602 96),(R (R (R Z7339 u21 21) u75 75) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2437 112),Z3617,(R (R Z6035 u70 70) u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19350 ok19350)
