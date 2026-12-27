import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34221 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3424633) (lf 8781532975879558823974) (lf 1106053)) (node (lf 1384489) (lf 8043600158137004769310) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 725162012505718792) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925351) (lf 8560172030501967134728) (lf 1925351) (lf 1925351))) (node (node (lf 25840603766799) (lf 8043492064049366286352) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288702993) (lf 9298077839840896450600) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 1157533965415399438) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735783) (lf 111057922768908) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 8855148807692109463576) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 7896107279136445759534) (lf 16711622809) (lf 16711622809)) (node (lf 12617996333166656897046) (lf 1157562553523453978) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1693423836756377656) (lf 7453232284685629177876) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 85837127663781805736280084) (lf 6863008536317934354460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 8855365006862502707272) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029609626) (lf 1157555959674814538) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522833) (lf 882790196608270362) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 9224317884044176670758) (lf 13355786375)) (node (lf 8560081976655523119240) (lf 7896134291938117009438) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 129206509478091) (lf 88519813726216) (lf 129206509478091) (lf 129206509478091)) (node (lf 1892551) (lf 747675606019325964) (lf 1892551) (lf 1892551))) (node (node (lf 113810124955783) (lf 7822194185559232315408) (lf 113810124955783) (lf 113810124955783)) (node (lf 12550856885) (lf 7527055302971760164908) (lf 12550856885) (lf 12550856885)) (node (lf 5436465169) (lf 747686058761961492) (lf 5436465169) (lf 5436465169)) (node (lf 9372022478413690945710) (lf 6125012664882062114830) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 963857191877664902) (lf 9298077831044803428376) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107771) (lf 9371909855430677545006) (lf 8389107771) (lf 8389107771)) (node (lf 14430036119) (lf 1157562554194542628) (lf 14430036119) (lf 14430036119)) (node (lf 140204713140459) (lf 7748326147769501958166) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 86440483642843358226989070) (lf 9371846795140289593372) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 5637767237) (lf 9298086866831360507980) (lf 5637767237) (lf 5637767237)) (node (lf 14832803997) (lf 137449758998636) (lf 14832803997) (lf 14832803997)) (node (lf 3506473) (lf 8781596019677272358938) (lf 3506473) (lf 3506473)))) (node (node (node (lf 39585103151113) (lf 1080973874818842696) (lf 8781596042767016542276) (lf 39585103151113)) (node (lf 59926403915789) (lf 7527046293573482151976) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 91270269943820) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803241) (lf 738675003700232204) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 82209907429036952849072140) (lf 9371765723749927010320) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12148056213) (lf 9298059827641410191404) (lf 12148056213) (lf 12148056213)) (node (lf 1728595) (lf 1157516373765963798) (lf 1728595) (lf 1728595)) (node (lf 16980582581) (lf 7453232281387094294542) (lf 16980582581) (lf 16980582581))) (node (node (lf 7969822190145161576596) (lf 7600770212876601507868) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341815) (lf 9150485880549023481910) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 891820489163980868) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025499227422780) (lf 9224119716864478986262) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319065) (lf 9372062967922403770396) (lf 1319065) (lf 1319065)) (node (lf 47284235075655) (lf 9372062995410194464846) (lf 47284235075655) (lf 47284235075655)) (node (lf 17114587355) (lf 6124985639985762959368) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 7453367401470543560740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454313395251101828) (lf 6420169578360718196752) (lf 1071967769371443274) (lf 7379454313395251101828)) (node (lf 91277957943850287122137102) (lf 7379517376979811090472) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120960038027460) (lf 141304022384652) (lf 120960038027460) (lf 120960038027460)) (node (lf 68726792233005) (lf 909818389160312844) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46182978224149) (lf 5829873772398985314328) (lf 46182978224149) (lf 46182978224149)) (node (lf 12819292327) (lf 9371927868729675431980) (lf 12819292327) (lf 12819292327)) (node (lf 119311307530389) (lf 1157516374034399258) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114800311) (lf 6051225691885624573972) (lf 17114800311) (lf 17114800311))) (node (node (lf 102815008776331) (lf 7600833263271384809500) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819226783) (lf 9298086856935755857978) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139091) (lf 1157540566243360838) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056889) (lf 7748371185964799000602) (lf 1056889) (lf 1056889))) (node (node (lf 1026919682631049348) (lf 9371720695450234617886) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120453701) (lf 9372063014101892137072) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827025) (lf 7453223270889304653832) (lf 1827025) (lf 1827025)) (node (lf 3391835) (lf 9224281854147646013476) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 8560181054193896308774) (lf 1597575)) (node (lf 57727112224777) (lf 7822257243650597011486) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 747686057956655112) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 891787500258377736) (lf 15638241477) (lf 15638241477))) (node (node (lf 25290780835855) (lf 6346436645261274316816) (lf 25290780835855) (lf 25290780835855)) (node (lf 7583703057) (lf 8855401018067335692328) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 1157540562485264398) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773485263) (lf 127550597431308) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 47832447049751) (lf 8043537104443686584344) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624193450011) (lf 7896125293534955274286) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384967) (lf 1157532867380150308) (lf 14564384967) (lf 14564384967)) (node (lf 2040025) (lf 9224119715764967358484) (lf 2040025) (lf 2040025))) (node (node (lf 8117414157133615939732) (lf 7379535384781250838556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105505) (lf 9150548940839411433544) (lf 2105505) (lf 2105505)) (node (lf 6241869853) (lf 115459526328402) (lf 6241869853) (lf 6241869853)) (node (lf 3490073) (lf 7748524308352129875994) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 878288799225069596) (lf 1071947978162143270) (lf 11208417415)) (node (lf 3959808045) (lf 9371873817837565493278) (lf 3959808045) (lf 3959808045)) (node (lf 129206375243915) (lf 1125988426656464904) (lf 129206375243915) (lf 129206375243915)) (node (lf 66528037642313) (lf 1071934784021839884) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842263877932630150) (lf 9297933711458680799248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1523894) (lf 9297942734051098345516) (lf 1523894) (lf 1523894)) (node (lf 7583965257) (lf 909815645347594260) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991730552880) (lf 9224065669270903930894) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1253401) (lf 8855419023669752184856) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 9298239972726016966702) (lf 4094009373) (lf 4094009373)) (node (lf 8120901717) (lf 909818394999078950) (lf 8120901717) (lf 8120901717)) (node (lf 140204578791643) (lf 6125057705276382412822) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 7010483411371519295630) (lf 9298077833243826683932) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117111478853765) (lf 9298140910026889052236) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376087639) (lf 738665108095467528) (lf 6376087639) (lf 6376087639)) (node (lf 3391797) (lf 1071941381092376602) (lf 3391797) (lf 3391797)))) (node (node (node (lf 84122371432581) (lf 6198790635077291409424) (lf 1071964470836559940) (lf 84122371432581)) (node (lf 11812577444) (lf 9297933724652820332584) (lf 11812577444) (lf 11812577444)) (node (lf 44535388872717) (lf 108862456250380) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063144) (lf 1125984577425457164) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114908697059465) (lf 7600959357463881646096) (lf 114908697059465) (lf 114908697059465)) (node (lf 1396149973103861782) (lf 8043699245025388494892) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 49483795300435) (lf 945844442500841494) (lf 49483795300435) (lf 49483795300435)) (node (lf 16980418773) (lf 8781397854696597929998) (lf 16980418773) (lf 16980418773))) (node (node (lf 32437673631771) (lf 8855148809891132719132) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309023) (lf 8043744286519220420662) (lf 4228309023) (lf 4228309023)) (node (lf 51133398212635) (lf 945863684692525124) (lf 51133398212635) (lf 51133398212635)) (node (lf 2089087) (lf 7453376400973216923670) (lf 2089087) (lf 2089087))) (node (node (lf 2953117733) (lf 6862945487022662680606) (lf 2953117733) (lf 2953117733)) (node (lf 118211393167559) (lf 9298276022413756923988) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038111) (lf 6051225685288554807304) (lf 14967038111) (lf 14967038111)) (node (lf 3391821) (lf 8781532974780047196196) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10403045515) (lf 7526974222785304559632) (lf 1126015363751706706) (lf 10403045515)) (node (lf 131404458746023) (lf 7379535391378320605224) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556295) (lf 1157507577135939598) (lf 61028197556295) (lf 61028197556295)) (node (lf 68177036410924) (lf 1071947978161569804) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 99516071190661) (lf 6862891440528599253016) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 9298276000423524368428) (lf 3825639449) (lf 3825639449)) (node (lf 14295916741) (lf 1157533966220705818) (lf 14295916741) (lf 14295916741)) (node (lf 17114652887) (lf 9224065672569438814228) (lf 17114652887) (lf 17114652887))) (node (node (lf 837756402579759242) (lf 9297933718055750565916) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 516145) (lf 8855401027962940342330) (lf 516145) (lf 516145)) (node (lf 138003542139035) (lf 141300532609094) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105593) (lf 9224110711864247484442) (lf 2105593) (lf 2105593))) (node (node (lf 3087335463) (lf 7600842271570151194654) (lf 3087335463) (lf 3087335463)) (node (lf 57729259986953) (lf 88520216551438) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810641) (lf 8781388844198808289288) (lf 1810641) (lf 1810641)) (node (lf 3440993) (lf 9224317882944665042980) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 11074084997) (lf 3441021) (lf 7748542329347709157414) (lf 11074084997)) (node (lf 128104984289447) (lf 9150422816960100646942) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443753096) (lf 891801246032773128) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 8560235080896750436360) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387275) (lf 8855193839290336739344) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686383) (lf 9150566937645734903848) (lf 16174686383) (lf 16174686383)) (node (lf 131405532684431) (lf 141296774512654) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452463) (lf 137447141638156) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985504407) (lf 8043555118842196099096) (lf 100615985504407) (lf 100615985504407)) (node (lf 16845873339) (lf 7896134300734210031662) (lf 16845873339) (lf 16845873339)) (node (lf 14967038163) (lf 945846092506480676) (lf 14967038163) (lf 14967038163)) (node (lf 69827377979451) (lf 8560235087493820203028) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 17044242358287) (lf 7896044218846057807900) (lf 17044242358287) (lf 17044242358287)) (node (lf 1663171) (lf 9371927884122838220872) (lf 1663171) (lf 1663171)) (node (lf 6241755165) (lf 1157562557281550418) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 9224263834251578359834) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 878304192522305566) (lf 891820485607211076) (lf 1122313)) (node (lf 475182) (lf 9150566932148176764958) (lf 475182) (lf 475182)) (node (lf 8634058124478226456770) (lf 88520618311692) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 65978214719560) (lf 81371108376588) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 1187857) (lf 7527055287578597376016) (lf 1187857) (lf 1187857)) (node (lf 12416622757) (lf 7600896322462261133356) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 141297177165844) (lf 14027448521) (lf 14027448521)) (node (lf 132507191877809) (lf 7453223274187839537166) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48932092846101) (lf 6198817663272125448220) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107373) (lf 9372080992216517935150) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 1044926383820439590) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663447770) (lf 7748371183765775745046) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 8191210140627843072142) (lf 9371900838335818137628) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172896167502018) (lf 9298276018015710412876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376054863) (lf 1071931485486940168) (lf 6376054863) (lf 6376054863)) (node (lf 3359035) (lf 7305658340891777351716) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110511187370117) (lf 7600743184681767469072) (lf 909835983628353606) (lf 110511187370117)) (node (lf 1433647) (lf 7600842277067709333544) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 115459526115340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052578913616040) (lf 909817289648668684) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7674638256168252850312) (lf 9150503874056812068880) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1515703) (lf 9371864818334892130348) (lf 1515703) (lf 1515703)) (node (lf 119860996235458) (lf 141297311383574) (lf 119860996235458) (lf 119860996235458)) (node (lf 138555109966036) (lf 8560172033800502018062) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 31887850700827) (lf 6346436651858344083484) (lf 31887850700827) (lf 31887850700827)) (node (lf 8523341855) (lf 9372062982216054931510) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195803) (lf 107762944933956) (lf 67626341195803) (lf 67626341195803)) (node (lf 14093889002892771967038) (lf 945838392368316438) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 125905692598437) (lf 8855193846986918133790) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 9372062999808240975958) (lf 118210990497927) (lf 118210990497927)) (node (lf 778329) (lf 7748326140072920563720) (lf 778329) (lf 778329)) (node (lf 3539279) (lf 8560181053094384680996) (lf 3539279) (lf 3539279)))) (node (node (node (lf 24740957921293) (lf 8043483056850111528976) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071953480082833550) (lf 7527172394363048755240) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100948774286038799349235726) (lf 738678859104550926) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856700463) (lf 107759387836428) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108525670533) (lf 8043483061248158040088) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639513) (lf 7379535394676855488558) (lf 8120639513) (lf 8120639513)) (node (lf 14832804037) (lf 1157540563290570778) (lf 14832804037) (lf 14832804037)) (node (lf 139654621610198) (lf 7453223277486374420500) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 981886983952621706) (lf 7600842270470639566876) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564849) (lf 9371927876426256826426) (lf 1564849) (lf 1564849)) (node (lf 122610245001371) (lf 1157562556476244038) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 7748380193164053757978) (lf 3482023) (lf 3482023))) (node (node (lf 96218610196615) (lf 8855220868584682405918) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485861384) (lf 141300800765985) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105561) (lf 7453232278088559411208) (lf 2105561) (lf 2105561)) (node (lf 3539297) (lf 1071946878650515492) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 13221798021) (lf 3359103) (lf 9224281855247157641254) (lf 13221798021)) (node (lf 128104447385737) (lf 8043681222930297585694) (lf 128104447385737) (lf 128104447385737)) (node (lf 5235114059) (lf 945844441561317384) (lf 5235114059) (lf 5235114059)) (node (lf 15638257831) (lf 8781695088973470040072) (lf 15638257831) (lf 15638257831))) (node (node (lf 113811198713999) (lf 6862963493724590800912) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879653521) (lf 9298275998224501112872) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297806) (lf 1157562552718147598) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017710) (lf 9224038647673139658766) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985488007) (lf 9371765728147973521432) (lf 100615985488007) (lf 100615985488007)) (node (lf 1126004373065261210) (lf 9298086850338686091310) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14430134423) (lf 90170758889508) (lf 14430134423) (lf 14430134423)) (node (lf 8523833435) (lf 1125981278891245588) (lf 8523833435) (lf 8523833435))) (node (node (lf 52228882915343) (lf 9297996768450533867548) (lf 52228882915343) (lf 52228882915343)) (node (lf 46184589230149) (lf 9372062992111659581512) (lf 46184589230149) (lf 46184589230149)) (node (lf 16980353243) (lf 1126027460996972648) (lf 16980353243) (lf 16980353243)) (node (lf 3359007) (lf 8781559990880253329434) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926082057) (lf 878297596391964716) (lf 909834884116725828) (lf 40134926082057)) (node (lf 3020201997) (lf 9372026940224896368670) (lf 3020201997) (lf 3020201997)) (node (lf 8634058124478159274122) (lf 88521021014028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108608430249) (lf 945838390622994444) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 26939175854089) (lf 8855220860888101011472) (lf 26939175854089) (lf 26939175854089)) (node (lf 1548469) (lf 9371783753541599313964) (lf 1548469) (lf 1548469)) (node (lf 16174948557) (lf 1157562553120800788) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011328954544) (lf 8781388847497343172622) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 84122774184073) (lf 6715326497336932417564) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 9372026952319524274228) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 1071947981584711718) (lf 14564384921) (lf 14564384921)) (node (lf 1144052309766652090) (lf 7305658333195195957270) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 270361) (lf 9298140883638609985564) (lf 270361) (lf 270361)) (node (lf 8412670172895966150788) (lf 9150666037728258162766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6375989279) (lf 7231763262812585050120) (lf 6375989279) (lf 6375989279)) (node (lf 3440961) (lf 747687705345048612) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110512261177481) (lf 9297843639466133225488) (lf 9224416980828165046342) (lf 110512261177481)) (node (lf 7449468967) (lf 9150368779262130241576) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989769924) (lf 17247862796) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 137454927306954) (lf 1071946878649925644) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 46731190542357) (lf 8043744265628499492880) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564855) (lf 9371900847131911159852) (lf 1564855) (lf 1564855)) (node (lf 12544200349672429731860) (lf 1157562553255018518) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 138553767657652) (lf 8560199055398266290190) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 102815008792731) (lf 6420241642551826022428) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 8855355991966666555450) (lf 17114325179) (lf 17114325179)) (node (lf 67626072629275) (lf 1157562556342026308) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881521099197104318) (lf 6125057707475405668378) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125906229436549) (lf 7527046288075924013086) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 9372026973210245202010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 729121) (lf 9224065665972369047560) (lf 729121) (lf 729121)) (node (lf 3359063) (lf 7748542328248197529636) (lf 3359063) (lf 3359063)))) (node (node (node (lf 24191134990349) (lf 6862900443329807499280) (lf 24191134990349) (lf 24191134990349)) (node (lf 3288719405) (lf 8855337967672552390696) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 1157516373229092878) (lf 114912858300559) (lf 114912858300559)) (node (lf 61580100878382) (lf 108858899480588) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 954848893111279748) (lf 6862900447727854010392) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12416622761) (lf 9150422825756193669166) (lf 12416622761) (lf 12416622761)) (node (lf 48934106587207) (lf 141297579819034) (lf 48934106587207) (lf 48934106587207)) (node (lf 139653413519542) (lf 8781388850795878055956) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 51129237069845) (lf 9371729701549977747484) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548465) (lf 9372080998813587701818) (lf 1548465) (lf 1548465)) (node (lf 138003407790235) (lf 1157552661139882058) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408145) (lf 7305793443383040573466) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981531660455) (lf 8043591150937750011934) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 110514274869385) (lf 141296371073032) (lf 110514274869385) (lf 110514274869385)) (node (lf 9445732885817342951584) (lf 8781397851398063046664) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3482023) (lf 7453367402570055188518) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1138821) (lf 3449251) (lf 9224254833649393369126) (lf 1138821)) (node (lf 22542605918217) (lf 7379535385880762466334) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 725164211529007112) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892547) (lf 8781532959386884407304) (lf 1892547) (lf 1892547))) (node (node (lf 43432789811215) (lf 8855148803294062952464) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703085) (lf 8855364989270316662824) (lf 7583703085) (lf 7583703085)) (node (lf 131405532717255) (lf 909815644944941070) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735759) (lf 1044950569250865164) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 30238650343447) (lf 9371657641756916432920) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 8855337970971087274030) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 747687708901818404) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070709319761976) (lf 7748380189865518874644) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 85837127663781805736280076) (lf 7822239228152575868956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 9150512912042392404040) (lf 2105529) (lf 2105529)) (node (lf 6241869909) (lf 1157562556744679498) (lf 6241869909) (lf 6241869909)) (node (lf 3408153) (lf 8781532969282489057306) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 1044926380263669798) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 8043708244528061857822) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 113813212455051) (lf 141296371859464) (lf 113813212455051) (lf 113813212455051)) (node (lf 1892519) (lf 945833992576417804) (lf 1892519) (lf 1892519))) (node (node (lf 113811198828687) (lf 7895981161854204739600) (lf 113811198828687) (lf 113811198828687)) (node (lf 12483739828) (lf 7600842279266732589100) (lf 12483739828) (lf 12483739828)) (node (lf 5436448841) (lf 1157516373631746068) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 7231817309306648477710) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419859607) (lf 7896134288639582126104) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094074925) (lf 8855419035764380090414) (lf 4094074925) (lf 4094074925)) (node (lf 8191327264458147414166) (lf 1157532867514368038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067163867) (lf 693636813235109910) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 86441664369572614550798350) (lf 7600977378459460927516) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117111747322053) (lf 8855392030659290234956) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353229) (lf 141304022384748) (lf 16980353229) (lf 16980353229)) (node (lf 3506477) (lf 1044919783193903130) (lf 3506477) (lf 3506477)))) (node (node (node (lf 92919001325703) (lf 1144046259834699888) (lf 9224317900536851087428) (lf 92919001325703)) (node (lf 90673421238059478307602444) (lf 7822194198753371848744) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 141298384551948) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789159081) (lf 882790193923571724) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82209907429036952849072136) (lf 7527109330774125920272) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 9371846803936382615596) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 882794047717539862) (lf 5839167571) (lf 5839167571)) (node (lf 16711983317) (lf 7748380186566983991310) (lf 16711983317) (lf 16711983317))) (node (node (lf 7969822190145161576584) (lf 7822131141761518780444) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341807) (lf 9371846809433940754486) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 1157533969039278148) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025498287898684) (lf 7748515298953851863062) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1319057) (lf 9372080982320913285148) (lf 1319057) (lf 1319057)) (node (lf 5235081287) (lf 9372081009808703979598) (lf 5235081287) (lf 5235081287)) (node (lf 14967070879) (lf 7305577260705321746440) (lf 14967070879) (lf 14967070879)) (node (lf 3424585) (lf 7748515306650433257508) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7379454317793297612932) (lf 6715317483540607893520) (lf 1044950569519480914) (lf 7379454317793297612932)) (node (lf 131403519221927) (lf 8855256902879259574312) (lf 131403519221927) (lf 131403519221927)) (node (lf 120960239378628) (lf 725160913396727822) (lf 120960239378628) (lf 120960239378628)) (node (lf 68177238007884) (lf 945847186716147724) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 46182978256917) (lf 6198808653873847435288) (lf 46182978256917) (lf 46182978256917)) (node (lf 12282290327) (lf 9150666019036560490540) (lf 12282290327) (lf 12282290327)) (node (lf 121510330785989) (lf 882794047985975322) (lf 121510330785989) (lf 121510330785989)) (node (lf 16711999703) (lf 6125012668180596998164) (lf 16711999703) (lf 16711999703))) (node (node (lf 120407194820747) (lf 7895981168451274506268) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325167) (lf 9371873833230728282170) (lf 17114325167) (lf 17114325167)) (node (lf 121510733439131) (lf 1044943976006484038) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056881) (lf 8560027925209495666714) (lf 1056881) (lf 1056881))) (node (node (lf 1368103) (lf 6715398556030482104350) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 9372081028500401651824) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105567) (lf 7748371176069194350600) (lf 2105567) (lf 2105567)) (node (lf 3539291) (lf 8560235096289913225252) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 891803992932794406) (lf 1597579)) (node (lf 89464347826477860678565896) (lf 7896044219945569435678) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443769540) (lf 1157516372826439688) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 9224263824355973709832) (lf 15638241445) (lf 15638241445))) (node (node (lf 42882966880271) (lf 6420223621556246741008) (lf 42882966880271) (lf 42882966880271)) (node (lf 11879702701) (lf 9150548923247225389096) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717199) (lf 1044923633766301710) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485231) (lf 1071984262045827084) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29688827412503) (lf 8855193843688383250456) (lf 29688827412503) (lf 29688827412503)) (node (lf 8254873627) (lf 8855355985369596788782) (lf 8254873627) (lf 8254873627)) (node (lf 119311441649815) (lf 1157533966891794468) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 7748515297854340235284) (lf 2056315) (lf 2056315))) (node (node (lf 990895282853224602) (lf 7527109337371195686940) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9445588753034933305504) (lf 9298122893429356281928) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369941) (lf 141301337915474) (lf 8389369941) (lf 8389369941)) (node (lf 3522841) (lf 8560181047596826542106) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355901063) (lf 878304192388087836) (lf 1125991174495895590) (lf 13355901063)) (node (lf 3892690988) (lf 8043735266125826129950) (lf 3892690988) (lf 3892690988)) (node (lf 129207314800843) (lf 1157562552315494408) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642281) (lf 738671705165299724) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842271574581174410) (lf 9371720687753653223440) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1482805) (lf 9371729710346070769708) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 945844442366623764) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279994892218925104) (lf 6125057700878335901710) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13745439023113) (lf 9371927857734559154200) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 9372026949020989390894) (lf 8389107757) (lf 8389107757)) (node (lf 5973385241) (lf 1157536166049300518) (lf 5973385241) (lf 5973385241)) (node (lf 140204578791611) (lf 7231862349700968775702) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 8191075032088930599054) (lf 8855364982673246896156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377247941) (lf 9150666036628746534988) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376087631) (lf 747672307484426248) (lf 6376087631) (lf 6376087631)) (node (lf 3424565) (lf 1125984577426128922) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92918464454789) (lf 6346364587667236257808) (lf 1126007667170312260) (lf 92918464454789)) (node (lf 12617908397) (lf 9371720700947792756776) (lf 12617908397) (lf 12617908397)) (node (lf 59929625468997) (lf 141300532297740) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855486620552901755048) (lf 747687700647411724) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114910844559503) (lf 7600977371862391160848) (lf 114910844559503) (lf 114910844559503)) (node (lf 1396149973036613654) (lf 8855355984270085161004) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 120410953392339) (lf 1044923634303172630) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980418741) (lf 9224119712466432475150) (lf 16980418741) (lf 16980418741))) (node (node (lf 50029859676187) (lf 9150296715071022415900) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341879) (lf 9371927874227233570870) (lf 8523341879) (lf 8523341879)) (node (lf 67626206978075) (lf 1157540566109143108) (lf 67626206978075) (lf 67626206978075)) (node (lf 14093889002893577404478) (lf 891795196839772182) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 3489988645) (lf 7379454321087469649950) (lf 3489988645) (lf 3489988645)) (node (lf 127007486189767) (lf 9372081013107238862932) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114587343) (lf 7231817306008113594376) (lf 17114587343) (lf 17114587343)) (node (lf 3490125) (lf 9224254832549881741348) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13624270987) (lf 7600761199080276983824) (lf 9224444009022999085138) (lf 13624270987)) (node (lf 131403384938639) (lf 8043618178033072422952) (lf 131403384938639) (lf 131403384938639)) (node (lf 43435743043599) (lf 725164211931660302) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 1125991174495322124) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235077) (lf 7526974227183351070744) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120639541) (lf 9372080991117006307372) (lf 8120639541) (lf 8120639541)) (node (lf 117112149942421) (lf 909815645750247450) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114652855) (lf 6125057704176870785044) (lf 17114652855) (lf 17114652855))) (node (node (lf 981871590655615114) (lf 9371720694350722990108) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 96718788214909369626001440) (lf 8855419042361449857082) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245066955) (lf 1071965573770756166) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105585) (lf 7231871359099246788634) (lf 2105585) (lf 2105585))) (node (node (lf 3624206375) (lf 7822203200455068467230) (lf 3624206375) (lf 3624206375)) (node (lf 57729259970569) (lf 88520619204628) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105565) (lf 9224110701968642834440) (lf 2105565) (lf 2105565)) (node (lf 3473761) (lf 1044925280752042020) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 13221568645) (lf 3473789) (lf 8560199068592405823526) (lf 13221568645)) (node (lf 128105521160359) (lf 9297996769550045495326) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 1157533965012746248) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 945830695786921992) (lf 16040927463) (lf 16040927463))) (node (node (lf 113809185431691) (lf 6420241635954756255760) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686313) (lf 9150666016837537234984) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491791) (lf 1071945231530573838) (lf 131406606491791) (lf 131406606491791)) (node (lf 131407143362735) (lf 1126030756914511884) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 118208171548823) (lf 8855211858086892765208) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325083) (lf 8043708253324154880046) (lf 12819325083) (lf 12819325083)) (node (lf 122609976631447) (lf 1157540563961659428) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389615707) (lf 945837292856688660) (lf 8389615707) (lf 8389615707))) (node (node (lf 34636696870935) (lf 8043618171436002656284) (lf 34636696870935) (lf 34636696870935)) (node (lf 1728707) (lf 9298239987019668127816) (lf 1728707) (lf 1728707)) (node (lf 8389369885) (lf 141302814310504) (lf 8389369885) (lf 8389369885)) (node (lf 3473693) (lf 7748542322750639390746) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666230281) (lf 927848736225869854) (lf 8781541999571487998020) (lf 22541666230281)) (node (lf 1417261) (lf 9298140884738121613342) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 141297176444940) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61579698176040) (lf 1071938082556772364) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 9346855575561) (lf 7600842263873569800208) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622741) (lf 8043618180232095678508) (lf 12416622741) (lf 12416622741)) (node (lf 16174948559) (lf 1071945231933227028) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731804368) (lf 7748371179367729233934) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 84628054252200188107210772) (lf 6346391615862070296604) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 9371765743541136310324) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 1157552658723962918) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663447738) (lf 8781388851895389683734) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1318945) (lf 8043744272225569259548) (lf 1318945) (lf 1318945)) (node (lf 7822338331541218279556) (lf 9372081008709192351820) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523604055) (lf 1125974681820692488) (lf 8523604055) (lf 8523604055)) (node (lf 3391803) (lf 7453232293481722200100) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110512261111941) (lf 7895891089861657165840) (lf 9224281872839343685702) (lf 110512261111941)) (node (lf 3288719399) (lf 7895990182247599030312) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939109294114897932) (lf 141301337702412) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 945846087204503564) (lf 16846282987) (lf 16846282987))) (node (node (lf 936845490254913672) (lf 9298077826646756917264) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12416639143) (lf 8855364991469339918380) (lf 12416639143) (lf 12416639143)) (node (lf 119861130453186) (lf 1071945232067444758) (lf 119861130453186) (lf 119861130453186)) (node (lf 138555109966004) (lf 882783599538503694) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 49480036745243) (lf 6862945485923151052828) (lf 49480036745243) (lf 49480036745243)) (node (lf 12819325111) (lf 9372080996614564446262) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694859) (lf 141300398391364) (lf 67626072694859) (lf 67626072694859)) (node (lf 17114816751) (lf 9224317875248083648534) (lf 17114816751) (lf 17114816751))) (node (node (lf 99517145063557) (lf 9371702681051725103134) (lf 99517145063557) (lf 99517145063557)) (node (lf 118211393151111) (lf 9372081014206750490710) (lf 118211393151111) (lf 118211393151111)) (node (lf 778321) (lf 8559982879317617229832) (lf 778321) (lf 778321)) (node (lf 3391829) (lf 891802893421166628) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42333143965709) (lf 9371648630159615164432) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176731410574) (lf 7600959370658021179432) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 100949364644900102929465358) (lf 738668412871671822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 1071964470836232204) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136348821) (lf 6198817661073102192664) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 7600896323561772761134) (lf 12416639157) (lf 12416639157)) (node (lf 14295802005) (lf 1044923634571608090) (lf 14295802005) (lf 14295802005)) (node (lf 139654621610166) (lf 7748371182666264117268) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 1286173) (lf 7822203199355556839452) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 9298239979323086733370) (lf 1564833) (lf 1564833)) (node (lf 138003407855819) (lf 945866983227408458) (lf 138003407855819) (lf 138003407855819)) (node (lf 3514795) (lf 747682207786909722) (lf 3514795) (lf 3514795))) (node (node (lf 100616656707719) (lf 9297942726354516951070) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614661) (lf 141303216980001) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777825) (lf 7748380183268449107976) (lf 1777825) (lf 1777825)) (node (lf 3408241) (lf 1125990074984267812) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 9597689991) (lf 3383707) (lf 8560235097389424853030) (lf 9597689991)) (node (lf 128104984289417) (lf 7600977379558972555294) (lf 128104984289417) (lf 128104984289417)) (node (lf 6040420427) (lf 1157540562082611208) (lf 6040420427) (lf 6040420427)) (node (lf 1958119) (lf 9224416946743304585224) (lf 1958119) (lf 1958119))) (node (node (lf 96217938911371) (lf 7379472327789397770256) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686377) (lf 9372062974519473537064) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 725162013311025172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 6051207674188580175886) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118209782210711) (lf 8043618169236979400728) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124085) (lf 9371873826633658515502) (lf 4094124085) (lf 4094124085)) (node (lf 14967038151) (lf 141298250907684) (lf 14967038151) (lf 14967038151)) (node (lf 8523833403) (lf 6051225692985136201750) (lf 8523833403) (lf 8523833403))) (node (node (lf 52231030431771) (lf 9371783744745506291740) (lf 52231030431771) (lf 52231030431771)) (node (lf 46184589230149) (lf 9372081006510169096264) (lf 46184589230149) (lf 46184589230149)) (node (lf 14832853149) (lf 1157562558757945448) (lf 14832853149) (lf 14832853149)) (node (lf 3408159) (lf 9224281848650087874586) (lf 3408159) (lf 3408159)))) (node (node (node (lf 21991843299337) (lf 918841537910636588) (lf 8781560013969997512772) (lf 21991843299337)) (node (lf 7315234853) (lf 9372080983420424912926) (lf 7315234853) (lf 7315234853)) (node (lf 1679437) (lf 141297579147276) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 82470620020748) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361898505) (lf 9371729694952907980816) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148056213) (lf 7527172396562072010796) (lf 12148056213) (lf 12148056213)) (node (lf 14027432081) (lf 725164212468531222) (lf 14027432081) (lf 14027432081)) (node (lf 1007699) (lf 9224110705267177717774) (lf 1007699) (lf 1007699))) (node (node (lf 119307280490633) (lf 6862900449926877265948) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091061) (lf 9372080995515052818484) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 1157555957258895398) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 7453232285785140805654) (lf 2072701) (lf 2072701))) (node (node (lf 270353) (lf 9371927859933582409756) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 9298239990318203011150) (lf 1630279) (lf 1630279)) (node (lf 8523603999) (lf 7453124191697502322696) (lf 8523603999) (lf 8523603999)) (node (lf 3473729) (lf 8781397866791225835556) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110512261243017) (lf 9371630615761105649680) (lf 1071965570348187718) (lf 110512261243017)) (node (lf 4228243471) (lf 9297942731852075089960) (lf 4228243471) (lf 4228243471)) (node (lf 990906280989769924) (lf 130852689133580) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930637) (lf 1125990074983677964) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801155093) (lf 9372026932528314974224) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282290327) (lf 8043744281021662281772) (lf 12282290327) (lf 12282290327)) (node (lf 12544200349672429617172) (lf 738678859909857306) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1135043460841767092) (lf 8560235084195285319694) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 120407194837147) (lf 6862963500321660567580) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 9298077849736501100602) (lf 12819292335) (lf 12819292335)) (node (lf 104575551798932480008470554) (lf 909835987185123398) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105473) (lf 7231862351899992031258) (lf 2105473) (lf 2105473))) (node (node (lf 1026919682631073957) (lf 7600833264370896437278) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466154191170060422) (lf 9298276025712291807322) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106390194915959185433296928) (lf 6125057697579801018376) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424599) (lf 8560199067492894195748) (lf 3424599) (lf 3424599)))) (node (node (node (lf 41784394776589) (lf 7379409277394614468624) (lf 41784394776589) (lf 41784394776589)) (node (lf 3288719377) (lf 9298059825442386935848) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 882794047180668942) (lf 131405666967751) (lf 131405666967751)) (node (lf 69276682272814) (lf 1071965570347876364) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 954862087519273109) (lf 7600770210677578252312) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416622745) (lf 9297996778346138517550) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587159) (lf 1071945232335880218) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 9224110708565712601108) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025421) (lf 6862999529118679597084) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548449) (lf 8855355999663247949896) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675210) (lf 111061479817290) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440913) (lf 7453367395972985421850) (lf 3440913) (lf 3440913))) (node (node (lf 1035923583082487942) (lf 8855247890182446678046) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107132035271) (lf 725157614459142152) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892581) (lf 9224119709167897591816) (lf 1892581) (lf 1892581)) (node (lf 3506545) (lf 7748515307749944885286) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 1597573) (lf 3473785) (lf 7453376409769309945894) (lf 1597573)) (node (lf 57727112241189) (lf 7527109338470707314718) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 738678858701897736) (lf 128107132035269) (lf 128107132035269)) (node (lf 128658297356482) (lf 9224254817156718952456) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 43433863553039) (lf 9297870661063897497616) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288670225) (lf 9150512894450206359592) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 1157536164438687758) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735727) (lf 115455969345548) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47830836387863) (lf 6346436649659320827928) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124059) (lf 9150485876150976970798) (lf 4094124059) (lf 4094124059)) (node (lf 14564384979) (lf 1157516374705487908) (lf 14564384979) (lf 14564384979)) (node (lf 13872528070709319761976) (lf 8560036929110215540756) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 85837127663781805736230924) (lf 8043600157037493141532) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 9371873840927309676616) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 1044950573076250706) (lf 6241869901) (lf 6241869901)) (node (lf 3424537) (lf 9224254827052323602458) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 8781695105466144456742) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 8855364983772758523934) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 129207314784459) (lf 1071945231127920648) (lf 129207314784459) (lf 129207314784459)) (node (lf 15503777959) (lf 1044913185854963724) (lf 15503777959) (lf 15503777959))) (node (node (lf 6420178585566483398790) (lf 8043555114444149587984) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1491124) (lf 8043564137036567134252) (lf 1491124) (lf 1491124)) (node (lf 7583965261) (lf 882794047583322132) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946281) (lf 7453178238191565750286) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386017198214) (lf 8043708241229526974488) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094074909) (lf 9371927869829187059758) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 891803996489564198) (lf 8120901719) (lf 8120901719)) (node (lf 139105067163835) (lf 8781343815899115896854) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 86441664369572614550765582) (lf 7822338307344378200092) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125907840344261) (lf 9298113888429124780108) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832738461) (lf 1126030759531855982) (lf 14832738461) (lf 14832738461)) (node (lf 3506479) (lf 8781695098869074690074) (lf 3506479) (lf 3506479)))) (node (node (node (lf 110511187370119) (lf 1144052856904466556) (lf 1044942872938086468) (lf 110511187370119)) (node (lf 103365905588388) (lf 8855211866882985787432) (lf 103365905588388) (lf 103365905588388)) (node (lf 59928551710733) (lf 107762944606220) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835670185) (lf 891797393312530444) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907429036952849055752) (lf 8043618164838932889616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339772698647) (lf 7600977387255553949740) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107603027) (lf 891801246972297238) (lf 6107603027) (lf 6107603027)) (node (lf 16711983285) (lf 8560036925811680657422) (lf 16711983285) (lf 16711983285))) (node (node (lf 7969822190145161560200) (lf 7895918118056491204636) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341791) (lf 9371864823832450269238) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 909834887673495620) (lf 1794139) (lf 1794139)) (node (lf 16980598973) (lf 882787997585014806) (lf 16980598973) (lf 16980598973))) (node (node (lf 1351717) (lf 6346436652957855711262) (lf 1351717) (lf 1351717)) (node (lf 5771952199) (lf 9298239993616737894484) (lf 5771952199) (lf 5771952199)) (node (lf 14967038159) (lf 5682272789415183171592) (lf 14967038159) (lf 14967038159)) (node (lf 3457353) (lf 8560172045895129923620) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7379454317793767399558) (lf 6862891436130552741904) (lf 9224416987425234813010) (lf 7379454317793767399558)) (node (lf 131403519221903) (lf 9150404808059149271080) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 1157506477624295438) (lf 1695823) (lf 1695823)) (node (lf 68177238007852) (lf 1044926379994693644) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 99516339658901) (lf 6346382606463792283672) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655833) (lf 9298239971626505338924) (lf 3825655833) (lf 3825655833)) (node (lf 14832804051) (lf 1157532866709061658) (lf 14832804051) (lf 14832804051)) (node (lf 16711999671) (lf 7453178241490100633620) (lf 16711999671) (lf 16711999671))) (node (node (lf 120409073901723) (lf 8043555121041219354652) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 8043735281518988918842) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139083) (lf 1157552660871446598) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105599) (lf 738675008532152346) (lf 2105599) (lf 2105599))) (node (node (lf 30239724216359) (lf 6862972508620426952734) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 9372081032898448162936) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826977) (lf 8560027915313891016712) (lf 1826977) (lf 1826977)) (node (lf 3375457) (lf 945846088949710884) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 106661890015364) (lf 3391869) (lf 8781541983078813581350) (lf 106661890015364)) (node (lf 92919941079177) (lf 8043618172535514284062) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 882794046778015752) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876165) (lf 909801898767892488) (lf 1876165) (lf 1876165))) (node (node (lf 42884040622095) (lf 7527028265980833103888) (lf 42884040622095) (lf 42884040622095)) (node (lf 11879702697) (lf 9298122875837170237480) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491847) (lf 1157552657113350158) (lf 131406606491847) (lf 131406606491847)) (node (lf 131407411798191) (lf 1126027458379579404) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 47282624069655) (lf 7527046284777389129752) (lf 47282624069655) (lf 47282624069655)) (node (lf 11585104751533025091610) (lf 9298077843139431333934) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384919) (lf 909817295487451172) (lf 14564384919) (lf 14564384919)) (node (lf 8523849851) (lf 9224254823753788719124) (lf 8523849851) (lf 8523849851))) (node (node (lf 990895282853224596) (lf 7600896313666168111132) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1614019) (lf 8855419050058031251528) (lf 1614019) (lf 1614019)) (node (lf 6241820701) (lf 1071972170840522834) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 891797395863027738) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 981891931620196380) (lf 9224443984833743274022) (lf 13356032135)) (node (lf 376876) (lf 8043744273325080887326) (lf 376876) (lf 376876)) (node (lf 120410416439435) (lf 88520215609356) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129453998121) (lf 747678904554258444) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600842271574581174406) (lf 6715398548333900709904) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1387141674337476628) (lf 9371765739143089799212) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 7583965201) (lf 1157552657516003348) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074449) (lf 7231862345302922264590) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 31337759301653) (lf 9372026936926361485336) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107741) (lf 9298276001523035996206) (lf 8389107741) (lf 8389107741)) (node (lf 8120901705) (lf 945847192018108454) (lf 8120901705) (lf 8120901705)) (node (lf 140204578660539) (lf 7305649325995941199894) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8191210140627843104918) (lf 9371873816738053865500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 9298239989218691383372) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523604059) (lf 1044909887320064008) (lf 8523604059) (lf 8523604059)) (node (lf 3359031) (lf 9224443978236673507354) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110510650499205) (lf 6420151563962208682000) (lf 9224444001326417690692) (lf 110510650499205)) (node (lf 12617883812) (lf 6862972514117985091624) (lf 12617883812) (lf 12617883812)) (node (lf 51132458639373) (lf 111061479538700) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150634525732254580904) (lf 882795691481792524) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 114910844559497) (lf 7896125277042280857616) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416639143) (lf 9150503889449974857772) (lf 12416639143) (lf 12416639143)) (node (lf 981902380739748034) (lf 1157552657650221078) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16980287669) (lf 7453367389375915655182) (lf 16980287669) (lf 16980287669))) (node (node (lf 50031738724379) (lf 9297870667660967264284) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 9150666024534118629430) (lf 4228243487) (lf 4228243487)) (node (lf 52232909905947) (lf 1044942876494856260) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093889002893577273406) (lf 9224263832052555104278) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 3490021413) (lf 7600815249972386922526) (lf 3490021413) (lf 3490021413)) (node (lf 113812943986823) (lf 9150666042126304673878) (lf 113812943986823) (lf 113812943986823)) (node (lf 14966972575) (lf 7305604282303086018568) (lf 14966972575) (lf 14966972575)) (node (lf 3359055) (lf 7453376408669798318116) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624369291) (lf 7822122127965194256400) (lf 1126027458379612264) (lf 13624369291)) (node (lf 855780697969049742) (lf 8855274917277769089064) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197556239) (lf 1157509776159227918) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574799) (lf 909834881834975244) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136316053) (lf 7822122132363240767512) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 7379517380278345973806) (lf 3825541145) (lf 3825541145)) (node (lf 14295916693) (lf 1157536165243994138) (lf 14295916693) (lf 14295916693)) (node (lf 17114521783) (lf 7231862348601457147924) (lf 17114521783) (lf 17114521783))) (node (node (lf 981886983952629915) (lf 6862972507520915324956) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564861) (lf 9150566947541339553850) (lf 1564861) (lf 1564861)) (node (lf 138003676356819) (lf 1157555959406379078) (lf 138003676356819) (lf 138003676356819)) (node (lf 3416479) (lf 7305658335394219212826) (lf 3416479) (lf 3416479))) (node (node (lf 3624255527) (lf 7895990176750040891422) (lf 3624255527) (lf 3624255527)) (node (lf 99135754527527676485877828) (lf 88521021857818) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1810593) (lf 7231871349203642138632) (lf 1810593) (lf 1810593)) (node (lf 3490145) (lf 8781695104366632828964) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 11074183301) (lf 3506557) (lf 909818391442309158) (lf 11074183301)) (node (lf 128104447402121) (lf 9371783745845017919518) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033081294923) (lf 909815644542287880) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908967) (lf 8781596009781667708936) (lf 1908967) (lf 1908967))) (node (node (lf 113809185431687) (lf 6641602564839673528336) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879686289) (lf 9298239969427482083368) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 1157555955648282638) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773255855) (lf 6051198666989325418510) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 100615582834823) (lf 7600842268271616311320) (lf 100615582834823) (lf 100615582834823)) (node (lf 16845889723) (lf 8855364992568851546158) (lf 16845889723) (lf 16845889723)) (node (lf 14430134471) (lf 1044925284308811812) (lf 14430134471) (lf 14430134471)) (node (lf 8389615675) (lf 9224416953340374351892) (lf 8389615675) (lf 8389615675))) (node (node (lf 52228882915351) (lf 8855274910680699322396) (lf 52228882915351) (lf 52228882915351)) (node (lf 1613893) (lf 9372026963314640552008) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 1071984265468428392) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 8560199061995336056858) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852274697) (lf 981891931754414110) (lf 9224263857341322543172) (lf 40133852274697)) (node (lf 3288702989) (lf 9371927861033094037534) (lf 3288702989) (lf 3288702989)) (node (lf 8634004080183119200394) (lf 88520752545804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 65977744687144) (lf 738672804676943884) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 26939175854093) (lf 7895990169053459496976) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515701) (lf 8855274919476792344620) (lf 1515701) (lf 1515701)) (node (lf 14027448465) (lf 1157555956050935828) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731607728) (lf 8560027918612425900046) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 84628054252200188107210760) (lf 6420178592157042720796) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 8043618184630142189620) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 91270270517286) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663316666) (lf 9224110709665224228886) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270367) (lf 8855419025868775440412) (lf 270367) (lf 270367)) (node (lf 8412634141899923931268) (lf 8043744299713359953998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376054815) (lf 6051171642093026263048) (lf 6376054815) (lf 6376054815)) (node (lf 3375425) (lf 7748380198661611896868) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92919001391241) (lf 8043465042451602014224) (lf 945864780647383110) (lf 92919001391241)) (node (lf 4228243495) (lf 8043564134837543878696) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 141302814277644) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 1044925280483049484) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 9371864802941729341456) (lf 1220629) (lf 1220629)) (node (lf 12819292327) (lf 9298086849239174463532) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 1157555956185153558) (lf 1744981) (lf 1744981)) (node (lf 138555109834932) (lf 8781532962685419290638) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 49481915793435) (lf 8043537106642709839900) (lf 49481915793435) (lf 49481915793435)) (node (lf 12819325103) (lf 9150485882748046737466) (lf 12819325103) (lf 12819325103)) (node (lf 50033349713947) (lf 1157555959272161348) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578824415) (lf 1125982378402873366) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125906229469349) (lf 6420241643651337650206) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093634) (lf 9150666044325327929434) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 761945) (lf 693629116653715464) (lf 761945) (lf 761945)) (node (lf 3424597) (lf 8781541981979301953572) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42334217707533) (lf 6198817656675055681552) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959783715618958) (lf 7896107275837910876200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929432590) (lf 1157515273717448718) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69276749652046) (lf 1126007667169984524) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 117110136283269) (lf 6346391613663047041048) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639145) (lf 8043618181331607306286) (lf 12416639145) (lf 12416639145)) (node (lf 8117540287063797563540) (lf 1157552657918656538) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139654621479094) (lf 8560027921910960783380) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 15944730714125) (lf 8043564128240474112028) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105535) (lf 9372026955618059157562) (lf 2105535) (lf 2105535)) (node (lf 120410684874907) (lf 1157540566511796298) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 8781397861293667696666) (lf 3547567) (lf 3547567))) (node (node (lf 100617059360903) (lf 9371729702649489375262) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125765) (lf 137449759055994) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105553) (lf 8560036922513145774088) (lf 2105553) (lf 2105553)) (node (lf 3441009) (lf 9224443983734231646244) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 10134560903) (lf 3408255) (lf 945847188461338662) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 8043699237328807100446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6040436811) (lf 1044923633363648520) (lf 6040436811) (lf 6040436811)) (node (lf 16040911047) (lf 1071931485487726600) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955787) (lf 7527046280379342618640) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686353) (lf 9372080988917983051816) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 725164212334313492) (lf 5436465229) (lf 5436465229)) (node (lf 9372026984762365821102) (lf 6124994650483552600078) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 118209782145159) (lf 8855274908481676066840) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094124077) (lf 8855401021365870575662) (lf 4094124077) (lf 4094124077)) (node (lf 122609976533143) (lf 1157555957124677668) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827243499579) (lf 7305604289999667413014) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 34636696838159) (lf 7527172387765978988572) (lf 34636696838159) (lf 34636696838159)) (node (lf 5100863557) (lf 8043708269816829296716) (lf 5100863557) (lf 5100863557)) (node (lf 14832804045) (lf 130852689133676) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 8560235090792355086362) (lf 3490079) (lf 3490079)))) (node (node (node (lf 39584029343753) (lf 1144021519950659638) (lf 8560235113882099269700) (lf 39584029343753)) (node (lf 4094009357) (lf 6420241649148895789096) (lf 4094009357) (lf 4094009357)) (node (lf 44535388921925) (lf 90170758299660) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108474212521) (lf 1071939182068416524) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361882121) (lf 7379517363785671557136) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482917) (lf 8855337969871575646252) (lf 1482917) (lf 1482917)) (node (lf 16174948553) (lf 738678859641421846) (lf 16174948553) (lf 16174948553)) (node (lf 16980582629) (lf 7231871352502177021966) (lf 16980582629) (lf 16980582629))) (node (node (lf 6789122479188201341064) (lf 7379409283991684235292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12684992669) (lf 8043618185729653817398) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 1125991177113255974) (lf 16711885013) (lf 16711885013)) (node (lf 68727732019261) (lf 7748380190965030502422) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319071) (lf 9298239962830412316700) (lf 1319071) (lf 1319071)) (node (lf 47834058006599) (lf 9372026966613175435342) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070935) (lf 7748272096877392019464) (lf 14967070935) (lf 14967070935)) (node (lf 3506497) (lf 9224119724561060380708) (lf 3506497) (lf 3506497)))) (node (node (node (lf 6198790635083801870468) (lf 5829873768000938803216) (lf 1126008766681940038) (lf 6198790635083801870468)) (node (lf 7449468943) (lf 9371729708147047514152) (lf 7449468943) (lf 7449468943)) (node (lf 114362968260804) (lf 141303216979980) (lf 114362968260804) (lf 114362968260804)) (node (lf 68727060930605) (lf 882796790993436684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 28589181566997) (lf 9298275985030361579536) (lf 28589181566997) (lf 28589181566997)) (node (lf 1499303) (lf 8855419034664868462636) (lf 1499303) (lf 1499303)) (node (lf 119311307530437) (lf 1157515274522755098) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114800359) (lf 945833994321805326) (lf 17114800359) (lf 17114800359))) (node (node (lf 102814874558603) (lf 7379472334386467536924) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292319) (lf 8043708259921224646714) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357895706) (lf 1157536168196784198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056895) (lf 7305649328194964455450) (lf 1056895) (lf 1056895))) (node (node (lf 1026915284316102788) (lf 8043555122140730982430) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8486466157489704943750) (lf 9372081016405773746266) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1827037) (lf 7231862342004387381256) (lf 1827037) (lf 1827037)) (node (lf 3539287) (lf 909817291930681380) (lf 3539287) (lf 3539287)))) (node (node (node (lf 41784394874893) (lf 7526983229984559317008) (lf 41784394874893) (lf 41784394874893)) (node (lf 7583703087) (lf 9371846801737359360040) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 1157532865903755278) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735787) (lf 1126008766681628684) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087250813060) (lf 7895918115857467949080) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16711622837) (lf 9371783754641110941742) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 1157555956453589018) (lf 52232641470487) (lf 52232641470487)) (node (lf 1693423836756508760) (lf 7231871355800711905300) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 51129237069837) (lf 7527082315773431414812) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105533) (lf 9150503904843137646664) (lf 2105533) (lf 2105533)) (node (lf 8191345281055680184474) (lf 141300801044554) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457297) (lf 7748515301152875118618) (lf 3457297) (lf 3457297))) (node (node (lf 1035927981128999046) (lf 6863008537417445982238) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912455614601) (lf 1157503178686709768) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925349) (lf 7453367386077380771848) (lf 1925349) (lf 1925349)) (node (lf 3375481) (lf 8560172046994641551398) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 1138823) (lf 3506553) (lf 7748524314949199642662) (lf 1138823)) (node (lf 57727112241161) (lf 7600896314765679738910) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 1157515273314795528) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908965) (lf 7453376393276635529224) (lf 1908965) (lf 1908965))) (node (node (lf 43433863667727) (lf 9371657637358869921808) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703081) (lf 9298086847040151207976) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491851) (lf 945844441963970574) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191861423) (lf 1071972167417741324) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 47832447000599) (lf 6420223625954293252120) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624059232283) (lf 9371846805035894243374) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441748119) (lf 882795697723179044) (lf 119311441748119) (lf 119311441748119)) (node (lf 2040041) (lf 747678909252026388) (lf 2040041) (lf 2040041))) (node (node (lf 990879889489084564) (lf 9371765730346996776988) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 2105521) (lf 8855401035659521736776) (lf 2105521) (lf 2105521)) (node (lf 8389369947) (lf 1157552661676752978) (lf 8389369947) (lf 8389369947)) (node (lf 3473689) (lf 7453376403172240179226) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355835527) (lf 878288798419763216) (lf 9224416963235979001894) (lf 13355835527)) (node (lf 8560118009301034107016) (lf 9298086841542593069086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120410282221707) (lf 1157555955245629448) (lf 120410282221707) (lf 120410282221707)) (node (lf 1908841) (lf 78072573444108) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 9150359758868735950864) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1523892) (lf 8855220876281263800364) (lf 1523892) (lf 1523892)) (node (lf 5436448785) (lf 891801246838079508) (lf 5436448785) (lf 5436448785)) (node (lf 62129856946257) (lf 693632415188598798) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870386419851398) (lf 8043744270026546003992) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107765) (lf 9150666020136072118318) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 1157533967026012198) (lf 5973401625) (lf 5973401625)) (node (lf 139105067032763) (lf 9224065673668950442006) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 87421577519247) (lf 8043699236229295472668) (lf 87421577519247) (lf 87421577519247)) (node (lf 112713432342661) (lf 8855419052257054507084) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353181) (lf 1157562559160598638) (lf 16980353181) (lf 16980353181)) (node (lf 3522863) (lf 9224416956638909235226) (lf 3522863) (lf 3522863)))) (node (node (node (lf 110512261111943) (lf 5756068777307456864272) (lf 9224416979728653418564) (lf 110512261111943)) (node (lf 103365905588388) (lf 9150359772062875484200) (lf 103365905588388) (lf 103365905588388)) (node (lf 59928820162629) (lf 141300398063628) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063176) (lf 84669643309068) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 97316511015049) (lf 7527172381168909221904) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638307581975) (lf 7896125292435443646508) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 909815645481811990) (lf 6107619411) (lf 6107619411)) (node (lf 16711852213) (lf 747675610717143054) (lf 16711852213) (lf 16711852213))) (node (node (lf 1269787) (lf 8043492070646436053020) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 9371900852629469298742) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278171) (lf 1157536168062566468) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609606779068) (lf 9224254824853300346902) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 28590255439909) (lf 6420223629252828135454) (lf 28590255439909) (lf 28590255439909)) (node (lf 5772001351) (lf 9372026969911710318676) (lf 5772001351) (lf 5772001351)) (node (lf 17114587351) (lf 6051207670890045292552) (lf 17114587351) (lf 17114587351)) (node (lf 3490121) (lf 882795694166409252) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7379454317793767399556) (lf 7379400270195359711248) (lf 1071972167417954386) (lf 7379454317793767399556)) (node (lf 105015105872015) (lf 9371765736944066543656) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104534087) (lf 725162012908371982) (lf 52232104534087) (lf 52232104534087)) (node (lf 61579966644268) (lf 91266713174028) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 117108525703317) (lf 6420169582758764707864) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639543) (lf 9372026947921477763116) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785941) (lf 891801247240732698) (lf 121510330785941) (lf 121510330785941)) (node (lf 16711868599) (lf 8559982885914686996500) (lf 16711868599) (lf 16711868599))) (node (node (lf 120409073868939) (lf 8855211860285916020764) (lf 120409073868939) (lf 120409073868939)) (node (lf 516153) (lf 8043744288718243676218) (lf 516153) (lf 516153)) (node (lf 121510733373595) (lf 108862456561734) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105597) (lf 8781388854094412939290) (lf 2105597) (lf 2105597))) (node (node (lf 29689901285415) (lf 7379481342685233922078) (lf 29689901285415) (lf 29689901285415)) (node (lf 40136939708425) (lf 10805583884) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810649) (lf 738665112927502344) (lf 1810649) (lf 1810649)) (node (lf 3408225) (lf 8781596025174830497828) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 10000343173) (lf 3416479) (lf 9224263840848648126502) (lf 10000343173)) (node (lf 128104447402149) (lf 8855274911780210950174) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 1157532865501102088) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876133) (lf 8781559980984648679432) (lf 1876133) (lf 1876133))) (node (node (lf 42884040736783) (lf 7600815242275805528080) (lf 42884040736783) (lf 42884040736783)) (node (lf 11879702673) (lf 8855419032465845207080) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 88520216379406) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773452495) (lf 130849266565132) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 47282624118807) (lf 7895981166252251250712) (lf 47282624118807) (lf 47282624118807)) (node (lf 12685107355) (lf 9371864819434403758126) (lf 12685107355) (lf 12685107355)) (node (lf 122609976631495) (lf 1157536165915082788) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 891794097328144404) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1302559) (lf 7822257242551085383708) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 9298140907827865796680) (lf 1630403) (lf 1630403)) (node (lf 8389369933) (lf 1157555960211685458) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 8781541976481743814682) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 878297595452440606) (lf 7748524331441874059332) (lf 7305658333200028598407)) (node (lf 475180) (lf 8855419026968287068190) (lf 475180) (lf 475180)) (node (lf 129206509461643) (lf 141296773742604) (lf 129206509461643) (lf 129206509461643)) (node (lf 66527500509225) (lf 909808493555515404) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574514024582) (lf 7379481334988652527632) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11363464596172608667668) (lf 7527109346167288709164) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027448525) (lf 88520619032596) (lf 14027448525) (lf 14027448525)) (node (lf 132507192074417) (lf 7305649321597894688782) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 48929945346069) (lf 9372080980121890029592) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107381) (lf 9372062977818008420398) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 1157540564095877158) (lf 5973286937) (lf 5973286937)) (node (lf 138004481663163) (lf 7453223278585886048278) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 8191210140627843104910) (lf 8043735265026314502172) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840311429) (lf 9372026965513663807564) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376087583) (lf 74774038544392) (lf 6376087583) (lf 6376087583)) (node (lf 3522871) (lf 7231871364596804927524) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92919001325701) (lf 7526956208386795044880) (lf 7748542346939895201862) (lf 92919001325701)) (node (lf 103365905588388) (lf 7379481348182792060968) (lf 103365905588388) (lf 103365905588388)) (node (lf 59928551661581) (lf 141300800765964) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 891802890870751244) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 936845490254913678) (lf 8043699229632225706000) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416639127) (lf 9298077842039919706156) (lf 12416639127) (lf 12416639127)) (node (lf 117661972979906) (lf 88520753250326) (lf 117661972979906) (lf 117661972979906)) (node (lf 15369674933) (lf 7748515294555805351950) (lf 15369674933) (lf 15369674933))) (node (node (lf 50031738740763) (lf 9371657643955939688476) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 9372026953419035902006) (lf 8523341871) (lf 8523341871)) (node (lf 52232909840411) (lf 1157552660737228868) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711704186097745982) (lf 909809595349286934) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99517413531813) (lf 8043537107742221467678) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 9372026971011221946454) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587295) (lf 7453178234893030866952) (lf 17114587295) (lf 17114587295)) (node (lf 3457359) (lf 7748524313849688014884) (lf 3457359) (lf 3457359)))) (node (node (node (lf 111061010333835) (lf 7895909104260166680592) (lf 111061010333835) (lf 111061010333835)) (node (lf 1071961176731410598) (lf 9150422822457658785832) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61028197523471) (lf 738668406630522894) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574767) (lf 945863679390810124) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339626117) (lf 7895909108658213191704) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639529) (lf 7600878309163263246382) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 945844442769276954) (lf 14564368581) (lf 14564368581)) (node (lf 15503909047) (lf 7305649324896429572116) (lf 15503909047) (lf 15503909047))) (node (node (lf 981886983818403978) (lf 7527055294175667142684) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564857) (lf 9298140900131284402234) (lf 1564857) (lf 1564857)) (node (lf 122610245066907) (lf 1126008769299300422) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 7453232287984164061210) (lf 3449251) (lf 3449251))) (node (node (lf 100617059377319) (lf 8043564129339985739806) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877768) (lf 108862456733766) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777873) (lf 7305658325498614562824) (lf 1777873) (lf 1777873)) (node (lf 3514795) (lf 9224416962136467374116) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 13221666949) (lf 3539325) (lf 8781559997477323096102) (lf 13221666949)) (node (lf 128104984289445) (lf 7600959365160463040542) (lf 128104984289445) (lf 128104984289445)) (node (lf 49483258363979) (lf 1157536164036034568) (lf 49483258363979) (lf 49483258363979)) (node (lf 15638257863) (lf 1044909887589253128) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124972175) (lf 6715389541134645952528) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686381) (lf 9372026945722454507560) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 1125988427059118094) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 6124985643284297842702) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 118209782161559) (lf 8043564126041450856472) (lf 118209782161559) (lf 118209782161559)) (node (lf 16845856923) (lf 9150512897748741242926) (lf 16845856923) (lf 16845856923)) (node (lf 118211661586583) (lf 1157552658589745188) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727731871803) (lf 1071938082557493268) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 34636696870927) (lf 9150422815860589019164) (lf 34636696870927) (lf 34636696870927)) (node (lf 46734412161093) (lf 9298276015816687157320) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853197) (lf 1157555961688080488) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 909811794372542490) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926016521) (lf 1080971123556745246) (lf 8560199085085080240196) (lf 40134926016521)) (node (lf 4094009381) (lf 9298239963929923944478) (lf 4094009381) (lf 4094009381)) (node (lf 8634058123378647646346) (lf 141297310679052) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506789404873) (lf 891795194289242124) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361898509) (lf 8043564121643404345360) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685058197) (lf 9297996777246626889772) (lf 12685058197) (lf 12685058197)) (node (lf 14027432137) (lf 1125988427461771284) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464106941382832) (lf 738668411462385678) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84628054252200188107194376) (lf 6641539521041959993372) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058221) (lf 8043744285419708792884) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 141298385125414) (lf 16711885015) (lf 16711885015)) (node (lf 1135045110511911098) (lf 7231871356900223533078) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 270365) (lf 9150566931048665137180) (lf 270365) (lf 270365)) (node (lf 8412670170696942895236) (lf 8855419053356566134862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523604047) (lf 6124958618387998687240) (lf 8523604047) (lf 8523604047)) (node (lf 3408193) (lf 8560036937906308562980) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110511187435657) (lf 8855121781696298680336) (lf 8781596043866528170054) (lf 110511187435657)) (node (lf 3154436111) (lf 8855220874082240544808) (lf 3154436111) (lf 3154436111)) (node (lf 121509793849541) (lf 10805411852) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250187) (lf 90167201529868) (lf 16846250187) (lf 16846250187))) (node (node (lf 29139004497941) (lf 8043708236831480463376) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292311) (lf 9371873825534146887724) (lf 12819292311) (lf 12819292311)) (node (lf 46734814781461) (lf 1125988427595989014) (lf 46734814781461) (lf 46734814781461)) (node (lf 136354744402100) (lf 9224254820455253835790) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 49481915809819) (lf 9371702679952213475356) (lf 49481915809819) (lf 49481915809819)) (node (lf 12819325087) (lf 8043699252721969889338) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694811) (lf 1126007669787672644) (lf 67626072694811) (lf 67626072694811)) (node (lf 17114718399) (lf 9224443976037650251798) (lf 17114718399) (lf 17114718399))) (node (node (lf 99517413499013) (lf 6862963501421172195358) (lf 99517413499013) (lf 99517413499013)) (node (lf 7896134315035445444742) (lf 9298239996915272777818) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1056857) (lf 8781343808202534502408) (lf 1056857) (lf 1056857)) (node (lf 3539285) (lf 9224263839749136498724) (lf 3539285) (lf 3539285)))) (node (node (node (lf 42334217805837) (lf 6346391609265000529936) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 8043681228427855724584) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858300615) (lf 747686058359308302) (lf 114912858300615) (lf 114912858300615)) (node (lf 69276749652014) (lf 909835981346619404) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 810733705035423876) (lf 6420178589958019465240) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416639129) (lf 8855274920576303972398) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 88521021685786) (lf 1761367) (lf 1761367)) (node (lf 136354878636214) (lf 738671709997269012) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 33537051025429) (lf 8855220867485170778140) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548473) (lf 9298276008120105762874) (lf 1548473) (lf 1548473)) (node (lf 138003407855771) (lf 1044946175029739594) (lf 138003407855771) (lf 138003407855771)) (node (lf 3383707) (lf 9224119719063502241818) (lf 3383707) (lf 3383707))) (node (node (lf 819750800968704134) (lf 6862999530218191224862) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128106595147973) (lf 88519812939784) (lf 128106595147973) (lf 128106595147973)) (node (lf 1712289) (lf 747672312182259720) (lf 1712289) (lf 1712289)) (node (lf 3457393) (lf 7305793449980110340134) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 11208302727) (lf 3441023) (lf 8781596026274342125606) (lf 11208302727)) (node (lf 8560118009301034123428) (lf 8855355976573503766558) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 120410416455883) (lf 1157552656710696968) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911015) (lf 738668406630367244) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198697611) (lf 7600833256674315042832) (lf 113811198697611) (lf 113811198697611)) (node (lf 8855234388183685070992) (lf 6862972516317008347180) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465225) (lf 1157509776561881108) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762097385646) (lf 6051225688587089690638) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 819742003801809030) (lf 8043681219631762702360) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4094124061) (lf 9150548926545760272430) (lf 4094124061) (lf 4094124061)) (node (lf 14967038103) (lf 1125990077601628196) (lf 14967038103) (lf 14967038103)) (node (lf 8255135803) (lf 7453178242589612261398) (lf 8255135803) (lf 8255135803))) (node (node (lf 52228882882575) (lf 8043681221830785957916) (lf 52228882882575) (lf 52228882882575)) (node (lf 5637734469) (lf 8855365009061525962828) (lf 5637734469) (lf 5637734469)) (node (lf 16980353237) (lf 141303216980076) (lf 16980353237) (lf 16980353237)) (node (lf 3457321) (lf 945840591391571994) (lf 3457321) (lf 3457321)))) (node (node (node (lf 39585103085577) (lf 981891933633462330) (lf 945863681135755332) (lf 39585103085577)) (node (lf 7315234829) (lf 7379472340983537303592) (lf 7315234829) (lf 7315234829)) (node (lf 51132458688581) (lf 141298250317836) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803273) (lf 1125982378402168844) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44533509398537) (lf 7527091316375616405520) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482901) (lf 9150485875051465343020) (lf 1482901) (lf 1482901)) (node (lf 14027399313) (lf 747686058896179222) (lf 14027399313) (lf 14027399313)) (node (lf 16980582613) (lf 7305658328797149446158) (lf 16980582613) (lf 16980582613))) (node (node (lf 7969714099905612644488) (lf 7526983236581629083676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980091053) (lf 8855337975369133785142) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 1157562554328760358) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227553884) (lf 747680008763654166) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1319069) (lf 9372026939125384740892) (lf 1319069) (lf 1319069)) (node (lf 47284235075655) (lf 9298276019115222040654) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967070927) (lf 8559928836122088685576) (lf 14967070927) (lf 14967070927)) (node (lf 3522881) (lf 7305793448880598712356) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7379382255801213173892) (lf 6346382602065745772560) (lf 1044946171472969802) (lf 7379382255801213173892)) (node (lf 61026049777679) (lf 9371756729744811786280) (lf 61026049777679) (lf 61026049777679)) (node (lf 120960239378634) (lf 137449758998540) (lf 120960239378634) (lf 120960239378634)) (node (lf 62129722466349) (lf 891803990382395404) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46181367611413) (lf 9372080975723843518480) (lf 46181367611413) (lf 46181367611413)) (node (lf 1499287) (lf 9298140892434703007788) (lf 1499287) (lf 1499287)) (node (lf 14564368595) (lf 747686059164614682) (lf 14564368595) (lf 14564368595)) (node (lf 17114800343) (lf 8781596013080202592270) (lf 17114800343) (lf 17114800343))) (node (node (lf 120407060603019) (lf 7527046286976412385308) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325175) (lf 8855364999165921312826) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439179) (lf 945864784204152902) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056893) (lf 7453223280784909303834) (lf 1056893) (lf 1056893))) (node (node (lf 1026919682362613892) (lf 9297933719155262193694) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 9298276037806919712880) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 7305649318299359805448) (lf 1827033) (lf 1827033)) (node (lf 3359067) (lf 8781559996377811468324) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1171471) (lf 7600770206279531741200) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 8855355982071061905448) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967695) (lf 891801246435426318) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090799) (lf 945866977925742604) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087519248516) (lf 8043492068447412797464) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416524441) (lf 7600959373956556062766) (lf 12416524441) (lf 12416524441)) (node (lf 47834326425623) (lf 1125988427864424474) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693423836756508728) (lf 7305658332095684329492) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 51129237020685) (lf 8043591149838238384156) (lf 51129237020685) (lf 51129237020685)) (node (lf 1515697) (lf 9298077857433082495048) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675162) (lf 1071967772794011722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490065) (lf 8560172040397571784730) (lf 3490065) (lf 3490065))) (node (node (lf 1035927981531652230) (lf 7379517371482252951582) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906183) (lf 1157506477221642248) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876163) (lf 7748515291257270468616) (lf 1876163) (lf 1876163)) (node (lf 3408249) (lf 882796793678037030) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p34221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dac5a7876916a2468c3158a6700b223040298047107a17d42f5838906fa118c22f83a3074a46948d58aad00e2261c8d6c18b00da00328d5c7650ed62d3c3b48b510c56299c3b3838706fa093c8d4c1cf0db546963b3876516a61da43b58b4f070e0df462c865d0db6446455651a38eca1dac5a7876716a617d42f591a90cb62d1459991a52346118a599c7650ed62d3c3b38b530cba2ab43b48b51070e0df417782eb14ce446459951a58ed21d9c8d28c1f0c0e1b428d2c7650ed22d445a385290ece2d4c3ad8705100a1dc43cf876b169e46a432d8b450cba2ab42fa85eb070e0df48d28463049e0e940e2820b0db6073c53351a98eca1da45a88c232356364c2018d6907be46a429283c4a3570bbc1788a6700b624628d4cc231b26101c3b2876b169e46948d487f50ede20043b48b510eb61c128d4c7650ed62d3c3ad85f50bd61aac25291a788c62d128d2c2870512299c02c88c0a3471d943b58b4f0ece2d4c1d18b450cb6308c2038d92a34306344c3519f901e20328cec5f507120e1c069519b89b21f2c3ff519985561b4a8cbc7ab100620423c5c7750f1546563b4860123271d94379519189e61b428c7c14d0e2e34028c6c3a30da11a7e62c82391a351a7634f86010d39462e2f883890706050400e8144a3130c5c15451879b3e096469b51859ae211a46d351838c1e42928c0c06902e145fe30d8696a2fb0c5c0b4517b8c3a0f728bcc12b008145de3b387650e6215dc8465175870e0dd4016802704d942b61c990aca2e7145c1ee517180560f728b7c069001945b635d8d8ea2d7166c0af818a82c30d5c0b081aea2d30a4c0e7821ca2cf1d8429285a90bb50f761c783dca2af12dc8ab51398bc61d9489c516586ea178c0d7516382ba00328b0c75d0b061c742ed874d225a1f928afd12f0ea1457630881dea2b7182c0ef5159810a020c47b51578746103289ec38d096216fc8a7913d0bf2107c29d83b88d731dac25e86b8988f3114623838aa2ab178c2f2838aa2a70e8c2ce845aa2a31dac35c514f8b2a165c1dc514d91f6020448a514b8f6e0daa8a4c35506b60aa28a3c6a50cf144f6258913d0bf1285e20f845e93cf285c042808313cd285e50b808115fd451610e82270c3207fa8a1c38d076d44be897836aa283073c113513f857a089a89ec3f5092d44ee1c783cd001944e624b849b0caa1a6289bc6590c0944d63ba87f0a2671dbc40051318bb61e3c40787e68fdb195430247cb901e1f4a3d1c7730fda176a229c3cd005d090e2c786610486114c3d187ef0f9544be3da912d90362062895c225005a103a894c76d0ffe1c02684cd091a0e0e2a893c609076d449631181fca2471894302512189e603e288fc6230c090b5618a82d50551447661f8c3d0715446e14983372233073c12251179a3e34841c55115838244142f8838aa227200c3d5413d838204f2651cca119460e2a479c1bd038223ca880c653220144461c984e909a1443e181910d857e0a9a885c53f2209442615d80f6a20f0af41524143838215040a151058382050a0d4c1bd06ae06a2881c65321fd440630e8604a1ff186c30250fd89fa13ec2ed50fb89da134287cc7530c361be287bc7530d411ec640d87b0a1d70e4c87550f58ca618121eac38f07a91d463ae85b70ea143ce3ae8750a1e31d7c2c9836b030a1edc877c80f0f1d43b63b186a906d61fdc3fc87baa1d713ac26842c7871a0fdc1ea42c5858a0b1c1b550e98c1e18123ecc81b0fb1439e40d87cca1cb0c0c15450e385820782870c76b0ece1d945e1866f17752c3e3b587670eca2cc4595865b161d436e1c383750caa09ba537c5f50bd60074006801308c529b61c3837d0032093a534c76b0ed229bc534862914d942363b587670eca423432987330606436c34c90df84a208c286ec2570461436e30d908ca1b3006c0534bcd8ed61da45e650d78322055a86ac76b0ed2434e32390d187be0f0a867c0130019433600a800c969b1dac3b4862d0c5e2d325e6c62d0c5e2f32865c60d0c0943260ba8154a18f007400650c584b208b285ac25f03d9423684687670eca42d439950c387ca0f0a860c17501c542fe00a80fea17b17ec3b587690bea17c430b840d0ca142ee27486d0a1731da43b384ed0da142d618190a7216a367a85bd0a5048d42d6117823f18b942ce12b81e8a15f10ec20d50a7860641fa852c7690ece0af43694aa98ed61d9c8538aa8a147343c1028d7895271dac3b4876515362a4c3378a58a11b1d9c3b28657211a1cd485285eb0bc615f42a286012146367c857841ca13f427c15450af88d242c46b450a3a14a151485190af083542c63b487650a2a1bc2857c44518b942b627483b8a14718043b48765214542ae119822ca1530e8c22c50a78ed61d9c32f86611651429630087690eca3604851c25921431bcc84fc2c303d92aa6554865b154d423630087690eca4234379509d8046003284dc241088a42660ba807ca12f006c0065095845e424e11d8d1ca12311041d0508f8ed21d9c369508d8bfa422e3b3876921130a843695087847e1114564508585be148a841c51709a52f5e32f866117ad420623483c6a0ff0964118507d84b2365a83dc469083941e63b487670eca1bd437882a10bf61b4a83bc2dd20eb188c37950739b1e0964697507189520a1c31686a8a0df0e1c1c181ef043d) (ReplayFast.packedGroup 6 0x479c00652158ed61d942f8838306d20a1405a8a97034a016c51c8113220902e63b2876b0ed22f84909852d172a14945e785d10f06483449682eb0f6e1e6c3b38be3065a06dc3ad8c370226045c51c805306920dac0d2828501722a5c02d8bf8a4271d943b5876917c20bac3ff92118eb61c02907c05500ae039a906c2eb036e14c406b8132a4171da43b290768f3f1fe43cf51c583724712904c7670eca1dac5f185930b1626fc0798bc6a3271da48c950bb8ed21d9c85d478590061e123dcc7b906d5481e3048646a40b182c302520389221a72900c649040207a289cc76b0eca17d489c869ca3df1854323513b800e00043b587650ed2178c1c4838707060dd40158027005a06c4112821d1472185c30591ef0c8e2f3c89d8105177a020c63451ff80661d943b4876b17c20bc429881b90eb617d42f88785100204d408091fd23f6103a8fec00700021dac3b285e307120dd489d8027177a2ff40d88083147147ee3138702a3f306e409b80c523ef1e14401877aa3eb17d42f883870706089420791baa3e717d42f58323217247c63068458a3df1dac3b285f507120e1c1e9802107a22ef40688b9511b600d40418bfca3db097469d47ad90361eb28f5c57f0e161d028f4c1b7029616bc898d1310305479e3b587650bea17ac1c4838706fa116c213806b00da108c5ec80cf031645945de88db137e28e4041814b18d9479627f8bcea3c70bc4380813723c3201c8efc7ef0f1141f683e8d32a3bb349c12c8d6ca39b18b48e651db8ed61d9430f826b0d3147666b28d7908d2365a5e8c76b0ed21d945f08b9917822f4459783bd0ce235b28ebc2e30de546f61968184955b46f45568d4307d2353a53ec647008e1922073c76b0eca039c3148a7c81cf1dac3b280e7172945061c38383228146be31591aea35b1e643f240958bea0e241c38095019d1df62f5838906fa46b407c47718ee21df23ccc81b0f31475600b83b8a38b04dc5a58184a32f0afc36a4d1b8ed21d948e243238646297e15f8a4b85ba0a92191c0d5175e1da43b387650eb60e1c1c19183057e474c5a286072372087c6c98d371a36081454d8a9d14be292c2c7832305d61d0c8cb82aca38b148437851bd955a0fac8de51b98ed61d9c3b291b9238a2f8a8e9c7690ece0afc36951d189aa0e7a8e7c0d311b529f63178a9681cf18ac53e40e58ed21d9c07380e50da9473601b8c1ea3971d9c3b2876917ca1dac5f185f50be210445cd8629006a307a8e4c5230de10f8e3b387650bc60dd41c481b114761da45f2875b0bea17c42058c8d1a9e35946668b9b033e0f8c8e3c5db0e0a44cc3f451c58cbe2baa8e1cb310ce22f0a8e0c0010582183c07b804303bd46fe15f80fea3731dac3b291b8a37b0f9c6b251bb8ed61da4328876517c224b454b8b950c5e00e460f51b98cb6198457351b78ed61da42fa85f1070e0e0c10e840d0c32191a8dac4f3118146ce30386d2a363101c1da47818ed61da430c82150c911dd63ba8780a35f00cc60f4bafa3062d148c187650ece2ecc3b58baf15a246ae32e869ea34f185432451a58c1e077a8d1c02301a144ae1b587b90ede42f64008700a12f17d42f883870706011c8954c0f805a08925a9c5f507120e1c02c80d296a3182c3b587690c32083c3244b4fa30609125a5c78f101e1e0a3fbc7710fed075e0eb824e968b0e1c1be8246968719740388c588ca319442fd864e955b304c60783e5183d29be38283f1100a1f163fc87c494cf00644c3c013044d24661c38383043e089441ec011212d014e53387650ed62d3c3b48b5100a62d0c314852d09521d9c5a9883d0eb617c42f5838907060df485e86070da6468c55682830cba0cac35587f30fea1db43b7880d10021d0c38285930b0e163c178898716962d1448c80f3031205140a0815f14dd468e85e86070ed21d9c3b580530da619448cec38706fa446285ec7650ed62d3c3b48b5100a62d0c314876716a6364c32e8aad16670e1c1be824a94cf1d943b58b4f0ed22d440298b430c521d9c5a9883d14ce2d1c5368aad166619746c94b478c1a0eda533c765168e17ac2fa87650ece2d4c3b58b4f00a62d0c8d3865b072e354a460c7690ece1b6e30686d080a71d9436d8b4500a600c42fa8389070e034c8d288c08db7014c018876b0ed217d42f886db14ce0e8c20890bd0c0e1922533c7650ed62d3c3b48b510db6299c31582ef00a600c43b38b530eb617d42f885eb07120e0c5a385290b161c143ff876d0fa6467446080331232051406a91a189b60e542314b338c0e46a236dc05300621d943b487670bea17c42f58389070e0e0c1be8b332346189c208822707460e945a386db0582468465851a39666364c31e91a323531da43b386d0a3472ccc21d83df09aa0e8c1cd8d52966717d42f584630eca1d9c5a98b3300a600c43b48b510eb617c42f5838907060df41ca83a3168e14a42c591a30c4e1c143ff876d0fa6136c06a91a1828a246406c91a0a3471d9c3b28b5307461da41d2876b169e014c018865d155a0e1c1c191a9044d014e3b2876916a21dac5a7876716a617d42f883870706468c313862b14ce014c6118411044e197432d8611155a2d140e783a30db5014e3b2876b169e1da45a891a30c56299c02c88c100a62d148d2c7650ed62d3c3b38b530cb60e1c1be8c5900ea092c55640538eca)) (q (ReplayFast.packedGroup 6 0xc400780c302821dec496876f05e242f205dc7670eca1dac5f180bb16ea1c5c07540bb8a8a014c0a380b902021dac3b285f107120e0c1d38141017a24b406b8b390542465405d43a78a8a014c036817302d6051c20980b90ece1d943b58be3065a164c0db88430bea17ac1c3837d01aa06043c687770fbe156c260824b15ce02ec3008163001a005400b846308e1058e2f1810106ea0e240d887690eca17c401391c88177178c05c810106ea0e24029806d02e605ac0d8876b0eca210c2fa85eb086e10e423180a10176003205ec0b902021dac3b285f107120e0c0a08c33017a24b2075c053028e104c3b387650ed62f8c19685930eb615743ef877710161d0204ac1411259014e05c81010ed61d9c3b285e307120dd40d68a39012a2f640a585af187603ac496810300a602f406b8b3902c6340432b873082c71d9c3b2876b17c61c5c1508b74817b1d943b4876b17c20bc4298876717c60cb42c981b70eb617d41c4838703021e3c3b687830fce04dc2ed8031017a473a075c0b902020e242fa85f10bd60e0c0a08323236a118a04ac0b902021d9c3b2876b17c60cb42c981b70bea17c42f5838907060254075892d028203540c0879506461dcc40a879a81d71d943b58769012a1d9c3e68bc701b2465c64f40958eca1dac1ba85e3017204041c481ad14720df40ca814916ea02545e38163125a036407541638ed61d9404a8bc706ea178c05c8101071206b451c814916ea06542f8838306fa050406a80eb874e1c2c18c40958eca1dac05c8101071217c41c187cd125a05043b2876b0f9a24b40758095084e0c8a04ac7650ed60dd42f180b902020e240d68a3902922dd40b18843012a00323e6c7650ed60dd42f180b902020e240d68a390ece2f8c3b48be10eb617ac29882f1020a2f3c265857f0e16127e19685930e8244a440643a78ece1d943b58be3065a164c0db876917c21d6c2fa8389070e14a43a0880d102220543b6876f0ee61e0c3f387d50f2a176c26d91bd08922ebc20f8bbd0942127c46d8b9501a62d4c02b8031152e24b41778136822f118c19140bb8ed61d9400b8013074e0eb45ca8bc70176045a238c37d070e09145d791b90d3d058e1be83750cae0c6204ac7650ed60dd42f180b902020e240d68a390322210c1c3838306fa1f342388baf086a025446d8073185e006c012911517f208740b1892c88e3104c3b58765083e11c45de47cd8172064408081730be20e0c3e68c2f02ea31948a091c12209450605c8191185e05d4632800102e644223e6c1010ed61d94421838707060df41ba801b004e009488a91f50f6f182c292c6150c0911c63b2876b06ea178c05c8101071206b451c8195032217d41c3838306fa1edc405880d10221ddc3b6876f0f9a1f9c238801b004a034c88a821d11b624b454b91ff237511c63b387650ed62f8c2c981b70ed22f843ad85f507120e1c06788db0942176c23885250a5a0f123dbc7650ed61d9c5f185f50bd61e6e231832d0b261d6c2f585e30c1a42ec8f540b9a3061dac3b2838707060df41ba824f15ce02e43cd823b22391e6e05c87650ed60df41c39183049e08fc57340b98eca1dac05c876d101a1d9c5f1832d0b261d6c3a146db80ee3162175c611076d0b9e2fa85eb070e0df4036824b0487117c8dc8bae839f146416f86f483430bac157416380662a5a08bc7650ed617d41c3838901a6236c2f88383028a2ffc01a892c82271d943b585f5070e0e2406988db0fa61e3c3b38be30b2606dc3b48be10bd614a405d91bd09b601cc1ca8463175d02ee3b587650be20e241c180d501b2051449640b98ece1d943b58be3065a06dc3b48be10eb617d42f88389070e1e0c3ff80b9167202ec496853105e204d4099803101b2034c5e388db006600d454b8b95022607140e78ae700e2045c8fd8410822f0a041ca83a3175e129c12141138eb60e1c1c191fb044d02ee3b2876b01722ce43ff88430ed22f843b385f107120e1c1c1837d06ea02ec0a09115001e03b45e383230a52044c1778a970086003436d91e682271d943b4876b24222f8205dc7ff0eca1da43b58be10eb617d41c4838702262f3c29280bb11b6034c9078055152e0446177870281771d943b4876b17c2044c5e7852501722ce43f3879b0ece2f8c2c981b70eb648540b1836705de0b9c54b8053022e044409c8a390b6a176c0d280bb016e2fe20b1c7650ed6044c5e787ff0eca1da43b58be10a4a484208bc389070617c40a2803123161d943b4876b17c214943f387790ece2f8c2c981b710861d6c02d804f172a12ac2ed9167018616d45ec807f147245940b1800c82271d943b580b916721ffc3db876717c60cb40db876917c21d6c2fa8389070e044c08b8a3900a60b9c1a4836b034204e407680d3178e236c294828505021c1454b8ae70c4e45020d0c7650ed602e459c879b036e1da45f085f50be20e241c38383028a484c90a88db00aa033c907865100fe32b462a8175034148563b58765050a0a0454b911b15cd484e3b5876500ae016c46d8285152d02e63db879b0f061d9c3b2876b17c60cb40db876917c21d6c2fa8389070e0bac906892d2426174429285290a5a2f3c5e38b95242e044c08b8a3900a60d241b581a500fe033c46d92150171485e3b58765108617c41c4838707060df41ba8141222a03ac19184f3008a) (ReplayFast.packedGroup 6 0xe240c58053071e1da43b387650bea178c1c39183048a0edc39985fd0c02195c368857d08be132c07583db001a013406943b786fa0e1c8c182450bd60e240c587650bc615fc00682a7057e0edc5d784712372090c4b543b78bea17ac23183af21750e9e1be80430ece1d941c383a7230609141db85d116f246ac55c45d186fa0e1c8c182450bd60e240c580430ece1d942e88bdd23562b822e8c37d070e09143b3876507060dd40a689c312d61c5c2adcc610472445a1dbc37d070e09143b387651876340466e823915d62b8438b8ab8874f1d9c3b2873485cf0e3c3b487670bea17ac2428433087217f430083d90da20ab61d18462822f0e3c8414053870e0df45a780528177053c6804053855a17ac1be83890176062c029860100d60e3c2fa85eb07120e1c22f8baf01d646e406980931afa31641ec844307f2354a029c06b00a617ac1be838903161d942fa845f175e03ac8dc8243012602444bc80430eca045c6cf867113590ab62f5837d071202ec0c585f5070e0dd40678b33055a03ac21384230852045c13982e70bd60df41c4818b00861d9c3b283a7138619744b543a7871245942fa8387019e010c3b38765074e197446f8b31178601c40428c2e874f010c3b28ad7155627845708671029633f2173c38706ea09cc2fa8389019e1d9462c8c911b3e097445d897900e22aaa075cbaf237203aa156c5f5070e0e2406785eb06fa062c3b2845f175e0c8c8dc824318b202f4439424399f231640ba8cb0834305340a48a3482231d94088897882c70c2c11741178ed61d94089c61d0d2d04463b3876516622c948c78afc81e3053468040bb8bea17ac1c4838706fa0b9c0368069019e014c0c680bb175e03ae3b2838706fa316412580e5817a21cc03b88aa817b01cc03a896a817717ac03685f508bd014e2fa85eb08be0c8a021c7650ed21dac5f0837d0bd60e2402189bf031a0354072892d0372014c018875b0a62478a029c0530eca1dac02189bf06fa17ac1c4818d0ece1da42fa80bb0daa13cc23140bb8eca1dac02189bf06fa17ac1c4818d0172039402988430bea03cc05d80bd0efa117a05ec7650ed624b42fa83870712034c46d913b00562a5c8dd803323f902ee3b5876506fa17ac1c48043137e06340798bc7241202e43b48be101ca24b4178853100a60354421875b0bea17c423183950c1a136c1db87d3081e1db431387ff0e0902e63b4876701de03c436a40538eca1dac1c485eb06fa010c4df83230319010e3b2876b0bea0e241c3838306fa0dd405c810100a6034c88a88db125a010c5d7807317f204ac1918c32812f46e462c40438bea010c04ac5eb08bd014e02185f50bd6014c22f8bae80a706dc3b387650ed62f8c2c9832d0062014c5e38095012e060c1c3837d00ee2d3c57340978f1e1db43ff87650ed600c40298bc7012e24b43b48be10a620bc490840a399da111461d4097812a010c05c81010ece1d943b58be3065a164c0db876917c21d6c2fa85f10bd60e241c3838306fa050407680d5167206043c887950ede1dcc3d5881503421d0c0e2824f0485025602180b902021dac3b285f10bd6178c1c4838306ea051c0d68a3902962f642be87cd125a47cc0a04053808602e408087670eca1dac5f1832d0b261da45f0875b0be217ac2f1838907060dd42948053028e06b451c814b17b216042be870b09821d04408876f0faa136406a80d90129014e3b287690ed62f84294876717c6010c05c8101065a164c0db85f50be217ac1c48383017624b40a080d503021e443b787d509b60e5422d8322808702e408087670eca1dac5f1832d0b261da45f085f107120e0c0298147014600c404b8bc7017624b40218140817714a40db82f101b204dc5a5818080871d943b4876b17c2025c5e385290ece2f8c051805300da051c1968593036e05cc421875b01aa003c0c0800d01f21e3c02180450eda2a5c07387ff0221025e05180530ed61d9404b8bd90aea01b405c85f50be217ac05d811709e902ee080876b0eca210c2f885e307120e0c1ba8013001a006c01081b10a4628e45e78105125a13cc0a040a38ed61d9402981470176028c5e340bb8eca1da43b58be1070e0dd41be83830172040488a892d05e214c42fa838901a6236c3b38be3065a164c0db875b0be2036408981810eda1e443c187ff0ede04dc38287d5006a189c26d8b95072a1042051c7650ed60e1c1ba837d070602e40809115125a17d41c480d311b6014c04b8bd90aea01b442185f10bc6028c00680bb017a00cc54b9097227618e42918163179e041451c40bd8eca1dac2fa83870712034c46d80b9020217c45fc91fd00e6455c5d740bb8eca1dac1c3837506fa0e0c0809115125a17d41c480d311b617c42f18b95237600d489d8c1b0a46479460940a38eca1dac1c3837506fa0e0c05c8101222a24b42fa838901a6236c029809717b215d42bc80a3172a00d461586bb1835028e3b487670bea17c42f583a9082213d407a91b2812f014c03680b902021d9c3b2876b17c60cb40b988430ed22f843ad85e307120e1c1c1837d06ea151405d85d10ba616ac2d78bbd147206c403f80970146028424288db165609ec0b7800d241602f488a892d23ea0bc431386150e061bcc3ff82a10eda2ce43d480d7055902f605c8101036e1d943b4876b17c21d6c2f883890706))) (q (q (ReplayFast.packedGroup 6 0x1dbc19187670eca1da45f2876b0eb60e242f5837d00a6012c027818d1386014449782f10a621c1440088030ef601545a991a680ab06dc01880430ece1d941c3837d11be017414484ad04320eda028c7670eca0df419185eb071206344e181b7050e014c02784070062189c3b7876917ca0e1c02b805b11be2a74177805100e242dc5754051808612b414485f50bd60e1c1be80c50efe1fbc3d0820b038a093c2318096809f0df4191828700a61dac3b4865104321d9c3b283890bd606344e1804f125e015446f8b330ece1d94575807118b208ec61f404f850e014c3b587690ca208643b787670da61d945cd804b00622f9442280430eb60e242fa85eb070e04a4178805f0f1a033c1ca800d00d6446c22d847115d5012e0298031050e189c19187670eca1da45f280430ed61d6c1c485eb06fa06344e181b700a22e6c32884a90a5a013c025892f11be0bc414487051002200c3bd80c500e22ccc57540518ece1d941be83230bd60e240c689c3036e004401882870c4e1da45f280430eb60e1c028804d125e237c1788531051212b4382880110061dec1dbc0c500e2093c57540538bea17c41db83cd00a610321e6c7670eca1da45f2838907060c8c2f88145125e14c417882870c4e1d6c38288070fde1e240dc83cd020204d41db85f50bd60e1c1be86ab07462ecc0c680d31386237c906803300e62cec54e919d012d1aae3b387650eb60a1c313838907060c8c2f88145125e1da45f283cd02021ddc2f5837d179603640c689c2894b0ea446043f1a41608721e6c05307990f8e3b287690de10f361db85f1050e17d42f1840d0efa148c3b487650c2a1bc21dbc769050e1dbc3b591ee850f0c8c1c485eb06fa063419187670eca1da45f28043071217d41c38287231624bc1e683b71736034c84b88df235e2a721e6c7670eca1da45f28323050e462c49782f1000e270c021875b0712178c1ba80310042007400d81b114760f8c5cd86290f1a32b46668c8d072a03640828191079a2f2c5e98cf5099605aa1f1c5f50be2129420543b78eca1d9c191918b125e0edc1ca876917ca0bc4021875b071217d41c386290f1a32b401a812b11be468c66643b78ece1d941c485f50be20e1c20891cb1736237c556802701a10a1e3b287670bea17c41f8828708222e6c0298aac850f0fc43b287670ed22f9402185f50be20a1c31486ff17350a1e14387670eca1da45f286fd0a620bc401889c3036e1d6c38288070fde1e2409a810106460fc46a78cad108a17d42f88053076e31542058d6502fe2e6c1f083e300d241dc48c42878ece1d943b48be50dfa0bc4298875b0e0a200440187f507e2353c02185f50be217ac54e828700a631542058d6517360f84355844f08c62eca37ec3f10bea17c437e86ff80a6102a37ec3230eca1d9c3c1876f0ed22f940218b9b0c521b4426a80e119590f363b387650be217ac27a83cd17950fc63b2876706461da45f280430eb60e5437f8b9b095218a4296879500620fc43e387ef100e1bf23cac0430ece1d943b48be50c520e242fa85f1070e0e0c0a28c1f125e00d406988de8dff1d943b389c30bea17c42528053081d12963b387650ed22f9425282ef05e22a7402d892e894b00c43b387650ed22f94021875b0dfe24bc29884a50c562a7402c88df0e02010c25682890ece1d943b48be50a6206dc400880710061fbc3bd8789018a04dc03980d917660e8c5e544a58ece1d943b48be50dfe24bc29883f900621df40db832300861d6c2f885e3195a361c38280d91002201c5e588030fde0e8c3f48789176604d42528591020243f42918bd28dff00c40db876f0ece1d943b48be500861d6c02b805b11be2a7414484ad0c561bfc40086d110060e8c3bd8bb300e603123c6c4a90c5214b453747838ede1da43b391988edf183419187670eca0e242f5837d0ede1e0c0c68aeb1766025c03b89c28ba3345c11d8d92879b32b46a784d71b0d0c8e3b38765108a0c8c8e985fb0bfa1742173c0e90019090e303852482431dac3b485f50bc6126424b8613079a191a05ec60f21c5014e3b4876700a60c8c3c1860d2321014e599824300a60e3c3b285f50bd60e241c3837d031a02f43ca8baf012e039406780d3034e00343b280e5002601243c685170241025e04b8bae817b0df42f58389031a2ccc029838f05ce02f43cac7830c1a1da43b386d1075a003205ec389070617c40a0837d0bd606343b285f5070e2ebc8dc8cb119a2316405e878d0c1a1e3c0698c230256216a3c7c38f00260fe41da478da372362c65887650be217ac27a8d5309ae26c403b8ad885cf2ccc12180530bc60e241ba877d0f062ebc8dc8c591aa6110c6be857502d60b9c0d847838bea17ac231477d8c1a42ea3bbc1b905e214c409991e10e091db63f78794874f0fe4031424386fa0dd41d38319071e010c2fa85eb211a090c14185d10e7f195c22f45d18bea17ac2e886048507189430b82828b1f03d400642838c3a34ec69986a51a6d090e38583231666010c5d784a50bd60df41c4818b0ed21d9c3b2875b2372090c62c89c1138625ac05e858f0e7e0a0c439880d0eda1fcc355862b0c52255c5a989a0834306844dd899b029e253a0d0c1a1142a052c5b8477399fa1a9467a476f870e0df43a1c60f049d17463068462876f315467a817519590e9e1d385eb06fa) (ReplayFast.packedGroup 6 0x104c2f585e30b020e2403f916508da236c506808715e902ee20985eb0bc616041c4807f22ca1d9c3b288c904ba11b44008b1b16322c4c38880ba935717d42f1861f0c4a1252048c9ab00d617d404885e30c36188424a49ad8efa35d24d5c09112f218043b38765071217d42f5838706fa0dd4642806d084610b40678c2f031631b4398824b1922326418c80eb047e268618589570e1e2ada4bcc0030c0617ec3b585f50bd6178c20987ab00d2024c04e809f12f2125431283cb1176117c3fa83b5211a348c6218d370506110c11f8aca92f318043b387650c3e22ec3fa908d0e66310c69b896b8606230e11f822e8feb104c2f5837d0712062c19185f508be1dac3b385e306ea0c642c089a10fea25ac45b88c313162d645a18b5a916f104c45b8559125d25ae3b5876712d51fd64d085f5082617ac22f876704521fd4586871112f1268620985eb0bc616043b389a1116e24bc2ac89569343104c2f585e30b0217d422f899b12f11fd620988b7061624ba3d5c5f50bc61ea424c409181221eac034806b0c361fd484686231a551fd60358d8100d217ac1be838903160e1c1ba83190fea25de311826e8feb33b46c1830b0bd6178c2c087670fea188c695825910e72bd43878afa8feb1d9402181110ce22d8a3d5c0910c021dac3b38765071217d42f5838706fa0dd40338273192a321403680cf185e062c5998c91047e1fd44398731084e03ac3d58aca90e731b43b2837d06ea326418c830b153e2ae43398ab08feb1dac3b280e5155219cc3378ad288e30f941ce40918c021d9c3b288bb10e601a44d08091211a1ccc39883030a8a11c420d46db98ba08fc6cf44718bd60df41c4818b070e0dd404d847104de10743128469189611146b444718ed6026c209822f08e21b6c20e8aa90cda316403b89768db71dac339866f21c226ac33086da88e317ec2fa85eb08be000c1c48387064646e423880d31a6e1fce10681dc813731742228d9e812326842f5837d071201a40c585f50826117c2f18375063216044d689b111b61fcc078809101361fd23f9c7670bea104c2f5845f175e1fcc40649b1975e1dac5d38b57173a19b446449ad882617ac2f1858106fa0e240c5876b0eca24bc45b830b0ab22d745b5899316e22acc336807718b9268603486010ed61d9c3b2869d04a2024404d87f50e66233e18182308feb104c2f5837d0712062c19185f508be1d9c2f18375063216043fa89791336233c387871d16b5233e3b58767174e269c5d48b43119d266e557871d159125e620985eb0bc616042fa845f18c234046d19087047e2abc0a789d88feb104c2f585e30b020df41c4818b0ed61d9c49787f5116e0c2c2ac896b96d6264c5b78b43118922de0518cf88feb104c2f585e30b021d9c4ab84150fea156445b495795661c4456f492f98c211146d148739176104c1c383750f5209cc64a8c91082617d42f5887308be30bc12c823f088a2a8245dc38706fa22ec122492d860608ba078c0f111bf19cc338804281e31dac088866d15ee25dc38e80f091b733f42ac8da6919333f41858da6917717ec85248b79a02154c3be8cf0915722c4465808710f921ce2fa85eb08be178c6178c8518f2324430f8625088a126464a8c8108d21f32422c62304e9210e4088881010e22da408c083010a27ba406cc610bea17ac22f8da3088a1f32400c76b0eca28a4512866f13d11fd62ac8c3b0ece17d42f5845b19ca110c5d787f38e1e2e823efc6010ece1d9439981670e611f562ac841a8fa72ea45d3865d15911f365d7876b0ece2e7c3d5c66d158a19745d047a98c0217d42f180670c3a125a3d0caff170a19bc5c0479b93ce23223cac191011d019e3b58765070e0dd434e86970c3e09b2032c067000201923c6c1b701b20bb409b47898d9218123c1c2d705520d5c08f477f896e165c2fc46a98ec61aa20c6c1bf03190a5614a824a8eef049c091801d05f605123b7c0130c1246c2382c5dd0bc2117a37fc5350b8a12c42fc46fd80460292355c5db235a0692254c37b0bda0e243938746879b00548ad4185837601cc2c88184876f0e4c87d43238bea17ac1c3837d0496117c075428788be0eca105c76b0ed2185c1fb920682ff0bbc10540c18c4242c204bc6130c91016e06c858d238901560428c9480a71fec028c7ef0efd013e14484ad0181012e3b387650ed22f94191804b231624bc17882870c4e1d6c29887051002200c3bd81b900860e242f885eb07060df40c689c3009e237c14484ad00a2014c03f8027004a0304061807100e600d40198aeb17662e6c54e916922ae1b52029c0430eca1d9c025804f11be0a243ad876917ca0c8c8c5892f05e20a1c31385310e0a200440187f5095a1aa433585f50bc60e1c1ba805300aa00ac014849b04ea470a02ac055016631940958c6880ab30cc0958c3680a71d943b3804b009e237c0288043095a0df419185eb071206344e1876917ca462c49782f1050e189c3ad85310e0a201c3f787891002200c3f481b90bc60dd45fe8bf917fe04d40bf81010bb606c40cf8a3a80a3010c144875b0ece1d943b48be50646012c8c5892f05e20a1c31385310e0a200440187f5095a1aa4335877b03720e242fa85e3070e0dd40188021003e007400d80c30362126c13a8a3b1786021c598404f871217d41c380d30036033a025c2870c4e)) (q (ReplayFast.packedGroup 6 0x25de03386030c0217d42f18c99093610e42ba86bb19112476301857509a5012603381a70046012437e48db834e049a40dc66d078d20666cd80430d4a368a023c623008d1dce58f8a530c562c72023c8190c4e0df41ba83190c36019c301876b0ed20e1c1c1826f103602ec46d8af915ee18ac3148a4d15e2087c11280470ee5236e30d88190c42206c1be837506320aa405d85e307120b7c0d686ef0c061dac2f8838323ba25dc12c88db198219bc5b48a0f09fe0414697891d099e050407682a692ef325469d862700ce180c48c8283054e26ec53448db80861a948c348b991be1dac3b28b5f0cde2d8a40dc37506fa0c6469f89b1213d2066311861b0c2a366c67a907d0f570c2c11842538ed61da41298b4d167e18ac5a042538ed61da45318a650c522982074c011218d01263018067001a0e242f88383054a047c0748049028902460488c850c46186c6c080670c061dac3b4838706ea09bc69582590c2a18846bc891905061eac5278a570c522962048c0910c36019c30185f50bc60e1c1ba86150c4618841378495135621cc1298919050626842c791d91032233c310876b0ece0aa437788db0cda2bdc3888b28903318846b688cf12ed163e3b3876516362c64162c70f0839094e30a86230c4226ac1c3837504de019c301876b0ed241f48ee89b112320a0c12988df117219bc5418bb90c5e2e02129c61500ce188c83e88731a76094c12a8977058a1bbc83c42c580ce21cc4bb86231a76185431082830c0624643b587690eca17c42f186f5054a13dc29189bb058a119e5418a850c5229ca162c9bf17e6051c3b384670ea22064411881b0fde1ed43ce81a3058a006c61383e914f6272c387816514ed0b16155830300ce21cc66a8bf30c061d6c057816509a213542c78cb5021e038c1178329058926fe3b4876501ce2a6a4bbc6231a76185431082830c06019c48c8767054e0aa437788db137629a43888a8712ee0ef453d49bb871217c41c18205040e347461382bb003600440a080629363369c12c8d3e93570e1c1ba826f0ed632546468c79190209642348b150d4a32424d0cd9b230a1dac3b48b17162a18a457f49778ece2a345e68b8a91b7039c5e848b98ed21d940738bc090e7008c0d380ae907b02ec118480d88ca10723efc62915151eae6bc80670c06428c103883d182d1dce008800c8d2713dc1e3442d97be2a543178b928507019c30185f50be2102c20781618036433a078c71d0e2e012a05dc71b0e2a012a048c0910bd6178c2c0837d06ea0c643b3861b0176360c676830b02c221cc0784161870e0dd44bb40bb8c4202ec30d85eb0bc616041be83750632058414144239b3e11a46b442838eca0e1c1ba862304de2bd438c8afc82c323241858cf919d211a433c86150ee502ee6d1861b0c42369c8c286790d4a18546cd409186fa0dd418c861b012217ac2f185811b0633b46c0830b04b2237c69589ab02c1024630d85eb0bc616041be837506321dac2fa8b33012202ec211825911be058424a89ab050633842ac8b6a88471dac3b38d9f11b62acc5b5865d16dd05863b3876516ba2d8c3878b6081771dac46482290616096467c8ce10c3218944d5877319d211a456940919666186c6d382591a7e18944d59185101901be3868b6e80cf18043b587670eca0e242fa85eb0bc60e1c1be8375012201fc033827300de1ccc39887df02c202ec2168427019e062c12580eb117201bc3ef908d00ce26ea05dc06f0eca18043b387330606024403380bb1b02059e12e823080df0e1c048807f06ea019c13980bb0ed617d42f5806f00da313c3d58d8104ba059c22f8d7d161e08fc4bc41678176019c037806d1b02024412e90aa81e31d940258b250e2e2bf2037c09100ce178c2fa807f166601bc078849b0c4a0e1c1ba8273084610b41be83190712033c2f5818b01d6059c45d86930552044616190b481e317ac1be8389031601fc1c385f5019e0dd418c916504e61dac3b389a1084e26c412e80f1022225e4459897115e627040388c60936317ac1be8389031633f446486db12b6275c0a58ab2934317ac1be8389031601fc1c385f5019e0dd418c916504e61dac3b380eb0d2622e612e897911722c5458c88b3168625c245cc66d1172020c4f84979954e19b455146938bd60df41c4818b1192317436d8aaf12b601cc44c40f182221dac078866d164501be048807f00dd019e048861f00fe1ea43b3860100ce108c349806d085a1d94398838706fa092c1ba8319071217d406785eb031603ac0b388bb04ae427a45dcc43047e34da0b3c38900fe45940b3825715422a944ea8a9f1552053c67c41678ece34fc4d08ce08177024403f87670eca0e1c1ba841312f21ea413980bb0fbe059c45d89b106461b6c12e880d16362c643878b1286471d944df8ad682cf024403f8387071217d405d80cf0fbe0dd420987a904e625e43b3837d22d6059c45d8323136226fc36d880d1382097457949c184521c4458c49bf8bea104c2f5845f0ed62b145698aa30cde026a4d8c5f5082617ac22f8387012201fc1ba87a904e611b44d8809b0db6095c55040bb812201fc20987a912f218043b38765017642343988545136210724ddc6231a7526c6236846b1a7618946b640bb870e01fc1ba8273082617ac2f1837d0632160405d89b115e62d7412e88da9363) (q (ReplayFast.packedGroup 6 0xaac153480f88d60f1a401c34722c10a1e1c68286893f1d7c24f47f98b1247a23f8c1b721e1016e295805a8fdf0e345a347eba2b245323e0c04721a91e360368a5a8e9f14ac3c643a780260e9a381c7610e05060e0db8182830306dc0c0474d8eba1d323a5c75d0e9d1c063ae874a83731d8438040c58376031209bc1b9026d04ce0dc8132826b06e409a47418ebe1d023d3c7c10f4d1e5e3e087968f8f1fbc3e3479d8fde1e723e7c7f90f9d1f6e40187da8f87200c3e147e1901e1f823e4c80f0f911ece40787b28bb71fc42ed47e98fd6176a3f3c7e90bb51f963f385da8f7b1f942ed436b8f7a0daa3ddc7bb06d506d63b580470eca1a5a0d1c1b50345030e0dd80c2834b06d40d242eb80320baa05ec0150179013e0dd804e952f0e348ea4a91805645ca547c04722712a360238d1a95170e348a74a89896e454a543c38d224d034e0e180d281a3070c0684189837e06221dac38d0769033e0e180ce830f06fc0c3418b837e062a21ac391086906c60de81b0835b06f40d646b78ed61ada35ac76b0d691ace3b586b287670e341d943b9871a0ee2267c393099d13361c984cc950b1d8c83843b1871a0ec21edc38f07b50f5e1c783d687b30e3c1ec44d187261342269c39309a510c61c8843088730e4421c41458382051209fc1c1027d05060e0814088670e442194437872210da0d5c1bd035506be0de81ae8eb31d943ac47478ece1d1a3b7c38d0edd2a0e02391928f7f0dac2ed91350f7d1ed61b5830d0f621ed253bc7b506d529d61b587c10f7d29ce0d380a694df1874248802707b921ce0d3918084ef01a4439427184e20dc413b478196a2011c3b587690c921e048db4a65a3ae178c02387690eca17c48e44a638722090a52ec01700190f8e02383e2936300a44d84a538ed21d9402386f10de617c42f1908493d3094407449c383d60b0c15249bb8d7635d248ec7690eca011c400c6930de11ea602386048c9f02cc04642c58ece1d944dd41cf8c0e1812074c0470ed21d948504067808e1dac3b485f50be20e1c1c1821d081a193a023c623070e011c2fd83830c2a429410f40478c46188440080e9008e01fc03386030c0217d42f187a90936073c52d85e30bea011c03f849b0eca0e1c1ba826d14721f7c58d8767163218541628d32839f011c3d48a3900fe0e1c1ba826d039d1ea60748801070e0dd4023807f04da1dac3b286130d3a1ea46998a5308ca27a448e84f7138527a64f6909e900318841c38375008e01fc136861b147220643138a5c88cf08140e443898ed6119c1c4862f0c562e021c4c76b0ed22ee43168b82858b011c3ef80e90c0245dc6cd82c51af1073e30a85e30bea011c03f849b0712459407487690eca297440c8d9713d233d44008191039e3332530c20703d5297607485f50be21df42054a5b8aea10e252cc7670eca15cc39840e98c4203a2527c579211903a631180e893d335942378d9690331da440c44678ed61da423349bb8af21cc23d7c7690f5e29a245ac76914b503a602385f10bc6186c30a88b509ee1bbc29182a901d226ec52789ed062e27a2527cd2708de34ea4f4c9e9008e11bc6c78a4d8d76369a4ddc047147201fc1ba838704ea178c2fa849b0ed61da458a8b1714a218ac4e148b5808e186c51c807f06ea0e1c13a85e30bea126c30a87690eca0e2437a82c305be06c445a81ed137527b61be8375211a0c624ddc9bb1a4d22d603f876b0ed21d941c485f5070e2c4458e8b21163e27b433680831b2e22d43b9862901a2016458047df8fbe29346b648199032272c52c8629149d296e46d8a910c5229da52ac76b0ece2c5432e8b189473095c8f640e980ce180c1c38383043e03a411240e78ed2039c51c4a5384ae34ca3efc46d08de3572073c76901ce2f343ef4a4d88d6360251cc0e7171218ac53a4a298d76361a4f4c9e91ae1270612881ec8f431dac3b287a0937f196c5d749ab8ab2107246dc76b0ed22e345ea862f151d20663b5876913551ebe3158b548597008c46d428382ea0542129cbc1162e19bc5dc40478eca18043b380470e660e1c1ba861b0c4609bc18b908d18f2186c30a86230c4226fc3b286010ece1ccc18b908d1a76349c699825305860b7c37789bb1031094e30a86210506188c699860300ce24640488d270eca1c2c3b4875b0be2178c37a825309ee148c1a5810105961ebc3e088250e9a16dc1e349bf8eca18043b38733062e423469d8d270e6215142b9907b1a55039e3b580e693630b6c09349a19af2476420e497789fe0f1a40cc0670c061dac14189191382024433780e6885b1dac3b487670859011e311804681cf2a245e68b8681231da43b2804301ce26fc3168b98809313d436840478c420e1c1ba861b04de011c04880670c0618544bb89190506012416182df0dde24744d0881922da26c44e089e98d7635824e0c77303da26ee66084ff1a5d1dce3b587690ee526c63b587651aca33346c384ff16422c7433689c2903335c466c881909fe36424d0c9b10d7641ca024c6150506180c0338919070e0dd413786010ed61da43b285f10bc61bd402484f70a4615d421c8465103226ec4e089c31396268459349cb8c5618b458249c3878e35924e0c7670eca297452d870f14a926ee8ee881b88ca0f1a40cc76b0ed2369c4d88d711b36206440d89ab964e295c4d0c62f1605) (ReplayFast.packedGroup 6 0x189c1c38383043e22d4317862907be011c3b587650bea29141ec8a690712009c010917501a21a7452b80551121291607886292416189c1c38383043e18bc3b5837d048e29142ad88b507be0dd4613826f14ae421411d9186984f011c3b58765070e0dd4248865304da1a622adc38707060df41ba855a97b72d2c3f2469f8d3e08ec11f8c3e916b22d42a280470ed21d9c3b289ad0e6a422437949ad8c4e03c45838ad6916b26b4313862f01e20f7c02387690eca17d42f586f1224e2b5c5ed90f1116a117c6135127808e1d943b486f10de626b43b38a5324162f248448734979303c41ef84cb0aee2f6c846912707ca349a583c77d14a529a6313804717920f648ba8b06935b011c3b2876901821bcc1c7862f0c520f7c31387670bd6178c1c383830da6181453486530af6460c4d688b494d3482c313876b070e0e0c1be837504de460c1508247043e29a4522822914ad2f26023838707062f22607cd83088235625e4c3d90042303a078c0f100861c345e44bdb8bea17ac22f83b0836f06dc194807722612f26078862707be10b43b3876b179202ec5b94bc98ed2011c3b286f3070e0e0c1be920b0542087c1128011049607825bbc70d008503c61ef8627070e0e0c078870d0122460c4d6d20b043d18b600983b4850f1aec0608d8a81e318a41ef86270ed21d9c2fa85eb0c5a2f2411989ad0cbe2ec422c82870bea17ac3b3876917621164533870b008e1da43b38765070e0e0c37886f321e22f6c0788b770542482c0f0821e935b18b431489ad07be189c3b487670bea17ac22f8c591762110c6a98c2794ce0ed25e4c7670ed22ba41c3837d22321b4a4d6c6290e160f7c31380470ed21d9c2fa85eb135a309c6a3845907d6305c01083db22522ec41cb8bc921e21c4c5ed51299afa1da432e865b16662b32533c3870706299a143c38d050d26b635d89aca24f348c8468d58a22b1d9c3b29114a23708140f451158e6243f62a2841c8c5b0f7c3b48767085a18b43148a98a1f7482c13750f18bd6178c265857aa1c70b0c15582a4a1c31ccc39883170af929263b58767149218ac5724b8f8e1a2e3a6b6cd9707ca35b286ac0470ed61d941c3837504de09b42458696a19f336468087951931432e023876b0eca120c34b50c7870e0dd4013802d04e934be9058d2ea17b08140f550bb84be07a285bc00f001942c6060857ca15b0f243784b2f846608ba594c0c10af52c5e2fa8387019d013602680d284a72cbc3b587690eca094a57ecb2f0ed217d42f18499214a2c5a4ddc9bb1b052bde12c81ec930f19b459442878bea17ac1c3838305d6261c1434af395e61dac3b28afd0cda2bda853c02d0439320623684691901425e3e09096a14b097412c8c78a12f47742c78d70a10f07cc37949798ed61d944bc4a7984b207a24f6c23903911ebe6cb80470ed607ec69d9087211a27b453c88c90f5d2cbe46f876b0ed21d94593866d165d309e6bc8d5d07ca351a56bcd711ab20f946cd47198cda2c2a389c7130e32012a555c047040a08241008d3b212e309a4bccad712f22aaa56bc8df0ed61d94569866f15ad425e00f81fa960f206446f83888f431dac3b287a111be2c0c3368b06a10f309c6cb82071a7542166828d171a3a096440c5083a106307c1028c0aa107080c1048d32830f061c0c5833901f941e62ca8580a0ef01ac006507385760a9a838c01907690cf619e824a9b630a4435a4d91805a07fa68dc53b0a660f5263ecc7b18fa17e2678c57709a133b61ef864a99d3429c1534ce58b961252666cccd19960e2a668c741233e452a65ac4410742106c658c4d50a8a134264fc4d5099d3226309860498db15dc2694c65872645ba145c33705160e2a629c61d07b1312e6298c510715310e6788cef071530ee3668736985712e48a84c23888a110472e4c1b8a7e050214bc2970d692fce30c8bf298270b0c0f54bff89660f625f9c20f03f52f96897874a97c70fac5a14be1847e01ea5eec7250db12f662fd83d89713101c5c44bd58a2e2a441ed84b107b6134c1ff8bc096732ce41ce4bd3a2862f461ef83c48a1f0fec1ff8bc109a6134428784e50bf12f3e30483f707692f3626a83a089cf139c2684bcb8c1a42b259cc3df16712f1e2a284f709a52f0e0098db0978315842b685f8977b18341da4bb989d2133a5d9c4b30d692e7e3298afe973b00b45c14b9b80260fe48a14b9987e60f625cac61707ee0f625c6c20303912e2e12e822c9713004c5434b87895e0ed25c1c61717051e763ce836a970b095c0f647e983ca07223e7c7cf0fd12e0e1fb83da96f308ec58f4b75871a18243024b7187be13548a14b6985560c0c1514b638a8a106a5b0c25704592d7e1f483c496b711ac20c4b55825604325a7c311054d2d363088ab68fff1ffc5a5d19f0e812d1e1ae81b0968711041ce4b4184762c8a59fc3e707892cee15f8ad896732b841ec4b3188822cae26b83a0964b08040e44b2384120722590c46507b92c7e11781cd14b70c0c52d4b1d84d607ea58dc1ff162309441164b0f84a21a8c34d4b05816601ea580c2db23112bfe1c690ca95f70cc41254af98f46208a331c73b0d46198a578c2bd15b12bae308801907712b9e11f84450cd12b86232841895b30c5c1534ab780320782558c3f90042017a551c44508312a76350854510192a6e15581cc94b7))))) (q (q (q (ReplayFast.packedGroup 6 0x178c24a82c50ed61d9c2c7855b123b2b5456988c98cb610622c7c71308390b1603181d90bfa17d42f1838706ea35f416284950846232488a8da321f6163a464c04704a209748c38c91004a07ea448c3df073d1df601681fc858b018c2fe80c11b161aec5348da284a717f403180c114d107663038d9f00c636042fa85eb0c1a183c6aa84590882076403185fd0efa030435d8a691b4d07666aa8d9f0bea17c41c3837d081635b412382531575019e1c383830042429a031c0630bfa011c3b5876500ce432c448869880cf07640338a4d0bfa1d9c3b282c50e610f8e27b83e29123435402387690eca29920ecc06700c617f4023876b0eca363c34c82512156076403185fd00ce363c8658d611b161d9c2fa85f11192189c306860f0816352c68983e504762b020ecc0630bfa019c6c790cb1ac2362c1c3837d1192183430782471a9607641f2865b073907666b08d8b0ed617d42f888c90c4e1834307840b1a96344c1f2823b1579019e031889100ce0764307823b1a251996025876b0ece261c58c406780ce0764031866500861a9435d88c98c0e361a332c06303b2019c448870d0cca181c3528d8691231aec03348018086196c025406783b217f43b3876511221cc4033866b0bc60e1c1be837500da01ac68081af063232641398c610496097411f89d5153e053c55240678eca1d9c2fe88910e62018c21c84651002482c52980671a7e121412c90ce9123018c2f585e3058a15fc033c06d00c61da402387650de60b0c9058a531a7e019c85a8c9880cf17fc2fe85f50bd61214013806708690b163b480470eca1bc42a280630bfa1d9c2f885e306ea1ccc52782c50606200429181ad241643546708cc121ae31e4242806b004e02ba400c0470ed21d9416f86f2858b17f416241d980c6362c2fe87670eca1aec6d18731149e482c69b4063818207640318465123a35a20f9c01b18c907660f981d88757080c0f541d983b220041d588910cde08c2448c5fd14b220041d5837506fa0c643b28387009619743a18ab8875717f452c81d910021a9405d83ab04b22242400c0630bfa29641be837503e60c64464841f14f602ec03185fd14b2030423280470ed21d944008d7094f71dac3b3838706fa2dcc5ac86610e862ad2464c1f309a217f452c837506fa0c6436782a68f43092c4f043ab9b36182c2ad822c83e717f40f983aa8f1b1a945bb41d98bfa07cc1d58a59008e1dac3b281d90d32232453d41d98bfa07620fac1f50de50eae0368575086d07ce2fa85eb00c6107c26883ab08c5076690590d483ab282c4fe810711f106d63878a1480c717f452c85ff06fa0dd43c6831900c5019e00683af08c5018e3068aab054e0aa406085fd14b217fc3c681b5119207641c3837500c62b0c0ea8067155a1e840fa826e80cf1dac3b4860b00ce07cc32841d5958617f40da88c9070e0df41ba801b003e09cc85287a103aa091c55f41d58c16075456b8819061633d2561c5fd036a23242fa85f1070e0df41ba840b081a182c00d824704e62afe4bc855b061633e411d8cdc80c717d42f880630c0e102a031c063166617f40da85f50bd60e1c1ba8463086a000c0358273019e25e403081d50d3d018e1ba85fd036a17d42f885eb070e0e0c1be910508c6092c21a806b04e625e4031869e95570dd42fe81b50bea17ac1c38aab0f5e09cc035846308692aae2fe81b514f7367c3079094917308ec11747af91722bca0ecc51907c5018e2fe81b50bea17c430581d503b2102c0318aad0f421eba538c3a3074a46a2523c38706fa092c1918a55047e097462e4841870e0df4125846d0db622740428aa08efb03046c74091960e024402a87690ece354c8e886d081230154313876b0ece17d42f885eb0122294c3be84590816094c32f86611725094e3b5876716f619745bf40918c4e17d42f88091160e102a048c0550ed61da43b3809104a62e5c5388b9284a71da402a8253108229c432d8abf16f921063b585f50bd62c1c22c8d4308822dea048c0550ed21d9c369809104a61dac2fa85e3070e0df45558a7117262af43868247108219ac2348495170121063b58841008e181455f8b7b20e2291c22086531aa929c602a87690ece1b4c1c3837d0c5629c4560911914f529c63b487670da60e1c1be865b157e2aec88c8a70957f17d42f58b0708b12aae3b4838706fa092c55f40918eca0e1c1be809122322b0a549c4f70789094e3138252935b011c89b425384a6482c69542539506460c16190a303d503c68bb8a6880ab26b40788055008e1da43b387650bea178c1c3837515260e4c3028653092a482c3788bc904de1cd41298317211a34ea549c0f114a529a63b387650bd6178c87049ad81e226b2448d20b1a7d03c61ef80f11122291c5348465152529a6023876b0eca0f6453491750d3a369a549c4191b05295e1618a82948f24bc6c14a45805a0f6a448c9cb148a224402a86270ed20e1c1c1837d06ea482c8c1826f048e347410f823b1556291a522c0551122482c352876b0ed20e1c1ba826f164e09643b58769070e0df48c182471a0a08ec57149cb808e0e3c87a491994723252448d20b00aa0f7c69b908d071e189c3b4838706ea22d41378d9f230e22444e58a9315fa01a448c48b5808e1dac3b28653184e1a5a448c76b0ed20e1c1ba826f230e2c9a02ad1832416) (ReplayFast.packedGroup 6 0xc8e69d8a5703d507d601b800101a20774026876b0eca17d42f58387070607d4016917500420894105812108b21a744bc8c951472026c55040d1806e011c3b5876901a20c8c0fa8c75005a45d401080671a0a301c32482571a2e081c51e4323806e011c3b58769070e0e0c01280270036024410e86491a2d03460008037008e1dac3b485f50be20e1c1c1837d06ea034401280270046006c0489105043a19242079083199a307c51f890502562ab465684f30fdd034601b80470ed61da42fa85e3070e0dd40fa802d005645d40108067036203443249083138a222451e808118f22e345fe41f5808e1da43b2838706ea0c8c54781f504d90c8e2fa85e3092e01341c3837504a609cc64a87df06450136905804c875f00dc4e5404d809a0e1c1ba826f07da22d41d743ed809a09446958037008e1dac3b483ec845701a4539404d9a5600dc023876b0ed21d94026822b1aba02446bc82590c8e36041ef869d085b11941e1422b9a5608ac216804d04b23602216c76b0eca480a026cd2b006e011c3b58769009a0fb604892011af101361f6842d045634ac01b8047071e009c1ec89ad211a01a4054800d0bea0e1c026442d87da360401b80470ed61da43b285f50bc612542168d79215a191a216cd7d006e011c3b587690eca015435290ad16050fb611580370ed61d9434e849108ca357404887c11af108ae6958c8504ae0e1c1ba826d1afa00dc023837d0456460c68782470c0a08ec41c422b84560e1c1ba826d0cb22a3c1d7c6650ab508ae6428d2b0ece1d94846831723121ccc1618653216a360204ac5f50129018e5b78149137100de031822b0bfa1dac3b28047006e1a6412883af190a476c0748d2a875f01fc2fe876b0eca011c01b8699070e0dd4905826c874b303c6d1404380862eaa1c4cba50cba2e8a177c14b13b10b163b587670fa508ae115860d013108ae2fe876b0eca011c01b8ae10d2d02661c3838306fa0dd404c8445188e110404ccd5308863162025c2db023d00de01b804b03a22d12025c60f00c617d42f591f100c602646be8d810c0e35e4352804b0456313a129c5f50bc60e1c1ba849904e625e2115c0631afa113c3068d468133181c04c41d9842a09ba04cc063006e011c3b585f50bd60e1c1c1860d0c1e1164113821f003e2d1404c8d9f1aa61a7c62c8b1b088641bc5d78aa10cde2b2a04cc60f0c1a076468e80991aa9076611586a503b108ae307860d1a2e02646a741d9870e0e0c30785f500c617ac3068459168a0df41ba8529009502663b4876701321b5415580370402072a04cc4d52121012e3b5869f1595010e3b48767176219745664037858a094c01b81d90d4a1d6c22086070c1a353a01bc043071208ac02387690ece1d9401b804b215a2e82025c0630bea17ac1d28458806f010c02581d904a619bc1c4822b00c61dac3b487670bea17ac2f18651006e2efc5d88a99165a2e5c24c8459075e431c04c8061239a237201bc04300c61d9c2fa85eb006e47c45bf403783b20b1412986a50086012c33786a7071208ac1dd80630a5a00dc3e388070c1a018c3b385f50bd6116454082ef0e0500de3b385f50bd6178c1f683ef072a11645d08b0d1502126404c803711a5094e021838904560eec1628063008e1dac3b487670eca17d42f58bdf17762a5417786f1079219445c9842d0a5a35e438188050f8a094c8f88bac84a7128c22083ec80870b14021838911921d6a021c22b04a61d6c306838904560b1402186070bea018c2f584590ed6178c060857b0b1e353c6cd84410e1e2e9a2c7c5eb00c6178c060857b008e1d943b486f1008617d422c876b0b1e1c3c6ac8c0f175629fc317839c8b1f1dac2c78bb68eb708ac03180c104a626ea332c6bb1b05163e1e488da871318341c4444b987e08245fc438983b2018c3b587670bea17ac22c8389175e112c3368bac87130e24162838707060df41ba852988821114623444b83b20b142fa80630bd611642c7860f11be119411580470ed60e1c1c1837d06ea2c2c86383d907be112c1ce8d08889717d403185eb08b21dac1c3837d048e08ec5654447a2661f9a1c4c1d911be119411582c50c1e018c023876b0ece2fc468783890096199433685b7218e2a541ec83df0f1a351c3b587670bea018c2f58459175a111c225876917be0bbc8e887670ed21dac5ef875b178a14a43e6c7a3100e06e23c6c0630c120fe46bc8209182d0e2630682c503b2018c2fa85eb08b20e242c7c66d137d156e0608d748713018c3078d0f058a0e241208c4e8713183c1c3837d048e018c6a385f50bd61164162876b1596113c627422b858a183c03181d90bfa1d9c3b2855b0e660c0c1c488df0b1e08ec115458f9a1e11a468543898c1e0df41c3824700c617d42f18495058a07643b587670bd60e2456a8bbb0d4a197c5d084590c1217421c4c60f06fa0e1c12380630bea178c24a82c503b217ac2c786610f9a11641d28609071217422c7c7650ece17f42ad87310a8a183c1be8387048e018c2fa85e3092a0b140ec876b0bd62b4c352865b0f9a116430489a08ab7183c1be8387048e018c2fa85e3092a0b140ec83750ab6343c11d90fb12f1156e307837d070e091c16281d90ed61d9c2ad8469230a342c11d858f009619b4572458f80c60b140ec86070f1a47622adc60f06fa0e1c12380630bea)) (q (ReplayFast.packedGroup 6 0x178c1ba81ad036201a4029838f00ce01343b38049219a0f8c04c869f159d012608085e306ea06b401b87690ece17c42f58121009102e604e804d0ece17d42f580b908b202644d440b9813a04042f18375035a06c4034876b0ece26f40758053071e019c006809514da26a432f8968813b04042f18375035a06c403480eb0ed60274193832b065a0b1405c809503ae29b44af83ed8cb6259a0ebc059070e0df41f683a512be075c4be43ed806e1da43b385f10bd61b4c36880f5024213d204ec1010bc60dd40d681b100d2014c01b87690ece17c42f58383013a0b1405c86d30da203d40a083ed018213d21f6c76b0bea0e1c1058a6d0026299c00c80d30d3e254442f8967235e23921f1c053071e019c1c3837d219a093a05cc1010bc60dd40d881ad00d20b142f5837d0172063204ed1830202178c1ba81ad0bea17ac22f8593028e0a1c0758059009a0e1c1be824f0e82202c40a87b10eda060c222809d05560f8c18b869f155e0d1c18643e381d60164690824103990b16029838f00ce0032143c5f50bd603ac22f80e684fb020c20c41f18306013c3b8879282431d9c3b28577062e1cd2075c0530182362c02c8da3008e00dc3b287690de213dc3b380eb0e6a151436880f189aa1322075c0470ed21d9437980372115039e4008bae81a31dac3b380d115922b7c32d8adc81a308cc3b5876717ae0b1202cc7690ed6011c01b80590c920e1c323805308060e0c8c183f0813b00dc847409189aa230202cc7130e16014c2f585e316521d9c2fa85eb0122116402c8baf0e1a2ea202cc091009a014c02c828708821aec6a5409180a60244060809c81230e1c1be80d10122092c16240918122039c538803700aa1d9c5c740e7806e024402a87690ece1d945d7918d1721027604e80d1850e014a04ec04d070e0e0c1be8375088a1aec62540919452016606080538ed601641288765013a078c01b809100a641f434e846503e1016601b809100a6039c41e8d9a80a7027401b80470ed61da4324820100a609440f4405381ce016402985f5006e1dac02387690c8e17c43248219081a1d9406884650d3a19645ba40d1809a039c02c805301d6106445b841c80b3039c04e81e3009a00dc3b587650bea178c1c38375092e09b434e80d10242425a029c37d070e091c04e81e3006e024402680470ed61da42fa85eb070601fc07883e30c92191c02c821d0062101c22c80990d3e2a8444e8baf159609f433784ad0d52014c06143e381e200dc048876b0eca0f8c232869d23b10f8e01b809103e30134191841881e327a404e40e7813a039c32980f081cf02740f1838706ea09bc0734059806e011c3b58769070e0e0c324864700b20872090c04d19021f7c64a40d18bea178c24b8037012201348ec80d081d701a40338037008e1dac3b485f50be219243238219081a0e3404fc0190019027602685f50bc604842328495013a194c88a409d813a0fb43b4876b008e00dc1f18649040234fc5a881c91a4102761f680370ed6011c3b483e30c8e19242fa85e30242125c033838706fa1c2c04e8b510f022d4c123838d013e01a4252800c813f17d42f5845f0e1601343b385e306fa0dd418c8581031603ac4cd88b712ad027601b876b008e1da41f186470c9217d42f18121092e019c02685f1070e0df40f8821916a610341c68019001a092c04e809f00d21fd21f6c3e311762d4434f43e3806e02449058d328647364c026844518a9048601b8091024234cc1f1832307d903466cb8d93070e0dd4646827304ba03421f6c0370122364c0268d4f07a7110420c432387c60c8c01b80911b2601343b58767070e0df41e9824712390f8e01b80911aca01343b5876523b211ac34e826b19190f4e01b838706fa00641e9824b0fe50f4e00c80370bea17c42f5840f07a3117c1da4323806e02446c9823f18a9048609088bb045a04843b5876504a21a7407341f588d20f0a0f8cd37006e1dac02387690c8e0f7c3248387070608742038b431a45048601b8b070f01047611d81c880cf0e1c1be824b00cd039e08e804d006e024407380470ed61da42fa85e3092a034483e90d323b903463b5876701a22c6208ec03701220134023876b0ed21d94232869d23b21924100811d1a4e47740f4411d88d20c8a073c76b0eca364c6b480e708ca1a7421140e7806e1f02068c4190cb62c52033c001006e17d42f180d107da019c0168091092e039c0ee8b5103e232346c98a8f0fbe365c12e8a5481cf00dc033802d01220344023876b0ed21d942e890870c91019e1f1811d07da034401b80470ed61da4033809103ea29f42e84067870e0dd4136876b0eca00ac010806703ea0f44090869d07a6114c07343d190320f443b94121a14a246208ec3ed070e0dd413680d10002013401b80470ed61da43b285f50bd60e0c0ee811d00420894323820b02420f4422c869d01321b6c45d82591611047601b800103ba0fb41c3837504da01340488a8f023a08646468d931aca41f45548b5a823b011c3b487650de20fb4017811d15050fb60688001006e011c3b48765004a009c011801b012207d40ee81e104020fb20fac037008e1dac3b483870706174410e864881a307d400d8037008e1da400080d103ba008c012820103c21d941f6c6f30de20aec16184f703d60e1c1c1837d06ea33046058b551945) (q (ReplayFast.packedGroup 6 0x1c0c899877a8fdf181c3e947df89aa0aac07d47d38e0e19323e3c72b0eb11f160408c2c8f830fac1f28c10879b0c4439942f385f20bcc0fe40ad85760f32055c0ab000e02b23d8c069034e21cc0b4818d8b3606321bcc40300420f62126c32f05510926124837904991ebe14484ad0d511ea61788531026a47dc061479381020d340d2478d85ea0a340f782248f030bc40dc477f8b9e06c23b9c01d024d144e3bf82a903520d5c0d785130ee51dfe1ae8423035e1dce2e184d28ed718043b4c1ff03fa0a941548355051a0be415c80428ecf14ec29983da8ecb01ac24284348eb70f74376869c8e33009430f8b1c8e27111420d46ff8caa122c21a46db82560372353c4b30d651a7e0fe835b05e600da34bc5990e8d19fe34b86658d421986148915080b316f402c465f8d4a199a328c443074118de2d2818c8c5f16840c645f987d60e721bec02d06f917d6059803e8be3009430f826b03fd17ae2ce8046866f077419b81de8bc7148409245d9841e18640ee800103f9118601683dc88bb11842f4845c8ba3172c3ac458f87ce0e722adc081007514b63128d908a531914113450f87ca0e7a252c57309a5016629a805888a7115c1fa804688970bd4198442386ba046c2e481b0884311b420e43f188ca02c4054433185260cc402143e3997a30041d2c1c30382007c1d243af99be05d465043a580220e92025c1bd0382012a1d2c20d00b90e2e00a81bf038244221c4c01701f10e1e0df81c101f10e0e0e181bd0382248c429808311f90df631283d886eb12f4359432b8a660c8e2e2804685df186c3a986f0858b0b7c37a828b8e5a0aa2143c001078a01040f584f702520b0c09242538ae610da105c06b0cae10da0ebc6530313184c0e7415b8baa175c2ec8711068e3342090c519099d03ae2a18301028903a6074807300ee226a074c95d00ea219a073c5430a721bd2068c67f0d6903068a886b50e8e18dc32981ce81770cec30286530e8d02e62b984d08147165c2ce84d0813b084c16981fc806f00dc1454099806e143a04ac03717a9024601b8bc080b300dc3bf4055806e1bfa029c0372279011e01b85f880870e2c01bc043008e195c1c880370f5101360318a328093052c4cc404780921da402387650de61bc405d86bb0e26010c1c880372416181486d805323060132029c043006e0e4402386050caa482c69b918701d1013602180370722011c302837d070e091c3b48767009a014c02a90890f5d015602186552125014e02180370722011c30286550ed21d9c4bc8d8f0da21b4c26582a115650136021842108560342024c043072200dc02387690eca482c37986051a7e0b0c32a8af71b4d010e02180590092028c66c404980a60254060838706fa092c024805501d6024411f80eb0ed62b2c073804300a601341d78a8d01ea3352048c04900aa03ac0738053009a1dac048809d075e3172048c375070e0e0c1be8c4b0ed61d9c2f885eb0d3e006400a8c47186613d426b838880ab03ac029804d006e1dac3b384450132082c3c78a6d003202e40488c550896015409086610cbe2a52090ca3f0752290a024c04901472a34029409d81ea2b2a024c09501d6039c16280a3008603ac02685f50bd6178c1c3837d06ea01a422f8c37049606c458b8c69088a0272021c0eb0ed61da43b3838706fa0124021812117be197c1258ae8824303ac02180490ed61da41c3837d0cb619841258ae281eb19b420c4043a3060124075876b0ed217d42f5838706fa117c12780428093040402985f50be217ac1c38383009203d4105801714da004c00c80b90282117c06981210d3e1dac486889d159646bc5204121809203d400c804d01d6111461f869f163d03d60248053018200dc3b487670be217ac36886d301ea13d205cc20b14cd012602482c48137269c50e814916ad012602982870092048405c80a300d22c5c01b809b13960e1c1be824b01d617d42f18375093209cc0ad8c2f192a08fc129415b8bea17ac22f80eb009a2104523409b870e0df412585f50bd6117c0758053009a178c1ba8445185e0ebc24c8273148e075c04d40a38bd6014c3b387650bc6028c85887348147056c846838700a60e3c01b804706ea181439790fb070e0df412580eb0bea17ac22f80d100a601340518555018234ba0acc2ef12bd028e2fa85eb08be03ac0268cfd0146056420c40b981720164630804d125e17ac2f185811a0217d422f80eb070e0df41ba824b0632034411f815f029e2aba0afc93313ba05344eb415b875e014a090c0370bd6178c1be8121058a056c0af8189217215f20ebc8df155205620adc0370ece1d942f5837d0e6a05748e9818882b31dac46f8718824317ac1be818b00920b1405cc0eb00b201342fa85eb070e0df4034824b08be033c4978c611932027611f806793b209f444e40498202014c1c780670ece1d942f18375036206b4034809d009205640ad8735001a01642f5837d012a02e41d28121031902e62f5837d002e0632024c09d0202178c1ba81ad036201a4029838f00ce0124105800d14da299c00c869f012a1d9c5678a490645012605c85f50bd6116404e81010bc60dd40d681b100d201643b385f1070601241d28d590242050465c892101b20e82090c0eb00b2014c1c780670ece43341f18c611a42090456740498bea17ac22c809d0202) (ReplayFast.packedGroup 6 0x1d1c3908297043e1bac87440d18bee0e1434286b4813702fc0a482af038606f4440804d036606fc1bd85f70bda0e1404d827b051227bc51780d10d6a14a433586870d0a286451181a10e7212ac2db87470e9626f457c409b817e05240de809b13f226ec0e1888103660abc18f87b90f0a0dac02884590eda29d43eb88170b161b34515858d0309026e0d980bf02920abc18f87b90f0a26ec06b809b026d061606c8185073a136a2c5c0bf063e052402681bd137a15463a08a328a5317dc1c2864322a1116601a84ab026e0e6e0ba80c4855f06f43b18761145e1eec518409b837a02fc0a481c3110220d44dd837b0bee17b41c280351432026c3b1875f145e0304519409b817e06f40a489bb0386220401a8a190062035c41a831f009a17cc0d981bf0bee17b453a836b0fae1db40c2809b055e28ac1cd83a31aae104422c863d0c720c7632b8604855f17dc2f6858d234102fe4dd8381038606f40d981bf070a07044a38871068a02fc4dc831d0d821afc4bf80fb135e0c6c17480db0a562fac2a589550f7626d414487b90f0a444c09b82af006200d40e28529133d152e01982850fea04da18ec37b037e02fc4dc81bd128e0d144dd85f7070a26dc17885310a9645444da8551063a0c6c4b2897f057a093a2a8c1bf038621c4144853105e21d840d98a7510121e022a5c1bf136e1d842f6837b0e8e06f44a38345038621c441681b30bee0e1431381d70c0e1c0c35a8809136a0a2453a831d063625944bf82970e72180488c8648852f1c8412140bf837a06fc4a3834513760c8405f89b705e214c43af81bf038621c402681bd036617dc2a586270e061ff4404912d14ea0a0413d828912ca25d44da82970d0a19ac38081a08a971d7c0df81c310e206cc2fb838522a226fc4da430785521bb426940bf86421d7c39d81bd037e251c1a281c310e226ec02681b30bee0e1405f87350342368418391511b3226d435282890e022074412919f14ea1d04174858b12fe1b1c4d74307809a36840df81c310e206f418389b50cb6197404d89650a0230a401a8033133e19144aa45018bee17b4280840708c514060e1837b070a07040328219049d0c1e0df81c310e207043dd863f12aa0b260328033185104d63298736817f0c843af81bd037e251c1a281c310e226ec02681b30bee0e140e086e10dbe2614091810305ca335c3a986b5136a0a2453b87ad0591013602683070dc21b7c05f830b037a07042f6837b0e161d1c0e181b3037e17dc1c28a0d118a2dbc4c9891b16ce2cf43af8593065a149c2da82e506921c1c8a88b6b051212b43df40bf8e1617941b987590bda0dec3a381bd036607042a585570aa2284440280490ebe02fc0a588f903aa282c29387e70fb6140205fc75f037a070409181c3036606fc49d88651302264408182e50692149c2808ccf0fba1f6439e878b14ee1ef405f8134942306f40df8a1c860f01342f6837b0e161d1c0de81bf060e284450ec14f029a1c5c4a64a118e1617941b98759038606fc4cb8a1111f2052c43284ad09422654341898c9423201429882f10bda0dec385874700921d7c2a8854b13d306cc3e649cb838606f443c8289141d265e0de81bf1422052c4cb4049837a06fc02448f9838606f443c84ad0942283c3418a06900b06f40df81c111d2052c47c43078e1617b41bd8747038606f40d985f7070a0704402915113d20c1c50688c516de246c5b68b6b0ebe06e619682f10a620a240dc87750f1629d40cb81930613013c0ba8132860f070c0de81b3060e0c244dd8149146228cc44089cb145d27a60e181b3037e07044c989b9136e21c447889b5060e0c244e5c75f05e214c44dfc289225506e640481b8900b1c2c2f28373009a1d642f6837b0e8e189c1858804937b05242c98a32937706f40df81c111fe052447849ad8ec226a61788531238d201633581c3037a06cc0df81c1141a23145b7899312362db43af859305e214c43818805100e1fdc3d78b6b0d062d742dc84a10f451eee2fb83850c824542026c1bd037e01340d0406f81861dc43dd404d8bda0dec3858747009a26a4037404d837a06fc38e8711009926a60de81bf0e1e01260248a12934f33ac1e6cc39088a33da17ec2dd054a0b743298753079a187c379918921f20bf44d489a70e620c542de86c50c0a0e4400483930afa07fc2f68263008526a630f875305ba1b0437949a785ba1bcc15186c10e650f3618883cd06760a8a422c3630d2221124d0c30f054d03b617d80ed0a7e051208dc11b0b9206b24cdc4ef09e2011a4c3d17b00b2314a4bec3db09620f724bcc437095e10e24b3c4d501fd25762ba84d288970d4c0f0844b23490cae25780a309a60cac26849578caa10e2175c38d05d524be18a82d90551248e30a8b7492430b4415a82a2923b009c053464b8c2e0fdc304864a923309bc05248fd85ba14b246fc6bb1add23763a9917e91b70af48d248d38d76317a464c1c3037a0e141b980ab014e009413748c187be080432648bb8bee17b45ba8462916f070c0de90d8916b17cc0e185f70382017403280130815226e0e181bd1113009c24280a690cf321c2ba8c6a908314541ea483d8e2a19a241ccc01040632f240cc7070da5202e2f985e50bee17b463e84d7190d20061c08385044e007c10f47f58f0a1ee23f9c32d0e811fbe30a87ee8ef7)))) (q (q (ReplayFast.packedGroup 6 0x1d740998995095a00d43a387390cae01bc4cb86bf0d82263c4bd80fb0b0614ac06d87e519521f2c2aa84d880df17b41bd80350e8e026c39c86570bfa18040e181bf00c6052c4328133132a12b40de81a10eba16bc40285f705e214c409b817d0c52262403781bf00c6052c0998179132905f60d98d770e06152422341378df6070c0df8865132a12b40d985f70bda189c3238703100e1e8c037c5850b06262c854898e806b01bc0e181bf00c6052c4328133132a12b40de809b03421d742d78805009a06cc02487350b0e36846d2865d0cb61a944ad898b1b3200d44d48996806b070c0df88650a0230a401a8033131219144a9406f838606fc031814b10ca04cc4ca84ad037a026c0d0875d00de16bc402804d03660dec2f6866b0e96208c0bd87470092161c3d18531026e265a0bdc6530e7104de40e919f104606cc0df85870e821e8c193852b12f61b1c4c74133837a06fc04d81a100de070c031814b10ca20ac2d78805009a17dc1c281c10d6a4544335862702921d2c39a881f226604cc4cb87bb0c7e0b244a9413385e214c4381409b838606fc031814b10ca20ac02681bd0bee0e1404d89950d6a4544068868312da02ac04081d7192d026e03781bf00c6052c402804d037a070404d81370266265c37086df1302048c081875319ad04ce33581c3037e052c432896d010212b414487630b5e20140d9853102661e8c3de87a50ff61e6413086a90f2618ac08181ea826706fc41585f3038606f41bd85f70bda161c2c185471332263c3a381490e4204cc30e868f0156322c643862909d2102c4c4413780c6052c0df809b12da070c43285af100a17941b98759026e265c29881790b0e266439081330f021ba437587fd132226043cc81090f25026e03780630b5e052c40285e5037e0e141b9809b0eb204dc4cb853102f2161c4cc872102661e0437488450dd61ff44c8807f13021e6408481a482f3018c402853105e2070c0df814b10ca12b43b185af13d104de1b981bf029620141c081bd06f60e140e086e10dbe26040918103199e334c35287071999026e0e181bf0296219425687630b5e20140d9866b0d161a4434a898d010604cc04d89970dc21b7c4c089910206149c355409b8a62026a099c1bf1056161c2c189990f12263a04dc1c3037e219425682890ec617cc0d985f70f461ef42ed87fb21ce1dd435484750186189c31483bb0062103c4c4406f838606fc031814b10ca201402681bd06d20d440cb8193069a0d240d0896d130203443708995132e12b43d4803312a607bc0f3858b0ea634f2031c1bd037e01bc506813316d6018c1a8834d0342034457a4063837e01bc4c981bd141a20fc2fb838502662dac35a91510292018c19685930cd6070448d809b16da14c417881370386231402681b302f206842dd874b104620943d18a75094209ec5ae868715e905e62fb83850d6a070c46281bd141a06cc068868315ea2d7413d85b909421efa0bbc7ff0e0505261bd85ed03ae1d1a099c1c100de246c04d8b6d0a620bc409b81bf1326070c46281bd141a06cc1bd85ed070a0a2425681b900c61d1c0a48133064a0ca40bb817b166a2acc8fc8033223229aa0a4c83f0382246c0e188c5037a28340df8351032e064c1a6834903421ea457a8b3d052e00c4019878d14d504ce0a484ad05121efc1b5817902fa01448ef804f032204ca0a4c289033606640ca836b00a2477c184409b826e01bc0e0891b037e070c46281bd141a01340a4809b05da0b941748a6b167a2cd43dd86e116d6068425685bb0382246c0df8993037a28340d986c70d822d94031858d0a562f6a09bc06f107e06f4506804d037e17dc1c287630eba1d7c5fa8b6b0342018c05fc7210d6a454434081ce813701bc0bf81490136070448d81bf1326070c46281bd141a01340d9836b2296477c8cf813714d600cc3a780bf16c904de037817f0292026c0e188c5009a1eec09b84ad16d505fe0de8a0d037e0d441a481a10dc22cf20a4c1bf00de264c0de8a0d064a0cb459a86c100c504de0e0891b037e264c0de8a0d03660dac8a591df233e02fc5b2858d0a5603643df8195026503168ef80510a5e116205fc6bf00c6164c3a0409b83862314142828914d61eec5b5406f809a070c0de81b3137602fc0a4831f110201bc2eb85d50a5614bc2988a2b143228c404d80c5026e29d41428289139e14a45174137837a0ba436389f8818b06f440b86bf0aa1026e0de81bf06820d1c50086e1034101be0de80bf0292070c440831f137601340d981bf0136273c019828505da0abc0d0806f145e1d8c2568367068228043708a310c5604dc3bd80c4826f0bb41428033037a06fc1bd838500e205d40af8137049e1e1c0e2879f02fd0d9e176828500660dac2a58051073501be0e181bd110206cc2fb83850d6a1a0c0688a23015627bc250881106862fa403742af93760bb40e181bd029222041428033063e06cc2fb83850eba0d1c2a58a7506d605d44128051018a174c256874b145e19ac35a409b837a02fc0a481c3110226ec02681b3037e0abc04d836705ca0bc41748a01146227e43dd8a2f095a1b840d086e7145a16cc3a688230f461b044de409b817e05240de8835009a06fc04d834306820d1c4f78a010342136c51981bd0dc2127c518458b870a0dcc13744db83de0e041bd85ed070a) (ReplayFast.packedGroup 6 0x195c0288a2e813711940e181bd0bee0e1404d86b522a203440558c6b0176221404289f28177070c0de80bb010a209c0a440bb905e075a04dc465038606f44418a370e42026c4f8804f8156013a04dc5ed037a28dc41b81c112021d240df82510cee33ec348806f81361e244fd80fb01ae3272031c035037a06fc0b685f70bda0e1439d804d0d6a28bc39b865700a333ac20a845f143d013639d8134809300d40de81bf02da070c2fb83851276251c414885d0092252435a91510292253438b8cff0e6a03443418050809306f40df8947127605b401a8cf70bee17b4024894d0e2e196c67f893f0e7e1cda024c1bd037e05b401a8cf7009233ec3528cf303862174256828910520704470894712762fb40d9837b0bda1d1c14b870b129e0d1c2d6804d126e1b04366894b128614c4401404d86360ba43da4049837e070c0de885d006a05b41bd85ed009225343a3817b009a1a443478051926a02ac4a0804f810a31aa026c5ed06f61d1c32981bf037a20a40e088e101361e2449b894301f6036c64e4049837a06fc4a3893b02da00d439d8717026a33fa01ac1bd037e0dec2f6804d00c600d40a7814d00de013c3358049034205ec1a387470e96253440e858706422d2a024c063006a053c0a68051009e01bc0df81c3037a21740248949095a1d8c02681b306f617b43a98747129a161c1908bda809f06f40df8063006a053c0a68049129220a40e088e1009e180405d86e904861bac09189451272041c6698ccf0d4a332a05dc04f0c0206fc0318035029e070c0de814d10ba01244a482890ec60704470804d03660dec2f681a10e720d1c3a38da11b4a2534352858706421d046cc88170c3229d469e82ed05ca07aa028c1bf037a070447085270a62251436f894a809f01bc0df8063006a053c0e181bd029a21740248949095a0a243b181c111c201340d9804f129a161c1908741102a1e8c29585270a62250c4a2894b0d8e1b7c49b81a105d2056a027c06f037e018c01a814f038606f40a6885d0092252425682890ec620a40e088e103660dec2f68747009e1b0436686cb1296250c30282f10a62160c39087a303420d1c182836a809f17b41bd874700de06fc0318035029e070c0de814d10ba01244a482890ec60704470804d036617dc1c28373126e0c6c17480bb03421ce41a3865706d629d402888250e9619bc49a827300fe013c22f824b127e01d40af40bb837e06f449b85ed06f61d1c0e1885d095a20a40e088e103661c8430287890d7a250c07d894b0b06036c65789ad0d4a32ca037c063006a053c0df81bd029a20a42f283730b5216b42a7854d0b5625140d0894100de1d6437686e9026e195c30287370d960a8a037c1bf00c600d40a6814f037a16ac4a085ad034220a42f6868f00de0c8418d894d126e026e36580ba80df00d4031814f029a06f40df85ad034216ac4a08695126a0d0c33581c111c216a44a286df12960bc40e1885d009225242568289009a06cc8768629127a0f243a983bf1add01260318035029a053c0de81bf0bee0e1435a80490b5a16ac0d08683128101260318035029e05340378049037a06fc41485f7070a1ad48a88149129a0c842c3875f009a06cc5ed406f837a07040df88e10a5e14c449e809b1295012601a81bd00c6053c0a681bf105217dc1c286b522a205244a683210ebe19ac0e1885d0382238402681b30ba612842558941127a04cc343809b034224d44a5834704f60bc45f2403580c601340e181bd036606fc1bd85f70bda0e144028035106224ec43c80bf00de265c17880c50ba612b425084ab141e281c50186b502661a1c060866b03422794024834f04f60cb45f240c5837a00d40318805037e24ec03789970a6202fc2c481b3018a06842d687a3100e1e02062c063100a01bc4cb853105e202fc0de81bf006a24ec2c481b30f9a018c0378997037a06fc01a893b0b1220c4402804d06f617b41c285a90a9e15342d58a0b140e04cc50780c502ee1a2434787530e8e36846cc80490cba18ac0af86051392074412341778a6206f40df893b106217941b987590dd204dc32b87370c0a1b2c36489f70f02282406b919a826f17942fb84950a2a35ca062c035037a018c2d58a070266272c2d48a0b100a01bc4cb853105e2070c43c81bf127620c42f285f706e6189c09b87590e06201c0628a03079233940a5c657048504de3138035037a018c402806f132e14c417881bf12761624418804d029201241968176826717dc1c286830d6901be05f81bd006a018c0df8133026e01bc2d485ad14161b7c0d040bf837a00d4418804d037e17dc1c287630eba1d7c5fa8a0f034202fc5094137837a00d40df893b00c6201429585270a5e28245058a030dbe068404d89cb026e1b1c37386bf13ee27f4024832701ae0ba41a587f0826f06f40e18879037e24ec2fb85ed00e60ab4502409b8bee0e1404d4133837a070c43c85f7070a12b42558a0f1406026e31f915080df018c0de81bf006a24ec2c481c310f220140d985f7070a1e8c3f285db102a43bc3e587750f1601bc50791510f7618fc4e48a03050a0bb422c406f80c606f40df8035127616240e18879100a013414481bd038621e40df893b0fe6284c35f86c1141227dc174832508b2061201ac063100a070c0de81b3037e0dec2f681c1029616bc432809b0342)) (q (ReplayFast.packedGroup 6 0x5f4030454f87ce0f0a2a6c2d90ba1152e1f485008a9317f42fd87530cca07c22a3c46512ed15061f4820922f114ae8a8869a8a530f94293c4d7073d0d861b081ac8a171554264442d87ca11c421d842d0869140627f83c489b713fc19544d9827a05042a08060895714cc27a44a78bba179c29144a1808645542f98522893f16fc83c4461840a080c6df445988822ce2229c439086a16f4228c5970afd112e11d81cc888f0b7411d8b1a8427084c0fc43cd85ba07e21a7c5fb069d0ef616f9188874f1104178436386c61bca1cdc5fb0a061d9c2674323887225e419143798ea61cc21b4c01f03f90d9e2fe85fb0362065c1b086a08357170c0d542f785ee05021a8c1c1037e03da1a7c7530de50d2e2418439130e10d21a4c2db05490d1e12c911a868b0c2c83f434380560ffc28583da868316542ce843686570f941e2432782520102192c57303720c861958438863f1654023431b8a8a134a184c02108060f6a178c55508350ba61de841c85cb0f9c1cf42c984a21a82157c05908710ab607b910b01fd0a5e21d81bb87be0e7206dc1bb01b506de2c881b6812b185c04a42858c3a1d6a129c60f0895093e1f9845282bf12bc0af40f58cd603d2028c61500a1013630a804c848f164c3f942238c1a005c27991428443088c1bf822083e3194c46e41d180d6222204ec615013906e632b8252836b182c2ec41a5847e08b20d0c021074d04de1ac813682370d7408d419b80d6226a0ccc61706f1065e1b2877e830b189452241818c2241c20bfc3eb073d05f617f814082f7110423841798b3e1d1a0bbc38f2245057e2588bbc82b70b7c1524149851a0d6c0f7826c826f1cb409ac5c10eb104ce31084608263188c37b41078bb61dd406140f583c606f40df838506e601fc12f82751269036e25380730fca1f2422840d18c262dd2062c46b083902fe0e181bd1446235c0408b128177145426940b78916255a05ac38506e609b430f8272809f0b7415440498ea605ea01ac04f006a06f40df816d19ee070c1bd85f70bda0e1461c824b047e012422f89a7113901260de81bf02da00d4027838506f6092c67b8c39047e070c44c88a5016a1c2c42f831f0b1201242d781c11096104c32b855d0fc61e5c0c080d701b2225461d88a0816b070c1bd85ed0e8e33fc38b88a8809f00d40de81bf02da012467b804f079a33ac05b806b187231ac11f80b4816f10ec1bd85ed06e610dc21986570caa1d1c67f85d119ee070c0df837b070a30e41258073047e03944b2870f12d1026e15e82a6809f06f40df816d006a33dc04d85f70bda013c22f81bd037e05b401a80b718d608b403581c3037a094405580a50916009467d825919bd02de02480b5810208b2037c21903b9013e01a81bd037e05b40248bed03660dec1c281c11872092c4af890d15922abc2c485af068a0c7c0278ceb00de1c2c105855d18d61f8c3f080b5016e1e5c53a87e502620602037c37b0bda1d1c67f8717159d013e20c804f0459018e30790fe80a3181c3838646809b181c3838648809300d40de81bf02da01340288063009201bc1c8875319ee33ec352829719e501be024806300a201340de81bf02da00d43a9872119ee33ec3528cf30c2a01bc062809b847e30e2037cceb19ee11045ba8ce2809301240378051009a06f40df816d006a33dc04d87370cae02ec05f865b018b06f41bd85f70bda0e1422f824b13b103062368418817f06f41bd83850496277a05dc31f038606f41c283730cba08a411f8a33110a27cc2c481f100fe09ca04dc13500a101be02880630ea606f4418806300a201340df816d006a33dc2fb85ed19f61a9467982430cae1c84509865b08be2812031c051009a00d40de81bf02da05ec39c865700c601bc50a4063837a06fc0b6803519ee0134028817b19f61a94679837b0e72195c02481c3070a0dcc18f80630b1201bc443809b04e601fc0f880710f41026e0de837b070a27d412e8259045231ac66f89e1004a2fcc123406f99f633ac4d380f480c733ec67581bd146a19b420e4051806a06f40df816d0bca0dcc67f805100c61d6403787170e2228d2037c1b51419018e0de81bf02da00d467f8cf700a2013432e837b070a01bc04d8a0d1062275c4f2870f00c6285204dc1bd06f60e1438b8711106a27744f78a3500c71a44345806280df06f40df816d006a33fc67b8051009a19740e1837b070a026c38b8711106a22044ee8a35009e01bc511409b837a06fc0b6803519fe33dc028804d0cba070c1bd8385141a20c443c89d70e1e013c50a8a0700df1a3c34480638e861812028c1bd037e05b401a8cff0bda0dec3a38a330e3e284a027c251038606f4232804e809b00d40de81bf02da070c1bd85f70bda0e14026874719fe014435a80631466284c442871d1476034434180bb009e27ca031c3850bee06f42f6837b009a1d1c01a81bf02da33fc02891510d6a01bc50688310e1e018c50a406f837a1c5c3888835146a018e33e824280a3283c5178717146d01360318051009200d40de81bf02da17b40e0809b0ca6013405d8901106e289451b868f00dd02ee0de85f7070a454434188330292289a04dc06300a200d40de81bf02da33ec3a4867480c7014401a81bd037e05b439c865719d6269c20c4051809200d40de81bf02da17dc2f6838500c6026c0bd87390d6a) (q (ReplayFast.packedGroup 6 0x25ee0de81bf12e202044a04979871e44024adc5e506f617b41b9895a915b2bbc456808313c524760e181bd092224724adc3190b0200d248ac5e50bda15f418b857a9167070c0e08915116600cc52848438be617dc0bb895a817f070c0de8843017d25d6234846d18fd25b616e8c0892cb24b401a495b8c32103a4aac1c303820e741ef8b2500c9254e35d8cd6929f08241038d02929b17942fb86170c26126a4a5c37b070a092a3cdc1c3037a1e6a4a4c6d10dc6133a49cc3911271251e245826e90f734b483f8d8c8f831f0460e83e71ac51e6e4f3879b115e021c43d479b838606f43cd49458a8a0c0c01a40c199a60304633493d814a02ac01384948bc700ac2f147dd8c161f7249dc293044924e600d9076926f0d6418c49358bd2103a48dc6090c9914e6279860d0dad07de154802906e20d543c181f7027245121aec35706b9050629c8140849b0b741268a4a879b188c1e648f98c460b7414248dd857a292a46bc1ff003e089a142c1fd051a07fa131c02d04c607ec14d8284918b1a5c443874691530bec15245398a7214fc26740d38532034a037c60b00dd226e299859f008d1f463298bb2835f06b40d787a78046049223ac01d023d098623a82610f4e1f4244cc28f0d39225630881dc8ccb183c3324819857a206219ec293067922261fc822281e70a8426984d101e605b40b78069084518be19c862e910f13942684115822a00323b4c60300121da2168c2d105660a92442c2e3005207f2441c60709da1d8a440c0f701fa16840c548798c2e1812438cb5505860a94432c2ab102921162ca85c1008d20fe131821103f10336066821b0812019241bc01922b920d680a8ff9089e39821a0c51109a50c8e1a08322906712cc3438db090630b44152482f8b2e1602414c2bd105120b616f86f88ee7048428c82df02b61dcc415c0ed02450b36166802910460a92414c60f03b5209e16e86230df12096545857e90470b3c17d811e903f05a41aec35d0551173605285cd0151169e2d3818a83ef00a416d81f6903b000415e82a51033094c1534817899e00043068058902b04ac07043218c020c8421b43238a660c8a1bcc65306f120462ca85330b7a011a02cc05922852026221841a80b30ee402c84d0900f16fc02345eba2860ed429985ea900b0fec5ff86468aaf155c86b48038c2e073a3ffc23916c11ff610c80ac8ff701b472047f58c4243a23f9c2c123490286050817081df03bc31b47878c2a1e1a3d2c6070f491dfe258877e812b00ac04a431d87220c72192c65706491fc6303881884cf188c13347c98c0e1f2238bc0270e2d1006310840087ff185c1ff47e780262ac2380c06d0e0116d603685b48687185c1a143098c2e0c22025c02900951f961c8802720ed1e2e303878a867f0a4c19f824a8fc7118c219466183e21a8425c86608fc3120c8bd469f8c161a7a1b4c657039d085630c821506d11f7610c801103bd1e9630a819908061e1a157c06b090a009c15747a38f461e921ccc3990fb7130c1e242e9873e0ba426447a587861e940f447d9878e11a47d447018cae1c022dac6570b69099e170826703fd1f5e21987d380a2193425c87ca8f9b014432687cb85361ad234fc6190d3d1f2638386d08f87195435a47bf85861e323dec65521fd1eee23485508f7311a44bb47b5847243123d6c46d0aa11ea610087d28f4b080467647a38d4619e23d0c4431ccd1c0e31087028f3f08e4117479984b21c723cbc30b21b91e4e2e387588f231c1c3b186d30b3e13d23c6c191021d0abe1ec82af07b91e2e30087070de21c84369454d8a9a1bc23c3c70700a2193414d8bb28f0b195c21c47818e0e1bca3bfc5e90bc212dc2bf84328ef7405c32990188eeb1aec7b447658d763d5a3b1c7070dad0abe0cd8485055e1d923afc2bd03c11d7635d8ff48eb71aec7f0474fa1be14b23a6c7070de11d2e24881988d3f2fcc10781df0d3e07721a5c65506951d268e884cc8e871bec26a86d68e8311b4247473f8a2a04ca35cc60f0d711cf62908a6e8e77181c7db473184be023a38fc3df23a11c7611d822c8e331f0c3c8448f84ba1e5223ec48f08fa011a38bc51b091e0f72388c25722351c3e28584f716421072381c51b091a0f72380c579086d036e2c880da8dd708fc33346cb8d961cca374c23b17151b2611d84668d83119412891468803142420083da86b70d6c13646bd88721aac21a46b98c0e3f422a6c54d0ded1aae20f837d00b204ca1ffc3ff0d5314241ed469387d21a46095820700811a3e10381e88d1711141784685853a0a6c03041a98bfa06a2341c46b0aa117460f885490d621ae22c4c5890c161742340c60d1d7906a60d581a9032e1ce233bc60f0c0e3d8a32dc60f0cb519d63038f948cdb183c3068f5a8ccb18347e3465b8c0e3faa324c60f1fc91916307860d1f85190e30786071fc518fe11c81cc8c7b183473846398c1a40fa2e6c5cd035918ae23286928c5308144f645db847e42622ecc2510349175e22783a08bab113c1ce45d38c1e395a2e8c5890c2241122ddc44f08e116de237825f0f2916d62bc84388b67080c0e545af84762d822d6c4ff0b5711bc1e345a98df618d2106c20d0e31164e15581ca8b1b0f946f2458b83f607fc17a82268b133f1c3048fea8b0f0f9c280458387ce149a2aec3e9078515462aa841c82fb) (ReplayFast.packedGroup 6 0x91442580d91141074e0258cbd186a0e040df837b070a074c3008843048a32fc10e8239107225421e5c3df00c610ec0258657063a10d423283cb0786331213ec04b0c1a30d4031843b135213a44bd8bb90172326c57583b9076232ec009817503a618041e788cc83a7012c65e8c350722018c0df837b0bee17b41c28605048a1f0c11c8ccf0e8e074a060c04b186a018c661844f199d019e35d8cc880c7018c060837b0096019c66383850496195461a837300d610bc2148c6704e622aa060c04b00ce331c0318ccf186a08fc1bd83850496195c2f687470caa0dcc2f2875919ae06f40df80c1084a00d40b5831881832b3c3868ad080c7012c61a80c118ce116c661875f160a30044aa804b04fa334c0338cc70722018a3afc04b04fa334c0338cc707221d7c031c06319791d7e02582391869116e025860d04fa334c0338cc7072243fa13ec04b0182319c12e804b04f9030602581c3037a03040338cc700d60094052825104fb09f461a40c18096019c6638c35038606f40608cd3091602ac128827d834a333a060c04b00ce331c0cd8cc500d60e4433580c10096019c663806b038606f41c2837300022462060c1c30382030400d88b7129e017a060c04b197e070c0de8c0104fa1194055825103d2081c060427d80961574060c2431995019e0e181bd12ca019c5708b110155019e4b2875f0826252c02581c3037a17dc2f68c670182194c13e861f15fe116c033427d8096319c4a581c3037a0e141b98cbf04da095c449827d13a925960258c35047e333a3afc4131296012c0de81bf12b62d8c61a816b00061d7c5b189648ebf08e465e860f0ebd26362f28381038606f42fb838506e6070411287e7131926260258989193525ee0de81bf12f525fe0de81bf12fd26462ba88b087c705d4025815100f202cc04083e303ce32fa4c4d0c1197525fe034816892f715d44b8c06d02d525be1ef82ea929f1194868494d8096338c63d90d71985251e0e181c10026101c02f4803871e200a466c5f30bee103c491840c918f0aac0ad48bd89da133a45dcd11071632aa457c6bb1851048e00091428097012c4578123006a0c0c4bf8023185a437462048af915e008c4bf48b1837a06fc4c848af915e048c01a8303116222bc0258123006a0c0c3cf90dd1a0522ce221841891631e7c63848af857a056a07ac0f519ce329c0ba8c48915b184c87a447588ea253c698488f929a073a445c94d24091e6e692897118111bf60e181bd08ea1bf412b888b0106271a37ec1c3037a22cc44780811399178e274846288eb080c1038d148247070c0de838506e6012c4638123004601ac37e8947014d048e0de81c108ea13dc16f812288eb11d4000897e88eb012c46381bd0382178c1618123023e11d4290879b1a4a0e141b9826d000e22b4457881b117522be2d58d388f37012c46381c1037a178c16184750246148408f838506e609b4003879b18220f1c23288bb04bd1e6e02588c7038217cc0de85e3058611d40918521070a0dcc13688ad03860dec2fb88bd1892095c059879b115e10342078615119a248c458842b049625ea3cdc1c3070a0dcc13681c1109a0e041ef879b007225bc112888a917b012c46381c1037a178c16184750246148408f838506e609b400388ad078e0f14232846f07be1e6c1f488bb12de3652456cc7f078a2fec1ef886107ce25bc63d45e3870a0dcc025826d118e06f40e082df12fe178c23a82a9000e0c0c4568c7718fe0f1c23288bb20fe324a45dc5f7070a195430d84350d3622ec8a848ad870a0dcc13685f306f617dc45e840d081e185449188cd0caa10ac12588ad1156097462d48bd870a0dcc13688bd0f3618341da8997083e186c4c488ad838606f445649978722181421283b492df185430488cd07691e6e1c8879b0f8210ac12148bd838606f445e8aed010227fa3cdc37b070a1e6c3e089970c2a233412588aa919b109445d48a390de228c03b88cc9157070c0de81bf12f622ac4ce8aa100e225ba4cec081010a286a463c5e50bda231c2be83bd0af525662a2841b083a11944bd48c7837a1dca05ac0b501022562074c1c3037e03a44ce88c700e22aea4d4c1bf038213ac1c449a7875a13424cfc61916e925c61f48d3084bf097c5fd486197f60fa4645425f88de309207acd251ad617940e181bf0bee0e141b98c7f093609d412f80f510c2020c4b8499987ee2a1a4b4c06d02d10fb600b912083a70fb44b44009929620a400491030bda0dec3a388dd07020e144cc801103a61fc4112499992961d7a4c9c61b0de619f432340099332252c1c0837b070a0dcc002838f00120e4c0f0897f0942267c4c9895a933f17940de81bf0bda45f487c857d054200d24ccc94b00061d7a4bfc1bd038225fa4bdc1c3037a25ec4cc899f00ee21dc0438892933f070c0de81bf10c2021c42e4999837a06fc03a808300e624ca4bdc89f00e625ea44fc1c3037e227c03b886a932f0e041bd838506e62fdc62483e7188d265636386f0932717940de81bf0bda002c1c9857b02d52646034816a931f320c60a8b051899262e60a812b195103060608cc68f83262c3e08d40841f319c5fd8b5518c507e6107861903f1263624a826f0155262e3e08d4d07d230324c4c25704ba34e24c2c9851ab625d46b5498588d611bc6bf4981820a0f1a4bfc2df023d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc06dd07f04b20c0c84f4089817a018c05a8657086e06e402d804b0be61794291808909fe31fc1e78d6b01363494862825903a604240f6409b904e0b741454089817a02d432b84370a8a10d423283c7099206fc0e084d509ae03ec653405b816a02f4031838106f60e141b9805b185a01ac0cd83cf01d206e4624846512ee312a02dc7011872018c044854500b6435c61e83030135022601a83030795016e61c806303222f9c209838106f60e141b985450ae6056406090d718960c0c18282a705520aac161844b039607343c6810b05da08a427d84fd00b6022406d83a082b330e403181910a8a435c18182a705520aac16181cb039a042c11480338066022205ec1590bb230e405e85d907020dec1c28373189a30c437f8c4b1662315a37fc0b50dfe33c205ec5d9037e07044a58c4d017a000c07c86ff89aa424462b40bd837e0e040de837b070a0dcc0b48303017a447445c8c5681f70afc07d45d98dfe056405a81c3037a1c343e18ceb0832119467b85d901551f0e0de81bf0f3908d60e982348ebf06fc0e0875f11d51e76034917c8e1b1c344a5879d1af608fc1168be1010208d23cec94b0832106c2328545115600d412888ce8e1b1c34641475f838607044868071109d1c3620d8545191e25ac01a427d832205444a280c083a7070c0de81bf03a624fc038887c83a7070c0de81bf00ee01d442e415983a6252c13e80bd037a06fc3868443101215142aa8159076e08e4688470d837e07046bd8d0d0bae1f7c31f427d929606fc13e8ca91af605d4227823f12bd09f602581c3037a06fc2218809083215142aa815908ca00d411c823f060634646c4823109a6183c15e910704a213dc0f082c3115602ac008820e83a70e041bd838506e609f4626822f0e1a074c88e470d846209440e180b5037a1c3461680ab08ca0f4c62b470d80c61d0486b90dd18b6155462086530c3e31441c990e884fb0c0c01a854504fa313237fc443089e35ea339c5530835116e64b86bb190d10a62ac90d6809f0c6402743e38632019a1e7c06b0dfd03a603588c8816b03a405a8c44869b070c0de83ce846b070c0de81bf13b224cc03988768417021c11840b581d202d40d1c22f047e3542074c0b5038606f410583e31296256c07481a3190601a411a823da1be029211ac5f30bee009c00d8d5b081a116c60a41a392b6252c221822f03462b841d241a38886051c0d188b10a8a20220d1c23117d2018c0e181bd0366070411c8235047a31c41c58c63069a01c442781a310f90d3603181bd036606fc0e0893f11d6068e1a685b9034604b43ce43a5838606fc4658ac500e2268a074c3e31296082c05a85e50bee01fc118825104ae22ac232849709321874459894b0be617dc694802d03f608044f68d0d074a2fcc60a8d7708220fac074440b837e0704472807312190f8e05a823104a20f8c10580b50bca0dec1c28373081610a43868067063201b421a86550eb2324c1258c8f047e113c562867315a11c361bd8373098225ec18c80350a8a219c8648c63045e0e2c11c8c7088532cbc455440b841602d421486550906102c12b875f0e191f066af897b19cd1d7e05a820b0caa120c59783e3072208bc11c823f1a3217cc2fb83a5081a03a444587c08e1b08bc11f8d3488170f8c1c8820b016a2cbc4478c7f0be617dc645840b07ca03a222dc3e701d110a612883e30bca17dc24d842904ba0964217c8fd18ed10a61288c9304ae23f469c43e3816a070c0de806b033608c412880ab014a1194245802500360f8c12c8c250a9e35aa1f1cd250a9e3022105c0b5041630b41f1823100d6070c0de825101560294245802518b6096462043e3838606f44ad8c4d116215141e7c23104a22034055420b816a082c1e5c23104ba316c32a90dd1882187c117839118ae08ec8748c3c8417317c626820b04fb106c2208c56841731342a98c51196a315a05ac303054e082c05a82bd187902d6181803500ce0a9c05a897b0a8a082c13e880906060a9c15e8d0c84fb0af4683420b86060a9c0a982ab039a074e11d8c5682a708e458f40b5860600d405a85e50bda16040358303054e0aac01a854500c6074c1858c5f192e03040ba8cb7071618fc0a941d3855630e431f82bd19b502d618182a7057e02d20a9cd1f0616336a05ac303055206f40df8169016a0b7406eccdf061634f205ac063060600d40de81bf00ce05a42f285ed0b020aa416182a70556151405a8cff196e317c0ba90c102a6037426a8191025604142678c971852145445b881b1add02d605a81ed0616036612c8cfa816b195421a848b061602d2060c19102a502d65c28c6a80cf00d42f281bd037e17b42bf89690af5018e033804b198e018c61a8445199d019e02580c104fa33244a9806701820064025860d057a078411982a505860a9c18188db0402071406c84f3193630d4031843b0e02082c65d83e318cd019e0e980c10096183461a837b070a32f4033831d0416091411c80b48417012c031843b0e0232ec06080d909e6326c26a8c35041615148648a5b131102d60e181bf10be06f4499804b016a319a033c04b19ae012c060827d00cd074e060804b01b213cc64d827d199230d4031843b02ea32ec380895281b3012c3068c3500c610ec0e1837b070a070457583b907622a5c001801319360f2c0e9807300ee) (ReplayFast.packedGroup 6 0x17942f980d70a461f9c2f6857b005e06f40df816b1162252c00180bf01aa0e1c26a845b0992314460c88bb016608e445240bf8bca17b42bd81c100b6070c02585f301ae148c3f381bd005e22c40df816b000e018c4c5880d172a06e405f845a83730e041c2837304e609b40d182dd044e449206bc5e50bda15ec0e0892700c606f45168103169206fc4d981c311b200d415082ad166e252c06b8adb00e230c20cac0131271055657f805a81d332cc6318421195102f623a8c1d180a0814604404f8c2e2dd2017c04f005e016c05e80d98bfa2ee427484d10e5e1c8c0e982a8817b00bc02d911100b600bc5dc804f005e132c02d860d15fe25243778727055100be027805b038607040178cef017a195c61c892319e6055406c8ce70fce1884601831d0c22336c67b80dd84822c8a06cc06309fe0f1c67d846508de03a463540bd805e33bc031804f19d60f2c67d80bd0f72339a05ec02f009e17942f6857d079600d4181823104a2036447e8cde805f013c02585f30bca17b401780bd0afa00d41e5830310f6188c1a840bd805e013c02d80630702070c0de83850382195c06e89231b0a02f43f386210336306418e8c870c2206440598d11044e082443a40bd805e013c02d865702aa3634031838d070a0dcc6af8305223e34b4137887b0b6e0c0c64380bd0069055632b80f500b500be027805b02aa195c01780f58c362bfa017c04f02aa195c1c28373037210ac137802f03360c1405e402f809e05540dc842b070a0dcc13780630a8a016c32b8923009617cc2f283810bee0c1418e8621093606542078225005e10bc225801701ea13fc28083c70f36218437e825e8897016c1c683b5084e0032217c05b0032236a0cac05b00c6004c0ca838b01ea13fc2808b710991065602d801300c606541ef85011ad6036c692442b80b6195c1f1c62315fd06e602d804f02aa195c4918aff006a0c0c31186210372016c03181c3038236546b584ff0a020f1c1ef83e908ca309421c801303fb001c02f41b980b6018c83f8d250a02059c3cd8c77002606e20aac04f0bca070c0de85f70bda0e141b9857d006a0c0c1e581fd0c46188413784950156055464181671afd0f2e02d83af871a183488141fd806a0c0c02585f30bca07f46bf907f1a520d4616e83510e9e148a0fec555101a00d402d804b0be617941c081c3037a0e141b981c102aa2324055800704de0b740fe82a506a2148c3f38b95227d0d4602d88270e562bfa0aac063006a0c0c2aa90d700960e041bd838506e609cc649907f18ee0b7429684a112ea31fc27f8bb4809f0dec1b9804f07c503761c0837b070a0dcc625404f80b644441bd8373009e05541b985e500b60e3418285ed0b021ef43ac89a906f60e1418c826f05520b0c06e83af06a201ac05e842b11910ebe15386210a2a265426740dd86e60dec18c8063070206fc1c281c11882328c60483af01ba04ac474415580b60e3418285e50bda16043de89a906f60dcc009893906320aa4161815506a307b45c28259192505562a28cdf18820ebc06e8154860b183402d42ad80b6005c1a8428b8a2a1f8205ec05b038606f4055806b017a029420f8001119a0ed2141c41b1ab509f628a8bb883b317940e181bd0bee24f20e9c6e70da106e60e0805b03861f9c00d88b5127226320d1c05b0c220e3430d86050caa00220cac1c303820194400805e80df004403741078722149205ec1c3037a006c05240b5837a06fc4b8405b8bda17dc231805a811b06f40df816a80b7016c622806300b602d4083870119c6065463d8191017a0dec1c2808d0a8a00d4181824507160a0c652408d80b6065463d80b5020e1c0467180bd046602344a68175060632941c582a71536341a0cac05b020e02d40ca8062817b016c05a81070e02338c03180bd032231ec0cac06b03360f3c07481b91a8211944bb8d4882b31d7c07d8073021301dc4254107820e151402d8c451a8a106c2228d50820f016c62280350606068a07dc1c3037e07043af88e500ea211a05ec05b046a3112046c27d00c5022603b815480b702241c2837b00b6018c0468191049608d2046c05b016a02f4380808d0172135407d408d816a02f4380808900b6195c1c081bf06f60e141b981c11886023400181d901f2327426b80fb8bae33da046c06306e60dec1c08385188610d421b84650a8a03ec27f8ce7090633ec12e8b8b011a023c1198075020a1d7a07dc37306f60e041c28c43037e070426484d509ae03ec64e4089816a02f4380806307020dec1c28373011231ac035819b079e03a40dc8ce708ca25dc621408980b602d405e870100c6070c0de81b3037e0e141b981c10112000c003806b17d204240ac81d901f2074c631826d02ea21b44768943134a25cc097812b032a1124226827b020d07662f9837b0bda070427a82bf1101074e03181bd037e070407c8c6302ea23b44a1810305ba260a0acc1bf0382135440580f918c5042632b804b0bca0e040e181bf0bee0e141b981c10ae6129401a843109ee0c0c084862305fa09cc24d81ff07920b0c150805f055a083a084c46518ee41fc6498483078e31fa044c0b5017a195c0e181bd070a0dcc0e081b9086a11940448c8703360f3c6af83c307be0f9c1f28c191b0a006c03281d90149022605e80b50cae10d41c283730112066c24182731926)) (q (ReplayFast.packedGroup 6 0xd34626408d807a0c0c4a581c303820564031834d131502163af8075081501c60df83a5113e01d4039896080cf00bc01e830300d2070c0de823c807b25fc0174035805e01a40de81bf02d2018c01780690e0200d42a28009079e232423283730bca1d644c88303007a009403384ff10f5019e1e38008807b00bc034804b0bca26442f981c3037a0744291838506e60294413826e806b02340174009806a002401781bd037e019c01e806d01d100f601a80091ab6018c03384fd09f600f45f7802f028e070c0e082831296107421d849d189203ec0db80731095019e01a800909ee016c5dc8d5e807b00d40048063020a0dec1c28c49007a092c017897b006a00240de8d67047e08bc4ee83030af2019a01ec063006a0414004894b1ab642bc11a400989ee00bc02d8063038606fc0e087e70012000c036894b010a06140998465007a041405f823508760e8c07c8417131500f627b8085026611940c283df005e0024036894b0382016c0e187e7037e01c4423884b017e00f403b8417182901c6017806900da04cc232894b017e070402d81c30fce17dc2f6807108be03ea038c07300e2105c4c74085805e00244a5805b09ee001c5c18069000607040e187e7070206fc1c2837304da089444a80bd0c420f742328351005e01b44a58063038606f40df810510ea24c40a489c4801313dc0318155020a00240cd80850382016c0e187e7005e17940de81bf0bee0e141b9894b04de076424c82c702d605a409b80f707020e14112837304de016c44a809e810b00240e0805b03861f9c1c081bd037e0e141b9861d14de252c1368387044a0ab444a80bd10ea271c49889c500e230b404280be833713dc0cd825f0336016c0df81c300c604140e087e709ee00bc0de838506e609d407b81a3041e05aa0d1c385070208940df802f037a05ac0b4813711b6027e2fb83850d6e0e0411281c3037a06fc1bd80bd048a027a07bc1c100b6070c3f3802f070206f40df837b0bee0e140008019170605ac0b48227017a091435b8137013f21d44e389d31262274418289c48013016c0168b9d00121f840cd8625005a070402d81c30fce0e341c2837304e6027c2c540098266061401685e50bee002407b8498801304cc02d8b9d0c4a00220aac4f70bca17dc0d182410372126430e838707060026004868d02a90026016861d0382016c0e187e7070a162c30880088707252c1c2837304da0e0a1c3c05b0bee17b430483f7170600041e843838382016c0e187e7070206fc1c28225055a225405e835191c62124482890711e601c43e242ad80b600bc0de81bf00020f6c0b581690752133c48a41b99296070402d81c30fce13dc1c28373026609b415684cf058e06e400083a907ad0b1e30b82c68373016c1c081c3037a06fc1c281c1044a225405e88e3109224143f581b8855b06f40df802f02d224540b54241834613dc01781bd037e097c120816884bf016c2fb838506e61874241865507aa04cc1fb826d0a550906017897b037e070c0d181c1037a0e141b98273048215e412f88e1108e239c040845a84bf04dc1c2837304e60c0c0de837b0bee0704254824b0d6a0ab412f890111ea23dc481830580e219bc62d42ad8bee0e1435a81c30382215c425885b109a2164337865d1b39097e12f8071045d097e6168081046109060df81c3037a0dec1c281c110aa23fc4788917049602040dc8910841f182430b83f707aa107c1da41a3838606f401384f7070a2474052819b06e609bc07b8184829301c405f40f7805e016c1c685e5037a06fc2f6917d22de05ac2bd83a9099d02fe20e8c4c806b00bc0a38035017e1f040df806d037a03a68be88de817f00bc01a806d12f6016c0e1806303821f9c0cd80e90292068c05f80b3025600bc02d8063038606f40df837b070a07048be8067041e32ac45d801701ee0e2c11c82a1048a225c0818876841f016c0df81c109921aec26a8389196d068e01781bd037e30648be88ae829300bc078c06d12f606fc1c081bd06f60e141b98c4b22fa234a05fc02f12f601b40cd80e9016602fa074c02f037a06fc8be845a817f070c0e0802f12f621542bc8067060603a405f86bb05860a9411782bd0472347a074c02f12f6019c18181c103862cbc425823f1b1102fe0868062806b02fc01781bd037e1e7405f805b037e070401a814901d2329c6af801701e203e2074c05b034603a40e9c60d12f1068e02d81c1037e0fb20a4c02f00b626a46368515194d035e28a8c6c806b018c06a80bf005e016c02581c3037a06fc0e0917d062e4624003803505862d5406b87e7041e2e144b640d79296016c6ad8c7f189230444a388b50292256205fc0d7017e356c20d8c49088a359a05fc0bf0346016c4d48c3119521c4c65741a3817e068c6418c4d0382016c0e187e7182a018c4d4898b0166145442941a380c6068c09580bf129610742328515038606fc0e088ef10a6243c1c181b980e230b20d1c1c100b6070c3f3841b17ee111461040d7805e25fc18180d7069a356a06bc0bf04fa016a05fc02f0bca17b42bd88b1017e012c2f285f301ae148c2f6857b08b6070c0e08855037a23fc02d87e700c617941c085f7070a067c0ce80830102249448b83c90932247c33586870d2a24a449590f310421fdc3d78a850c4e24240d18226817f070402d81c30096) (ReplayFast.packedGroup 6 0x3f415382a501fe0c0419a85a702ba458c08a80448643113c2c7431f8c4a1df2182c0150fe50bb63a986530cc10ab625b840e828705ac0a1816e854308240e5429d8bf6146437b428989ee327c1cf4283840a072a081c5750206134a038c07109a5061e28a85191e9103e60c380f8820717f42ba806d02050a0630684f484ff17f415086ca84e709cc152427585be056c139c6c5069d097e26981038206134208bc1170a261dca12dc29b05ea010a129c7530ca61a62127c3150e720d7c15442458a6a011a120c353011900260049106847b0a7444c41b7836e390411f8f64836317f4368414386ae06c2022c045028508d62ce84b7008d068e25681a2844b083c7e9823f1c9d083e11d82391cf1082e2578a1683df07fc14282f3055204b619783550085024630c802905b6181c048812d0c09014e0008007086a014c21b40fb89d203ea069c4b501a5076681282091f7507460d3811e8387377c2c68ddc83830fec02341bf88f6011a0decef7047e38aa0dcc2391ccd06de11c823b1c8d06ce2d186d083470a24061419f802e13ac02c41338c4a04cc4be85bf008d05962df859509ba02f40238053170d045e3b98519007a059426940818c2e00ac54881170a2e02041a185bf02da25f42b18046833b170c2e484d2833712bc20283b4830317141da84af021105b6267849f09a505662748058812b005404a41558cae0aba02cc059099d052625884bd03e100260048818825f002440e412d80121da202cc00900b1042600485ea820b002444d410380120c8a07dc009102d03de004832081e3002442240e980121a7a072c0090d5502fe00486bc817b002423e40b780120c9205ac0090695027e004899a813300244c340958012094a048c0090ed502360048330810b00241274037801200da041c00901310206004809480eb0024048405580120152039c0090eed014e0048052808f002402340438012010a038c0090bf60f742df897d099e0e6c18f406388aa018c033c0030869012e004804b00c610d421c83a310220f5202dc0090096018c5ca82c7000e016a031c3f308aa10d41da800717b1016e40884388097000c1d68434807b0b7c154403580d602da017c0090c42165427a851512fa201c1ee4009805e002403685ed006a17dc22f403b8ea6186c35040098bda00d42fb845f005e06f40df8009060605a2004c02f12f600ec01e803b0012018c017804b0a8e16d2025c6bb1186368201ec8c31b11002601781bd037e002201dc02f007603c4626403b8076314401a843b005e104c01e8069185a02f45ad8c488013012c004403d806a10ec01781bd037e00f2025c54502d500ee01a843b005e06f40df897b189a00ec01ecb6302d500ee02d802f12f6313401a843b000e01a4616841b08321514232846b08da13446248c5b0746314a01ac05b006a00ec0388c2d009600f45fd80131795012e63f802f00c6012c2f985e5190e148c27f80670e02116a033c1bf1296320c033809f083601d4039896280e300ec01a806300e23124046808118a213fc041880f189902066248be7005e016c03185e5038606f40df85f7038225ec4d48497189a30c423580bf0a8a05b420c8303046208bc040885110d60214097832909461fe2046c03b00e231245f38035005e051c02d80630bca070c0de81b3037e17dc0e0808d12f626a44a58497189a30c42358a1b13b602fc43f894105020ca42c28183011e23ec3b6825b025a0daa046c03b00e2312401a8063009617cc2f281bd0bee314429184ff0106125c626846b1441020e017870111a501c601d8035005e012c2f985e506f60e14038897b011a148c2a2824b010502160318105077d020e0048063046a027c0418981010901c603185e5038606cc0df85f7070a0dcc4a58497046a01c4455819f033a2614041826d0cd602d4081809f01d2227442f8897093a164437386ed114e03943b0853115f21d42074c09f046a018c05a8103038606cc0df80e910d222fc19481ef0dce1bb444688d111aa0bb413f876122bd03a60e181bf00ee0b74431409f80c608d405a8105038606fc451403b806a00bc0de81bf077600242a2816d0606023404f803b017a08c41dd80090a8a02344a5823500c617942fb82510102021c45580b5093204140de81bf005e0eec004854502da0c0c0e0805b03861f9c031822f047203a44c5838b1a1903a61dd800900b60e040e181bf06f60e141b98553083201dc43783c903020f2c88b40bd837a06fc01783bb001215140b68303189a154c62f823104ba0f2c62d403b813e0eec0048545037a06fc017816d0606070402d81c30fce018c01d8c5117ee26a4618816b0256001c118825104ba095c62d8c410c3a14b40fd82c30402156c085403b813e0eec0048545037a06fc017805b006a00ec0b58003179502d60e181c10ebe042407d403b877600242a2808d129608d40de81bf005e05b418181c100b6070c3f380630bca17dc60c80b3041601c4118849904a2095c30e8d2d005a07ec100803b007e04ac1ef82231955027e1dd80090a8a02340e0805b03861f9c01a8c2d17f6019c01e8c86811b02d40174067837a06fc017854502da320c2a98317192d00f602d8063038607044d4894b18c604ac0ac4035837a06fc017806902d600d401e8915006a151401e805b1352019c00d8303011a))) (q (q (ReplayFast.packedGroup 6 0xfdc25a46ef953617b2370c2bd0bd91b4e3a286d28c7b1aec73a41c78476071a099c02d02650a7609086c30539026e12684cb104e026c49b429d85be0a721e4c4f7079105be0b7863c8dbb130c0bf46d989aa05fa33ec4e5008d05be0b78e790cb619f41f68e848cfb196c2e9c3e5073e130c195416f8ba6196c0b782ab0d0e399c10289c280e3008403842d38a620b4a0b7c5d30cb61a1c1418e6681e3133c26986150726181c1218331026a1c1c26f867d01e210243234045857e0112077c003062e2b64380857901de05ba317c6bb1d1903ce26882a9054e05bc079862e8d9b040c2f946cba222151406246bf840629e235ec30b21ad01c628a80708d6f080c34bc69f0395196e32d81530d2d1ad612b86ab83da0b0c46782a88d5308e45c646a7840642ca34fd0e303d51a5e3038e888ca3135c328412d804a04b21dbc2bf076e22f427682a5054e123437386d48d2b008c05742e785f60b9c0a2468d8e5a24da32fc43b0cbd1a2629a8522821f0fac2fa4087821e0f1c04381ec8d0f17ec33045db888a176a169cb4f05a60a92167c2b700860acc16782a489131224023467389be1414266466f8d763fba2f5c65715fd15a61038a7887eb0fd43544549892215221bac3750d4e0f620a4c5eb096a05240248569008d19a6307904b04763f2a25fc669097e3af2334c25704ba40022bdc55f008d0d7e1ce84d507be15ea09ac70706621bdc1af81348a1314241ea46638c42198601684bd94960b740f740978d5e025a120c007024904ce2ca87670265023604682a6815b005430582bb20e602b4152824103c1103638386070c2a013432684bd08190d36330834d07b119860af8b988cbb110c2fc42d78bfa264a0fbc2d703ed18de30387908b93172415245918c1216420ecc1c503b10bb630d82ec8bef181c3c3404589e60112099c02d02650d2e189881e84c7187c13143258c0e0d2a015c02b0649082e2cb820a812b0b0404a45f387221ef229cc2bf0a7117be30c883e8bdb181c3b1424185ea090225ac4910969123619a848c846b14ec11a45eb8c421c5a200c02108010cee38386070da20cec3b145e58dee171c37945d98a7614541fd833101e2134a2e4c01d0046133c289882a8b870e3452e45bf876a185420b80510e0e17843e5891a807300e41e244a78df21bcc25384750b92043629b80468073043401c81ea8b6f1aec7de45a98d763bea2d3c4450ce5167e25d845e8b232e2420386bf0c99145e28b82390476389a2a1c5c50b8e1a82259c4b30d4112fe12c8ed488ff14d425f804686cb029c249847e835f0d942a186e1035d06f60de8239047638c22c6c07509a511fe23f80468b1711ac2ae403786aa00da2c2c6dd0e6515f624d8e01040a37b22bdc7c90cc601422bbc6211081156e16f8519026d14fe52582dd0c4607ba09bc2a509a6133c36381368a7b1d4c49b435180560e3c16f803d0c420d4430242e185c20b4e16980428a630ad415c8042860f15dc6788ad9062e1b3418387348a570f9c144c2890789147632b85730861145e70f823f1d6d14363908b748903120423b80470a7a05aa27ec06b004e02d227dc021167113d61f381f489d70ad441844dd858242fa25ac02718a5121e2f08655090d07ee016862503f50d860538361015112be00181598c1a0562256c07d074205cc4b3421f91ae087a254c431086a01b42bf41fd800607f2251cfc309431aec7e5449f871a0e3c1f483eb1f7d121e243867e893737747e282071f5d12667d78fb707ca3ec20ecc49903b237e224cc203040a386224bce5b0d76394a24ace8104763942246c7270d2d03be19c80ee88fb14d425b85110f92168c02340e9803203a223dc02905b610e223ac5e10bde148a0d8c7230361116e22a804684e709cc881442b885641ca0aac62102a904de15486f70dea186c09b444b8002000c2df85c3015d087638385fd0c020144326829b04390e1e0158386887307bc15242f38ad617842ee84d30b8a1f8a031c47700c50a1637b86f306b21e4a096c28503fe0bcc09644378c12067a15bc2b7169d10be03580b688570aec046c08d0549108e16e9188883f108c0b84417a286014425c809e881717ec37b86c505490fb61f2828906550f7630684e90762269c8a143c187ce0f0420e84f707af15143a443d18a6a133a1e5c8c703950f262d486f6837f12340df43ad803200221d4c2bf02b50e9630a86070f510e8e15f82a48523194c0f886a105220d6a1c5c2bf07130a9c18190dc870f14843f04267804a099a1c2c2bb069104c616e813085970b2c08f850d02890e0e13b862b05950e061c988ac86f711bc247408b8166022a1b9c00106d7188428a84d3099e0d4e1ee897d0b7e16543b3804686a318841ee86f90b960d6434487c6869f45440eb86b4869b1714084419b8c12004c1848b890f1e0664299859d0b8a066c023416587ee185c304851507b60f54000899902ca134a1a5c7070ec6167c3694343871e21e2046c35303c2077c17a808c866318543a643298c420c72192c51d09020f5a191c3df22f10bde0a0853f05ee22a2129c61b04a50c06227823f0cd1088e00c8611156e07741558201102a45e426a896e82d71344267855f0a0a011a0aec57508aa115c03684eb09ba011c08a85c912b904560b8816b066618da022c60d0dae1b641c680170446) (ReplayFast.packedGroup 6 0x110420c8f650cda17ec232846d08d23a7c7ae802707b20f7c2ea8e4088f317ec2fe82af1d3e012c7b3825d0cee0fac33b804b1ece05f46e48f650d4a189c2fd802106ea17f415781b7049209c4553426d88ca09b222dc4f709fe133c7b044579eb6004c27b866d17a510d6257800c87d705f40cb8dc886fb43f42694197803e14fa0bec17d1ec21aec7b4819705ba07bc17e8f1b1ece0df452f8ee086fb04ac1be80410a02080418f8f5c86fb0f7c1f48f5d0a5a0df43608f64832f05f47b086bb1ed23d640cb84f707d63c6c290843487d711e424f83eb0cda440c22b419782fa3d8435d8f6908b60f7c24f83e907d63d743368f5b0c420f543028197063a119421d84191ebd116e22d8f1b08f3081c8bc8ee1074611de1618a6088b705f47b086bb1ed20b7c87c84578ad23d9a21acb5f1eb905f621a8f5d02fa114e27b8b5e886b14540bec4cf09aa2ee40bf8f5a80bf05f402f418b8b4a062a218c4cb095504362de810c848b16f412240bd8a0602f2213c6bb1bb1053603e814d08350f4623583be83df0b74311802903de0d221c3c6bb1c090d761f9847700c60d741c3416b82d615ac2684179866a05e21c3c5fd07690d9e23c848886bb000400184350c020f621adc53b07a1065e2fe8601032e0f6a115c023045506b61ae81ac85171884240854c8413082474282391fc9082611f823b1ca5071e1498afa832f00041da413388ae116a033c3b1077212c4033412388361314848411396c602ea07bc197094d030631284cf0266134a04cc6230176145409984ce810b01b42ba80f680970e1c025405b8caa090a029c57d09361c341048ffc8097012c32a861d09061c04145805312ae001c3f0805b08620f6425b84630b46167432a839121d2090c33f86df0daa0aac35d8e750c7e3f2a02dc48312ae001c3f0861d07b21954089843080a7012c26087010246120c32a809900c6183454580530b7a042404284a880a7048c54584830c3a195427e87e107aa016c0298571038d0266145804b0e02120c30e865509fa0e44060843b0132008435d86051cea3b5c7028669160903062a2828b0096130438084830c3a195427e8391086a001c03687e10b7a15fc12185e90b2a166433f86df232e030414bc6bb1f09016e241861d0caa1f841ad800700b610d415d8457038d030635d8e751e1a1aec0ba8ed701823d1a0e3c4830c3a19540e3428b85160a5c036848312ae159c32a843508760e5402583a109ae187432a848308c612e434d8251045a08c488781bc852f0e5402584c10e02120c30e865506b6114c00383d907be0a5c1b38e490baa3eaa1b3c6bb00950d6e02584c10e02120c30e86550fc20f54003877f12ae10d42cb8462852f012c26087010246120c30e865509fa0a5c21a8431000e0f643f083df0b7a15fc32a84310a8a13dc35d85950b36132426b83670bd2151432a8391048619fc376835b21ca435a1b3d1bf1d310a5e241861d08760a5c2cb8957000e06ec1ec435b9eaa175471f42978096130438084830c3a0a5c2ef857f12ae001c1ec85350fc10a5e1ca804b09821c04241829712ae15fc2f08462852f0e54241861d0caa001c1ec87e1096e1c5a05ac30b0aad012e0258483016a255c32a84310c3a001c14b83d88517187432a839121d10396145839c817f0aa419782a4816b02fc07280b50e0201b400387e10b7a15fc2f484830c3a195433f86ed054a0aa415c853c85173f942278e52816b02d405fc65514c502d62418655017e039430e84fd072202d480d8edb0516418a15dc5c1090d0a2e12b871d0c86181205ac6550c3a120c07280bf016a008427e8391051636f46f98257223643a46f1428b8096120c32a8435087617e2136c68f161e18ca025c0e5009508d62b5857a80970e1c2418655046a1c0421a806d00963d4c7a88e3903aa3c8211ac04b0906187432a82350fc20f548b88007096e3d0c4ab805b010a170433f42358096048c241861d0caa0e1c7a1806300b6044c33f85c70c1a0422025c04b01cb120c32a80e5086a001c14540e58906187428a87e107aa001c25b89570ad608d40b5404b8e02120c30e804b0c7203944ab800700da0f643f081131efa410c73781d58616230a089c61d00b602142e3848681cb18e4241861d0caa165c089857101ca071e03180850a12011a072c1130ae2120c31c809900420394213865509fa0e447678ffb21ba0c0c6ff81010c3a18141538367055605a40e3817305761b6c78541ab8972118a089c4830c720264010859701ca109c08087010c3a195427e8453035615fc2ef85c10d42044c24386af00b63df48218ecf03220404136835b06de0d54185910503a918e638084830caa13f421a843100da151431c8f7d1d9e1af48214639890619542188701086a001c3f085bd00da048c306882480971c04241865509fa41a476e804b086a10c403685450d7a3e7a025c4830caa40fc031861d00b619fc02583d90fc2171c042404ba07e016c241865500c6187433f8123000e255c02585c1010a18e48a1470189061c04241861d0caa0e441ec81d70ba2181238bc04708c616f4218470d8406126a319c2070c65071e7fd8dff1f8640fc10181c68e0319541c88007086a075c17646ff845a1bf611f823b1c99048e00180010169016e24183f70c12016c0918b9480b71954241805a8deb)) (q (ReplayFast.packedGroup 6 0x148416f840b06a10eae7d190910476135c773910f045d0c9e0fd825b010e0eac3038707064e1d4c17786f309ee0b0c1a180a71f190c9e1a18607064d0eae043838f03ae1e941a182d684b73d6c04381231ec907ee12d81fb06c63d821bbc47108823e7a1b1cf9d040a04747cf41fb84b6021c0fd83631efe08144f68e4286c7021c12d836306ee32d41c4c3ed1f190dde65a8fa286c7021c12d81fb06c6145426780bb0d9e1b0c378872d054d0d8e1c990f506c63dfc1a38f8286c7145408982d7080200844be858c83f73d6c7b183631eba0f940fd43638a2a133c26984d506a600840bf8dc882271104089425b810e096c7be83599ec20d0c7cf434d9f3e1e647d04343847611045e686ee866708ec5c643318a32033212dc0870726181c87a82f704b60c9c65a87991f050c9e7c68fa9064711a412c87a284b73d6c7b2825b1eb90bde30383930a4a1454198872909a50bd627483dd17720ec42de882e814718242748bb9222213dc2de858101460ec41ef83f7078a3d7210ec01304390b86352846904b219e216bcdd50d7e3ea216ac25908d241fc38d867a85a711045ad41238882048a150c415078d096e0eb8f67042311a41e940bd804e02f41ed41fb872607d403890f51ecd03fe15585b2810f03fc46e808682630494100832681ff3d7c5bc8f9681231c1c31182dd012204c42f284750d120b5c3e6409d8e0e1824311802d173a07ec402809d0a36084407f809f067507ee0168b9503f620cc32541b585aa0b4a07fc62305c2010c1b1852c81e314c4153408781e20eb4078860d01fe021c12d8f1f056a3e1c27f8bd104b6021c07880ff0c1a0a847b78f5f036a3e541028013071a450c1da84f109de1aec7cd91031f3242ec752801b0b3e017a15ac0130c4208761fc802104390a867b78f5f036a3e54102829b98260e8a12dcf6f1ebe06d47ca8205079506d630a80f10c120e3407f84070ede004c0438707082e014448d85e105360d3c15a40ff9ebe06d478f80ff1f2a373c043825b0a963e1a12dc087056a03c43068f6f12f20d1c7cc421d869a0f6a0fcc615071a1c1c121821d12360dbc17a82f90bca1bcc16b87f10a1a1d6207fc1b51e3e3dbc7af8dcf040603c407f8ee506461c1c3048615071a181410e891b06ee0bd42438920836b3d7c6e78f6f04060f2a0c5c9230c2a1c1c24340ff81e2005c30682bf221a13cc07f833303162a5a078cf6f01e2026c7bd8f5f036a3e1c04381f91dca0a8416c82df1e3e136c2938f950cea0f7c30a870700a2193414d825b0a622d3c15ac6bb1f350a8604381f91dca135c15282a90a1e3e5433a86150e0e1bdc37984f706b214c410d8bd10c9907e615f82d10746443416182d9217a3e5433a86150e0e0a843f8839f066a0f7c021821b0c9906d604384c1036a0b0c16c81f9056a42f47ca42b5880218843838607080618dc326821b0a6107e60108621057e42f47ca86750e0e0c242f687f1100a146c08241b5854a0aa415581b505063e520dac6210e0e181c0cc840306860b5c3268647050a086c3e840f19b9e021c7bd8f6f098203c415e8009025e441c00a82c31dca135c53082e51f2a3e1c1ff863681e3373c7b780f1058607e47b78dcf1ebe0a841728f87036a200a0bcc5ed02f21fc2150c08709aa135c2f682bf1dc906d6101808703960aac35d82a70fe21c947cd40f19b9e021c15283a3056a3b9426b82e502fe0e7c7c38f9507be087440140cd81e2134a043c0cd010e026e0088008810f3e4c04384cf09a6373c09b809b05863dbc0da81f994c23e520dacf93010e033426982bd054e12343f840cd819a3e4c04384cf09a613541fe8f8717723dec0da80f1872603c41218729066103367c98087099e134c04d8f5f1b9e03340fc8f1e81370b7404d82a883f3021c7c988bd07110336267815b05be172406641b58a1e3e52066c0ed0249021e04382dd220e033201bc1f9006e06d208dc0fb0a7d03367af82a50556021c0668f950542065c6e740cd9f26021c30c86070e0e046a043c0cd010e3e547b783ab05ee3d7a1d5cf6f010e3e5406690bc86cb03ec21a42f7801200445308dce83fb004c0ac40cd8586441c066411b8726122430240cd9ede021c7ca82c31ebe08142c982a4810f021c7b740a7878a23040f540878c2a13dc0438f5f07fa3e1c15e80090fba00646e78b3f1ef5021e7c985191e3e1c1c28885050c0e0e4c30284f707fa3e1c24084ed09ca0bdc02384890586046c1d580871b9e3a9420480cd0036032402881fd014e0d945d94489817e0aa4243c6f30e5624da240c7c909a21664391858088f30afc44143fd9f260ff413e8f7a87fb0ff47c984790c423e5426784d309aa0d4c010817f1b9d11e628a8f92817b02f41ec43fd9f260ff404c8f6e87fb3e4c23c8f5f0c2e14541fe44799f26020478f81e30a2a0c242678dcf09da0e221fec4cf09a604bc1a943899dca3dbc7c983ab0586133c152827f89aa2192038c6770cda01c47af847904fe3d72038c07107123d720bec17d1b910e2633b866d04ff3d942dd8e4080e312047b386770c0e05f46e4802100e23d84381840107fa17a413f86bb1d3e15247b4427f89023d9c0388f610cee05f46e485ff0d763da40cb875304e63d6413f838880e319dc0be80711b91120e2b0888687fb008402381bf07fa314a240cf650cda) (q (ReplayFast.packedGroup 6 0x13dc16181290f4e3cca244c3771f9110b632b84470722036c0eb849a8297052c157844900d6111c32b80db085a12061bb8fec855f112424082af02aa111c24483771fa9122622384811f7e3f442238195093d0abe2238657055e1224253c0db1fa9127e2b48dde8903111c24081551f9d1206240844701b6055424f806b07223f541e7843b0bf2377c1e98b2b1ddd127e7e8804b1fd912062238657055e189c1c886b90a490abe30b82ae8893112422386b51d5a111c32b80f508e73ae428b90c4889b13fc3c64449888e1124729844709023aca224c14b091a111c20986b51d6a31bc6398e1f08e20f94226844907860f1406d85b108e613e43e7449b92463f22246c48d088e1ad470f804b1d7209640d28eb6891b111c23344898cae012c3098b751f7d120612b81a51fc9119e35a8eae88b72de4709445784ea440a083c657020d111e0a983eb0cae0e4458f823b1d1208ec0b78524884f1a7c2d9441584a202a2208c4550b3a178a205c5732221102670a87991c25029e30d80a6878f129405c84f709aa0f1c1d0846508761472203c4d50bad0ffe155863e82970e440a543fd8c2e0e441b443eb840a1a5a1edc68d0d390f5e06d905687a7006c85b43cb840642ea1bcc7111dbd0dde1e782ed89160bb21b2c78906f10d8e2b980ba86b3188400f4297803e0a5c1b1861b06b10d8e30d8f66863f14c41514297810e007c14b831f05ae028c7b083630c463dc21b1c3471f390c7e14b801f063e0d941a3836286cb18847c543638c423d721a9c4f717710c7e31186211ed90b5e16b8297003e021c18f86230c360d4c1e983891ee90d661e58b1e86ab021c00f861b063e0a5c1a9c3891f490c7e16b8297003e188c310861b1eda3e2c1a38f8e85af0a5c00f8603010e3d8c3108f5d0c46186c7ac8f670ad211a46e490c31eb6004c1b242978c2a007a0c2c1852221028e234841d098e0f1a00fc2d7003e0a5c051831f010e0d4c16e86bb1f2213fc40783c71d5211a42f88fac86a71aec79342d78cc2028a0c2c54520f5007e043818505ae0a5c051831f05ba0bf4330835906a60d541b184ff06ee007c0ff82510e3a1f621bbd0811bad0d8e16e8f231b8a08ec1b1435586aa2de428083e91f450d8e00f8b1a86b31304304809116e90d565bc8f2286a72de47c6431f85ae0c7c5bc8f9e863f061408d80a2833f18340cf42d7830a028c16e835906c50a5e0f780a282ef1a1c0bb4185830a028c10ac2dd054a0aa415583030396080486f83cc830b06143ba80a305ba0bf425e82a91ece009418181671d3d06160c28f7d01463d8410a8f9d010e0a5c1bb8f88852f3d8416b8f9e842b021c16e82151ba20a5c7c483e716863e7a14bc2dd063e14b4100825103962da41184185830a0a5c051822785ba14fc12682a9003e0c641b7837106aa089c1e64297830a028c16e824d055224dc3c04211852e0f1a0c2c0a3030a0b7417e853f05523e0c012830302ce3a8a0c2c0a3010e084428a873f06a606121c4c46921020a5e5e3841c8423021c16e82fd0a7e0f6c1548297004a0c0c10881671d4d0d8e1f58f6285df15842734263837e098a16bc02d088d0a5e65a8fa88147028c7ac8b791ee506de26786c305dd05f665a8f72814f1d4c32981eb03d20b0c12890f90c561a82051c17d036e029c0518087052e0f5c3ba86bb0d923eaa14bcb9f052e0f4c16b42e18c1a13cc15f8bdd22190b5e7ae8f6505c23d9a14bcf63052e3e8a0bec1b702fa0876306821c82fb029c05181b702fa0e2416b842705ae0d8a1c4cdd307120f5e35d8fa687132e7c35f8fa486c71aec5a08faa85af2e7c36482d6864f1a9448542978f323e920bec17d1ec506c62f385df0b0219ca06cc6730e1206c2053c0a3036e029c14b838d0c1a18141b1860d02b203648888bb900260bd42888505081e17a42c04297836e028c053860d04fa08747ce8dd116823e7a053cf611ec6156c78d827d1eba0e542748bb908ae116c5af8dc88147021c0db80a3052e0d340c587750e0e182435d8f911e4e3eac27f80a6852f0a5c304838d22061c1c1a6818b064e0e2419184ff1f52029e053823b0fd21c721c4cf8f0f323e3214bc609071a440c7b38609069a0a5a051c1b7071a182430280a307120f5c7cf43dd850a0aa21ebc23b039a2e341558dd103921fc410085908317056c01e82df065e062a1c4c4e922222ee42de8480869b066c0b2c3f703f1028e0b280a31ec10596304838d010e440c0b2829b06990d6615480bf03150c9e78e83231e490a6e304838d01b214920b2c609071a440c7b08f6702ca0a5e1918f5c836f06dc193829706b20c9c0db80870eea1aec7d3820507123e441f2839f09ae0a6c77443899f4e3eac22085f909f637621acc1b7064e0a5c0db83270eea021c35d83431f550a8626b83a1098e0a82193c359064e3d6a1acc08706b20e247ce8f9f08820f5c2388f8887af11045f184fb1ba10e261ac81b7071232d404343899f46096c1c44359810e0d641eb8087196a2c7c11c8e4687b732d47c643d7810e32d47b243ab807a0b7c142435388ca0f7c1eb841c84b7145426984cf02da41e41a985771a361784010841083f7145409a84d2836f07ec0db825a864f2de47c0425b9f022de412d41b7864e07ec12d8087036e0eaa1e9d11b163e09641e5c23b1f5106de0db846686a3) (ReplayFast.packedGroup 6 0x5262b1814909a104162cc810509a10a86117823b047205ba143c0470ac613340a4c5a1028503fe2b1888680930c2c214403b8076036c0778049052e46241618069050e020c07f814914c237a20a4c38f02c20f4c72c8fc90ca23be207fc31714de12d429a814880930a1c041855108ca1aac12880491cb21a2c7f840498ca6187487b403b850e00ec06d808301de03fc150829723120c5c1618b851d7201240f642a181061a0c2a88eb908ca194c16440ff8106119a01dc0db00760a1c15083390ba603bc07f80831f92194c20e84650593186c3a982c90d550ce6077828701fe020c1c68237052e0bc422b803d1cb20c0c044c089045d0a86077828701fe020c7ea8e4f089220247df4147852e0bc42208fd280770a1c06d808300763cb471a838107ca110c1cc403b810600ec26d81471c9d00ee04180ef0076000c034829705e210ec15084ff0a02142c1ef84d5076639343458fc680771aac128808306723efc7e489770ca6119401d438181063ccc1d78f2a8673020c0b083af09363f52143c0830482020c143838f22061874322864917c6110427d8de2850f020c1438fcf1f860f94191c39d08823f92143c083075e090606d8fe68253081c1f48a6116be010414382c309ee04a4120909c85d3096424042a19c9e1a2c7e9429b82de0ad2041c3eb0106054c5bc8e88846f01a401185c3053506f627b882c830701a40b040ff8a8a155414b831710e5038630a83228107020c18380e105da020c03481610c120e3445680ff16f2036c70e414b87ce0f1426182e4828f110c1d084c5101103860418ad9057e051c041838101c2052c19c830882972c7c0de84d705420ba2070c08315b20afc1c0815301c2051e0418ad9055608240e640e18612020c56c82ab028e0ffc26b81cd074208dc21f843d073e0384071852f03061c640a543ff81062b6415581bd03990e060418b3b01de020c19c8e2f1cda39fc56c82ab03960804278433987fe2b6214dc31715b201a40d387b1067245f2041c083053610d2041c08302a60c265bc8e708107020c1848435196a0e2410d816f07023a3a184c0ef03e32de40a98e8081a31adc22d40bd81b6419a041c2ed0952034430b8483010602f2068c4a9061207c4068840908b32de481f440985da0e3c06881d70c2e009c20485b308b20aac674906689530c240f884a909e60e4c0eb84b1196a416a258ccb50d7e3822254c0d1072d0c260f880d105da0c242588199080611942598617095112ce7378419088a40fa258c30901a240bc1c980db03ae40ca184c2ed0612185c20184350953120c05e443581a20f5e1048b1e861307c40688309072e0e0465a821b02dd0e5e5bc905486130f5c10d80db1cf5086e221880919620e820f8c0ef05da086c25481f109c9086e06880ef05da086c3a584b3209d086e07784e482c30e340b0418b84ca1732068c0ef052e03440c584cb0612086a0f8c979092212d431d81f08613155415b841d08ca0b44497843484372de4178843b01b612c20c5c0ef052e0bb40c5821b06121554404862716f2196c4bc8e78861303bc14b82ed0316155440482cf96f2036c747421b8aaa0e5a0c5c21b0d6e1a5c5bc82011c1a006c0c58f4f0972140210dc4e50ca62de440190508317003c09c8783059e086c063805c81a303bc14b830909ce140c06d8b7905e210ec0c584b10ca603442648f44896341243b786b71c39062e0c584b12091140e27380ef052e155418482ed0a06194c068841d16f2119481881f112f218ec25a450389f2009c281880d1729140e06d84fd96f2412227cc0db16f2416a279cb79206112c630982df0961139e18480ef09972de426584e596f2036c83044cb8ca6034481c430981de0a5c2738555072e03bc14b84e70aaa0bb418484cb09ae139401386170e1d13961d386b71c11132e2658617004e189c06d845909ca3c5a184c0ef052e139c2aa880909e6135c1d38e79061213dc28544f3837a2c7a273c0ef0d2e080427384f189ae12e41cf44e782a638ba254ce0709522e321cbc2e905e20e5c3ed44e58cb625e2265cdc3171a08ec78744c98a02029c25ec20109730f7c3f7404984a2194c30d8753153a0122259c39303ad122630a848889631d4c3c044a98476414224fc3df03f106fe0df8576836f25e428a81b6811f11b404742538ca61d4c30d84b304a5111e1c98242886b111c021440188d60842017c021072600bc0098434805f008405d8515080200bc267448d8a2a22f2170c53905c20e8c3728afe89131c1c8504449871a115a223c6af03e1053e30e8afe811f095c20e808f029e08c2216c60907611046261839e87df183415a43c7925a00f2176c6b50a2e2c7a0b8c5af0e22417a0a5c5b305060fba077c14b085e052c0b8848d0ae6134c07784d082e3123422381710d6a3ab20b8c3c70295046605983e9040e00fa077c4f70822206c28e40a181420462026c2010d460132050c5790b6a01ac1c880ef062e02848b740ff81fe2b6208cc5b500da15e432b8119062e05c42e5873882e3462418b8b4702e1023e12b808e823301b42bc839101de462418b800d023205c2157c46f0785052e22382af0892052c7e1865701b63f9c1e780d105d90abe22482af029610b2240c6ff1f8d10b6216844701b61204244819506ee126e6f4820707d22d7c53080410a02))))) (q (q (q (ReplayFast.packedGroup 6 0x1c435a83ed01de0e447e58ead061601ac01a83d31c9a15148648eec80e301c42f94119819e03940df8de30c3619541f48118837f1ad40f38035091606fc1f48a6105860aa4530868f0c660b0c12886a3017e0f6a0f3c3ed1d59046613683c281cb195406b80cf1f860f9432a80d701c9033e32a80f4801b033c08c80cf01de00343ae80db019d069e0ad82df0046069c41182bf0595078635d8fd6838303bc0c341b78d763aea0c3c6bb1bd50036067800d0233036c7ef400d801a033c12084a70aea134c27b811902ba061c35a8eb4830f1ad41958eac82bb15d4888411983c204642ba84d309ee036c1958fc8823315d426884d30a6601b4271815d036d0036067800d1fb23f347ed811902d70fb47e041199fbe3f6c0fe81871bc10036067800d1eba3f5407783451fad019e274860d00ce05aa006c0cf001a3f9c7b0803f81de0d147f4400d819e0e440f381c1007e036c75c8fed1cb212bc0068013023237a201fc1c103ce01ac0ca80db1fda37a41f48207078600fc0f48465016210520f3c0fb038307040f0c0db1fd9070606d83ed1f9106fe6ee81c30511061e10383e9078607a43388632819f3ecc7dd80cf01423ef40c381b58d763ed20c3c06d07223edc7d8857509a2134c27b85330b563aac0c3800d036a269c27181b786ce10ca0dacfb109320f120c3c01b16be376a067c0cf1eb23eec7d881871f6a06d47da806b036e06546ed41b79f6e15742328fb90d4a0fa45af850109ee1aec79486311f7a1bec1628784836b3edc7d884991f5e0e4403585011e52056c15581b51bb60f4c7758e4b09ae43020dac6dd0789061e7db8fb1030e06546ed81a187d20d4c1e241879f6205c624c82891f5d033e7dd8fb11d5611bc7db825d228e3ee2010c01307f2008444484ef00be12ec067837f0532306c0d041378c3a0872069cc230f41001e003802706d502ee0ba86da814b156418590c88133118c06483608103034c05240498466088a017c38f0fe9001e1be827d000e00bc0248ead0a2a0dac09b81b5099d012604081e3000e012c138802f009214541b580bb026e133c010855f09aa0884230828b0aee0f7c28b8249073e12fc51e4081805e001c28a809906d604dc2678ebd00423b1426a817f1b6d00be00381e1000e020401781710096036c3cb8f6682e3001c01780ef0102012c06d8ff4805f02040038363013200bc7d74081800e020409bc3fd0c2e145405d84cf0abe0a2c2bb8d1b03cd02060408049005e001a088c30b02cd00be31085150176157c145802e81af15d4036825e810302640248007009612fc04087ab06d602ec01085751b961a9c7b54081a0061c44823404986c6001e0038081009206dc06b8fc11fb614541b584cf004213540bf8de08093001c0888ecd0092035c0038ed90a2a0dac267802109aa05fc6dd4049800e04440b680490101044600380810222026406b813702e2404c28a836b099e008426a817f1be104de7fc8711206d0446024808301832de480a404992f200b41cd861d009210e2040c117000e020418380c11f8214541b584cf004213546f0817f03823f6a060c081060e001c0608ecd0a2a0dac267802109aa36ec0e0817f1db1030600380c106d6008470780990d4e405a060c0db000e02041838099046a14541b580211be2070426784d502fe404a040c00705ae02047ef8eb11e5e03047d98515022204da060c62501810206003809902da096c31082d70776098c0c381bf0101098e13185150101098e04190170a2a00bc232848e84b740ec11acff906d60f2c0108dfc83cf0fec11a41e18aea02ea0dfcf2f01063cea0b6cec105da3ac2003c37d000d04be00c8158811f077c49d81e08067077c19e81e0800f001c0978083006605b4239403382da001c0978033037e04bc1838413000e023c16b41bf8106156c79940338826001c097830705ae05b40418191037e145409b836b058600840858de904ae00cc0f341bf88da1cc20b6c1b7025f04bc1b9816d037e056475641bf825e035c28a84cf02da0dac0dac0211b6a1b6475a416d81ae1454097836b00420e145dc8ed11b722d04769412f8d6a001a06bc515099e02ec2ca8515026a176426f81be810305b401740078132001a024c1b50906098a003c007022e035c05d8545036e09f40408cb500923cfa089c6ed0e7101260be811305ed00be267871f07a9001e08b80490826001c310827d04b5001e3108049091a0e1428a836b017600bc26780070a8a15bc20e84650aee346c1ef828707e63cdc77e8ded22f204bc02943858a2a02ec267854509aa107423288910aed01261be80488703135427b887086fb0dcc004434d88861f52060c02d018210e427b87be85ef40a43a08ec68093189c17b80488517012c14541358c2a04d2148c753052105262ee814885eb183417a41af8dbe06ba0fbc38503ed04162ee810481b3137c06c409d813a0d32033c45500cd0d762ca843080e3183c0384355872643d219cc62107e90b2622a835c838b188c4424083838a020a148c61b052106be2e781ae858f181c2df41fb8c12105a0e0c61703f5020680084211d79012613e809900923ff465a90228093104c0408617013207041aa8515099e05b426a82c707aa224479b900300923af20e0c1c108ca14541be41c18a2a185c26784d307aa14ec2b785630381) (ReplayFast.packedGroup 6 0x3c6c0888e9a824f3da475d837b1e690496036857509a613dc083811f82ce0c0c20f82a8820f05ac1e240f781c200fc034842f020e047c0cb80f6823f00fc070823701b614ac6ed410780d60eec2ba84d109a614cc08f82f3032e041c006411f8aea134c27b84d10a660eec1a083c507ce070c083c575010a040c03580ff0e0e0d9c0238433096e1f4a076ca9309a500a623d802905b60d24042851313620b3408f850701da051405c82db06920aa405f82b303ee0c62070c03f00d203147e08f2b020e3ab411b80e0820f11bc2478f5b00da15d40b3830301e503162ad803f80d200fc7e48fe7018a048c7f840c5807e3f7c0348fc91fce031479984db1fda181c35d81071fe9031601f8069018a3f9c7e4815b057e3be45988ff0818b00fc7f38fdf03de3eec077875c807f00fc13680c5007e0494234819704c504961dd8197001a1aec31380db0c2a3ecc39d831d1f79038606d8fae818b03140f78234818b028c0da83bb03de003430a839106d206f201fc069007e3f247f3814b1bd100fe034803f018a038423484f51bc625dc6e340e188d23f0c4bb8f2a818b031401f84f50146378a062c03f082601a47e1825b00d200fc7e183bd1f96154c83d403f80d203140708125007e3f646f085871e5d00fe0938de31ec20f9c1578eb3046e00fc7da41278262049c0d6850106f605ae1f38db4824f049c6e44131846e05c41f3850104bd049e1f385011e3504967e08fc3024a3ebc07784a0824b3f0c11b81a081c3031403480e11f8237841f382af078a3ac427b8023026205aa070c0e1024a07a4092812703de05c60e08dda824f0f9c0f783c308de036c7554125894603bc0b840e181c237240f78ddb01de09643d58dea81c303841c8806b00460eec1f381ef001a0f1427b815b05be185437c8127024a1bdc0d782e682630b8c09881c481c33d6c070817183de3eba070c0ef068a3f2a062c069018a3f047ec8de107ce0abc75881a702e1031603480c501c207b40d081e7035907b67e181e99bc601c475941e78b0e16b46da41ad9b8e01c474d41a19d5a16b479540e181420eec07082371f6a00340c3c2590c2a07b416181e681c3028407081870b0e0284094c6bb1e69038605084a0818b02841dd81ef037a0032038c3e7055d01a603481fd00d203840388fdf1bd207a409481a11f763ccc1378545018a10743558eb908ca09440ac80030002112c0d680ae83433ccc1378545018a08dc75c41299fbe37a416b81a11f760e3435586b51d7204a472c8fed086e3be40ba821108ca12bc01182510d2a02a40c780b102a208a403c41a188f618640d08fec83d301a40708de904563ccc08d8fbb00d2038418381e901c201c43498fed0cb2248a137c4d109a643ac26a84f710e23be211bc0250a7d08ae2ad806883d3067c77c406981c23f9c0388fdf00d207a47b386831d7208dc1158fba846f07a47b386831d72006c29f422b9fce0bc421d876f1fda1aec01d8ff483d3060c75c86bb1fea46241618197170a3eea034c0e100e23f7c6f480691ece07a479984ff05e214042858b5f08760f7c26a842d1fd907a601e83031cb202262aa808905e101a60708de900d23ccc0f48fbb09fe00e416186bb23123fd20f4c6bb08463fd2034c0e100e23f7c0f48fbb1bd239640348eb908d6095c327406981c201c47ef82371fea154c034841c83d32c043ae406981c201c47ef846508d63ae4034802304ee08ac2e18251051e08c4137830306da1ec2070c0e1030a01c40b5811b01c307a407080a304db065c11ac0db1f6903860f4826d1bc608d47da85691fc6182407042359bc611a42ae83c308323f8c1ef843b0c1208d41da426d814607a2131c97704bf036c794425b8f760a5a11ac0010a7d07a60388fd903d2088e0cb816a83d301c46f081e90445089e30a81e684473cbc0b58223008a3bc2111c4ff16aa25dc5af82c308de3f6c15282a91d62186409641e980e206d60f7816b81b63eca067c8c31cb101c61dd816b019e01c4048c6090122248a067c16b08260eec006860903d2185418e8223022a033c12c81b4819f1aec06741e982d602840f482238eba3f9a0f4c11501b606d20f3c2a9037f1c1c14241bd8c2a1c1c1d5416b823601c4304815d0c2a0c740b58ff11ece39640ea8ff482d71854304831d01ef03dc0b580db1f7208fc0b18fbc82d7036c725411984b2069208ac0db1f7903de06d8f5880e30eec209800d008a01c4072c6230bd6089a067c7ab1ec101c608d80a100da07bc311853f05ba292c000802507ba03dc36383e30c1a0ee42128114801b00340388fcd1f6203bc7eb80cf0d763f3a067cfb1019e3efc0778fd70caa035c7ae830b076e393c7e98eef089e0e8465890c880e300340388fdb01ca3f6408c8fc10c361aec7f0875302d505c62808f2e82d7136c79781bd065504667ec86bb02310396072816b1fb503960728fda82330ebc7f040e583fa2ee42298de080e3039403883910d763ef42f980a104ea09cc1bb8f591e520b0c2268eaa81cb01c4077865507221aec7f780f51fe63f2c35a8ebb00d6039477d83d3074611dc6f540e589ae175c72d407180e23f8c7db80ef1fde195406b8f63076e3bd435a8eb5006a151418590c91ca901c60388fb5019e05c2038c0e5019e046403880ef01ca186c35a8eb3006a0f3c15d845080e3)) (q (ReplayFast.packedGroup 6 0x1104178829681f300b435a85b680ef019c016807701c31ad47da407782ee038401f8077077600b47d9839103ae0032070c077005a16da049c189001901de0bb803f077600b403b8257001a1d4c2444077807e0eec016800d0c0e17cc3ad4067805a019c003809280cf00fc070865500ce01da070c6b5005a01dc3658fb2817f0d040a140b589c203e203bc007005a01dc01f811107163ec203bc00700ee00b404940918726194c30d857306ca02e203bc02d0d6a01dc003800d0c4e3ecc39d85f280ef1ad47d782d31f7101a632a8112805b00b410a80771d66198c757803f05fa06da016c2dd0cc60854016803f021e0aa2016c21500ee0bf433180e1005a01dc10a806902d600b2034c2fd03de01a40cb8663012202d47ec8de10a963f6a05ac46b12ee3f8c2ae8de280ef046c016c0b5042a00b47598ead000e3abc0cb814a805b02d410a8077005a3f0c0038fbe80c73cc40038f2c805b01dc05a8215005a018c0038a5f0221018e3318fce805b01dc05a82150a7e00b47e7853f005a040c031407783de02d410a803f00ee3cc479581970206371c797846b078101de10a803f05fa0b7405a80771f863f2c154810306063f0405f84291eb502fe0cb803f02060b74154803f05ba188c0b281a880ef02d410a807708d602fc0a88197035905462098623003e00fc17e81ae817f085405a807708d6065c0d682dd055201dc235803f0c46430c0b28fe280ef00fc1dd81b500ee040c05f4077836a00fc17e8fe1010e0c2c0c881971bc2058c0a8858f00ee12520dac03f032e06d43668de307ce065c6f182dd05520c0c1188251079a08042fa8e52836b3f640cb852b1bc102d610a80b51d5a14fc0cb802d1b6a3abc17284d714be3a5205ac0b5007e0b7429f82a9005a043e18181671fa902d617e84a1021e02d426083bb017e136c0da40bf85ba02fc15482fd03de188c49b83190de6209c1b7837104d214dc1e68523043e1714320869c836b0b741548303017e0a9417e8313046209441e682f9008617bc33741658bde0592087c2fd03de04a205ac1b5016a198c7df40b585fa0b7429f8197054a0aa405f802d1bbe0c0c7eb80b51eba08c41898251079a080417c80430bde3f440878e4e836b07bc3318f2c82cb0c0c18783130462010c128821282070b74154824d1496040c0b2853d0d8a41d20d7c46b13560b4c83441ad88320f042208de683533f146ee858b1f81068622287d482ef11ac20e84c7101d0146356805082e31c1c368833b1189040e081816482d718340b2c3910c3e1fb20b0c505081904c622184411cad049e0148ef8824b08940e6411f847208ec71d41158aea03b2089c393039d04460148fd48217187c1aa410780523f2207bc32f066a1fc2072c12b0215013e11c816280770d7409a40298cd600fc01d800700523ec40278466805319ac01f803b000e00a41838f5d046e3abc0728fcd03de1d0479640e5800e3bbc05c84d5020d00a601d80070cd600fc0278eaf0052024e35a8fb08053065c01d80070cd600fc0278fd71dde03dc003866b007e3abc6ef825d01263f3401487ab1eb9024e003866b007e10842a281ef1496134413f8f2c8053001c6ef85750052134c26883811e59018e7e6805f996a3f4a027c03b000e19ac01f823701ed00ee01d8063046900ee06d804f0cd6039401d866300bd00ee01d804f0cd6039404981111f5e03148488fb88223009c31082dd04ce23e40ff825104620c0c18f40938cc63eca01dc04f00c600ec06d805f9d563ecc7dc846d1546392a01dc66b01ca009c1a88621067200ec1fc801307b2017c0498160807719ac0728351009e018c0898027067204fc0b2862106ea044408a8259007639540d28fea822b3bac7dc8ddb1f6e3ca409586a50492392c11f8912822308847d98ef11e5e37847ed8fdd0256081c19340638cd60442027c66b022603941c78657014203bc0aa804f022a3aac7da8f5904e2031412e83510c420ca479481a90f2a06444f5846504621e2468d82810606159439b404f8cd6039408981550cae018c02780ef022a3aac138825d1f6e392c3358fb90d660924352823f154d045633580e50226195c0bb41138226044411a411382221aec08a41118cc6039601f80e501ef036c7d840e5807e03947e680f71f9e08dc75784230f5a3d72072c03f01ee03bc7d88fcf1dde03947df84d7020f07bc16e81971e5a0a944328dde81cb00fc07b865701de3ec44cf80a101c903de01f80e183c23f3a067c5552191031677584d71f5d021625e81ea80e32ee40fc8405048901a60948f30807f01a401f8071010a3f240678eb9018a10047ef40cf885e3f7c7e4821b1cb1031605c84d51cb2175c7f8408580e23fd40348fc91cb23fc4067823f089e20f2038c071071200fa038c0e1010a0314758807104463782062c0db046e3eca042c0e1007e03dc04286570ae602e425284d50226387c2eb8eb6810b03dc01f80e1018a041c0428127023e11bc088848f0d6a065c7ac4111824e044478d411f9d3e0d140cb8eaa810b01b408180850aea134c27b811f078a0f7c1f28eb50e0e17dc3eb4107818a03dc070803f02d6049432b8573094a13dc083811382ce0c0c08982a8824b04940938131029611bc12e848f1b92193c3fd416b824a02dc0938131029611bc247854f1b91052e2958db48263) (q (ReplayFast.packedGroup 6 0x1a243424039835207040f1839100c9008e0d48ddd1c9a07047df8fc100463cac01e83030112069c7ad4023835213fc01c82c30d760aa47e58303014e0794118401f871a003c00f8053032a18342f981a901de01ac011804109f206540d480ef00d6008c30685f301b5008e1c6815b05be00f401180cb057224dc18c878301ce0b9a00fc00f003e01d2020c397008a06a40f18b791c263d4478982030d2604ac020849f20c5007e04184eb0c1a011400f815b05be00f401180cb05720c0c49b831922921e0c1ab80e700e6051427b851f0026015c055846502be060404f83df077210ec1df88b90832414202bc0130192015c084401f803e02a61cb8b7901061aec82e401f810602a40c1801f017b2de435d81531d21007e04181a916f202f430d801f041208bc1859068815303ac05440db81ea020c06d876481eb06a40f1850101b60f7c0fc81d90d2d03ae075811f163d03ae0d4808303c613fc2808b7907be07e40de8b5f0d7641b2054c1a907ad01d6306838d03520114081910301ea13ac0f1807502b60b7c01e80230572032c14b810506321c1c3638783001a03ac00983b9087601140d482f10151032e0c181a680eb18341c681a9008a040c88180751f9e393c7e68fd30b4e3f5a03ac1a90c1a0e340228103220601d40188183052e02a435d8fe11df6396c0a78ff281533fa47ec819d1ca501d60d48045020604f403a81a90c1a0e3488181e30d7637ac79a810f0a02127c7f7407583520924306804503c63f946f18ef31fb2394c1048f31088a1a4c0958fe3121a07e4383840508be2a240d940658826024a029c045082606a40f1800d020618240c8400f876e13ac007807500d606a40778393016a014c17980990ab6050403280db209a3e0c0278e7280cb006c03580ff0aea05dc0798673061e0d9c02380430866032425b80a9051a019204cc06b05e6006c09d803509160f3c366829d0131014e065805301b6109c70140cb8726195409d861b09160f3c12181ab185645fc3ab80f106060a8205ac4130352078c006805b020501d6274860d035203bc5dc8195036d003e1c981a90196020c0d08fbf1f820c1c01f82972206053401f8653125e0c1c0e1800f05a20adc17780b5008601d413282528387393477685db1f8d05360d48ddd1c9a043c0a685888343020c0d48045075e040a065c0cb034206a406d84fd038300fc7df41a1819607f40d080db09d22ee402281a909ee04840818153008a2f0c7198e7b1c7a1a4c5aa8e8b0586089a0d0c60d01f613a45e5914318ca12dc0d8840f08fa2ee2065c1a10382032c0d48fc11f8e059472640cb8352054c06541c180262ee4274860d036f05c427b81b5060606dc45c81bd117208bc3cf820f16be3a220dece170c5236ba0dbc1a9036e36a44618de6836f06a40db88c31fa62d7c7f541b78352393c5af8e54836b0aa415386e70572231436840538352078c02941a18c3606a40ac80cb036a07cc00f81531f823f1c0d08fca836b06a42ad83b7019613ac0a081530369014e10080530fde0d6c20641b588ba09247768fc11e563f1c6ee812b0dfa111448640cb86123932015c2650d62032c14f402185921e3c5cd83f9032a00ac01040998abe02620d7c01907ee2f3c38281fa83470d7c1d0414f888a053a087c207021e07aa0a5c6530295053e11f8b610bb60694117825515ce199c03e807b065a068c18687b30ef1023615e860f169a053c41b405d8c16006c02e4005857a182c3f885ed064a1854002808d0e8a1e24392878b124212ac0218217106d023618a82d905450016002808c8357195401a83cf091609942cb81ab0d3506b6013916e80930124117419d861615640ea90c91e2506265aa84f70636106a03ac04700ea06742498755049e0624021414d888a08fc0a688c281c70f1427b8175099e134c26a854501c6296c86441518caa183c0a841a9a20e183c15e82c3054e07ac1818201045e08cc0ed41918caa32220c4c265047a02aa0bbc2d906260aa2015c02b013d0176008821900de1f7419b805d052a0bec26c416d83aa38da0b5c3f7058d05960008003034a1114551825107e22f8205bc003016d04d609a84d2827719540a840338c1e00ca05ac13b0bce02d202ec1dd066e0a5402e4151872643fa0a5c3930f6d00ce00a82c10066052a0a1c60f0285053e149865707221814125833f038e1614369414b89da13720a1c0150855044e30d89c10d3104461288382821f0b0c30d820707d20f245af40d3872a034a082c601090d040e01f811081f317a408240e19f6a01de11b802c80cf019c03b8eb3005a001c757803f0726038475880938caa024a070c0671d6e019c0708ead00ce01dc65a8eb281c3019c03b8eb309d213442a287131c3d01de01680671d5603e4756807701de05b40818067005a01dc0708eaf007e0e8c1d482910a8e3a6a07cc06701c23abc01f83af00ed0386033802d1d5601dc077816d01c23ab407c81039d2a2cc475b40f980ee019c0708ead005a3aac077816d221a0c5c75b83a71d3d038603b806705c200a40e98eb880ef06dc033c06700ee00b4070407780ee00b435a810301f2043c7d78fb100523eec0258fb31dd62cc47dc410f80523eec329814f1f61040e07c8077005a1ad47d881031f66012c7dd825d119e4432081c2e11f5e104c8868fb9062e) (ReplayFast.packedGroup 6 0x7e0038ebf00a636dc00f8e97117a13dc0218b5f1d89010e00f84791d2d007e02981171d3a36dc01e801f072a388402480670f3e1a0418184e9036a2ee200fc0531b6e001c75f8ebd07ce010c76081171d3a00f41c983ed1d8a45e402d801e8087015c0218ebc80af014c6db81171d3a001c75f803d1d96012403385411d8a05640018e210f3e02941818ea101e6052403840498c22006402480590606135443282a680a738840038ebf03fa3af40298ec507ca1754763405383fa3af47638e2106623a740298cb51d81014e763823f03fa3af4227803d1d9604040b18ea100da15d405f817300f901460048066807b00f4020c8dd005900f6028803d00823b040038ebf07263af4340818522063b22028c03d00823b04021ccb51d8d0106003803d1d7e0e4c32b80b7094a090c0ac84f71d8a0cac75e403d8352020c0334039800e042c829402985f60bfc0ef4023835203ba00dc0291f75003e1e98dfa8017006c007801b0016020c05e400b8016006c01180390016006c01e84850332054c02580071d0e0d1c741403d8016009c00d81530016001c00d80831cfe188459c8441008100e601c86bb0106054c35b8db28073001c06840238046006c005803d00720fbc04186bb1dae1ffc73a403d8016006c011803907de00f411c80830d7618a486290470e96413201ec03907de010a01cc039007a1aa401c8043810618f201ec083070d00e601c803d0352020c35d8333013a41b201ec1a901061aec04e8e1a8073001c01c80830d522d04020403981061aec3148db28047002c00d80230072001c01e90410f6a39ba01ec039000e066c021803d00ae1ffc76d4043800e004c0cd8083071e06a40ca81ad06b201440218057009e4192028c23b04720a6a021c083068e08bc185906a807b081453c83788047002c00d8039000e00f40119040807b002c00d8043007a020c00381a90d520274028403d800e00f4708820107ee1fba021c00b00360814003803d000e1aa4041834700a500f653c8e14807300f401c861d000e010c09b903d1d9e100c1d290b280af001c737819b1d05010e0038711043a3b3a01ec039000e00f402182030d5242cc7114043800e06a46ff809d1c2100f601e87111b7900e600384b500721d2c1fc8e6f0c5240f201cc039000e00f404186a9000e39bc37a8050807b1aa45a08e848073001c22d401b8016006c01c81a9009603bc00386bb092e3fd408c8ff2807306a402580070481006e005801b007200f4021910d060641fc8868303035239644618ff0808706a401481271cb219447ef403d8c4206a401e804505d23f2201ec1a90492019c01381e30052049c0838e591fe2027419c821d06a208fc7f682211bd204fc79982070256241201cc01b001600e40d486bb0086019c1c7803d1fc1010e0d4813100ce06ec25a40398016006c0d486bb00863f2c022803880870e3c033803d892212d44bc81d70ba100e635d81a900ce12d41ef8007007a3f2c39e83f707f204a47f786911bd5006e0d4800b000e090400581a900ce12d41ef80071fb2006c1918fc2803706a403384b507be001c1dd804507ee0fe47798fe31bc6081c39e917900c5002e00d800b007202a40d48fcf03521aec7eb80ef1f9a010c7778b3b028d010e5988fd28073006c01c815316f239e201cc3930036002c0d483b7016a3f340d4805e803f08040b081348037002c00f801b0072054c1f581a901de0e4435a8e2500b6061c714403982a600e402140539d261aec7434043835203bc1c8804300a2016c16740518c5e3a0a021c205023a05bc028403982a60e541f5852b059e0e4402d80991b59007e0d4801b08260e440f18093007d006e00d81f1003d006e005801f00360e8c161808300721aec0a990bd1d220d0c7464039876e443418181a9041208ba00dc00b003e00e404180430036020c0bd80530d760d0c78a405386863c42021c00b003e00e4021405187ca08141418635073e0aac3a1404382a6020c0208441166211c41a18e8280833a1435d8e90807332d410d80831d2205bc16a8e8f051214ac1f683df1b5e3a2402880cd02e21444282867c803f06a401f80670016007c02080391fca1aec7f986530ea624bc30d84eb00a62cec15b829700861554132880d0d41014e0d4803f1dee135c053839f04020f7c1f287ef1fd500e600f8039008306a401f81e31fb2003435d86131fc2194c3a984eb125e1c1c37982c302261abc021831101e100e6005801f007100f62d48ef2807311040d4839d0346048c1f28fe2803f06a4005801f03520e4c01f81e3196a00340eb860702e213542eb8e50803f3f7410d8e5680373c6435d8f128017002c0d48067001f2c7c35a81a90a2d002e007801f0036002a018c615037d008e35f8dfe8037116404186bb02a639d2005c1a9003e07047df800f1f86393401c8fc100460104005815b05be00f4197830300360ef414b80cf07523bb200dc303003606a47268fcb006204e477680a5046204447ad40318f06074418c400b83521aec7e5892f001600c472684eb00a63bb40a78fc680a7006c59d82b70086031c0c5404183523f0c0e080410d76115c7e5404183523f0c01181a903823efc7e18e4d1f82006c79586bb1f96440c3a9865309fe186c33282730dfa11140b2845d04920b0c1168ac70226094423a8543069e)))) (q (q (ReplayFast.packedGroup 6 0x18a012c8dd0115006601681a90032009411b8028804b00b400c81a9004a08dc006817d1ed5009600c8237005a183c1c98025220606a4006800f00660c2c2ac803c804b009401681a900d600b40d4839303ae003c2ac80d30835009601681a90072009400680070109009601c801900fe00b430781a90cd600340038025041a09ac0858bf300823de46e68e450cba3e2a020c0411e9605b47a6404180ba0c2c020405da06a4164705865d1cf901062ac8231135608bc13c81570faa16e40c9849d04c100e6016860f0352001c014808700720c2c82888c31ced006601681a900ba010400c802d000e06a40068084803300b40d4801900bb01040144019808200b40d48018805b01e40168095001601740284095800e01e4016800d0016018c042c0611fed01e6006823700f201ee03d800b008d01ee0058fae80f308dc03180718016086c65a8e6680db001c2608057005501ae65a83ed204500ee383817100760f7407682c3010900861d7802080c332d4805405d880200a2025c389005100f672e90c91df9009e00a8dc080431aec007401f9cbe113c805401da046052c814400f801e39aa00cc40100a1003e0389003001e00a410d8012802f004c003900f001e00a46fd806d001a400a009c071002e4082007c01300e2003c8014013a01e001c8108013002f400c02584d7003e3c22009c013004237ea009c0190026027c00c801700a1006673587e5090a009c00c8b9520563ef406e9026801f40ac735844f073a11c41d083df07ce409c6fd803d1f7a01bc10c8011046601ec0588061003a3d0400784d7060a3c22025ce6b0bae40aa00fd10d074602540258fbc801f4084007902b0aea134426a85d71cd5003e7bb9021000e403c0808e6b07260fb403c9027027640b41bd902b003e0c840358dfb001e017203cc007201e182c03c40218c1a0082045c1a9005101b61f3806c80f30fb4813404b82a639aa00bc04b205a1ba4815401380a2000c00080130032005c7358dfb1f7a3c2403c902701ba40aa03cc0b3172a119411c879f011601e4181818f02e605d40b48f76813f00247de40719cd60eb4038406d968640aa01ec09f204e40ac036844f0079027e1f6832b07ca1044810409d8352020c01f405591ba01da029c3ad00ed01367d7804796f23ffa01ec1c9009a199a015c0e1000e3ec2006c0fb0a7e014c09781fd044213a4268819f00aa0ae40c682ab099e00f438584af0c1a0e3446282490da21b8c302800d013a196407f834b021a14c40158067001601b40e6400d89d2133c3068055057200f438588c509a21b4429b800d0b7a13dc0998bd1076100360298055055604bc003804708260494006404780a604bc0fe822109d213440cf80550572063415584cf0b7a00f438584af0c1a001c1c6809d01fe0d2c2988505118a092411280470da21b8c302865900560734033409d80a613a426884cf0b7a07f401e870b000e0bd42c081b11269018e005802880ab13a4267860d0dae1b9c1524053823604bc0fe860d03f21c1c029403d823613a4090800b033e00f47848f4103fa37ec02a802902ba40ac7bb8e6b0176296c4614055801600f4003900f02b244447358545083a11ac0288165205500f600581fd081613a4678860d033e001c02a803d00c60f7c17583b1052e00b421d802916b60272031c0a300aa027c02a803d014a10ec205860d000e0e3420c910300c5029602a803d081613a4678819f000e2ee457584f7052e00b401483d10139028e02a840b0052027e30684e901f6001c1c6802d223e03a457582eb01b20ab202ac4e919e212bc07d9111099e120c2b680a300aa11fc04f40a38c1a44442b6842f09d233c424184af01f60ec42cf820b013f04841b0409da016397c77f909b1f61026609580de811f36ac2c78e5c811b04b4016407182a63ef2036c23b037100a60148075202100a60148ff901820eb47d94029805201c4036402981823ecc809809b1be205fc0608fb30c1e135426b8f01002a0b0407e8029011d01c60468ff900e200160399011000a3982046c073202239841ca9015106a08fc5958f01002a0b042564071835e4012002c0051e0202347fc87fd00e1023600280451e0101d60368073825e001c8028ff9013614ac6f840719be23984190901480db03047d9400581aa01b435d877b000901b606a806d000b405426086bb2032090c00289230492117441a823f107501b633580d50982196400281531f6501966fa901b20123ff42c18f0480c7018c802846d2019018e237846b202d016601f8fb080af2de4805405180ae014475f801f1d861aec76580591d82018c02bc0571d79018e1c886570486018a02cc065003e3b0c35d8ecb0c362e7c02c8ebc80cb007c0328ec280c73b147108ec700a23afc1c6801f0c1a440c7648ec3011a08fc0338b41078e36dc74e85010cbe0f7c31640518c1a3b1c028806312f205ac00c809c80c7007c0318ec280a33b1402880190026019c71080dd1b6d01460288ec50c1a2d0415a8db680cb028c764405f8fe20c944d08ad90e8d016602c801f1d86135c02f40638d763b2a02fd0911d8d016e30a8607221a0afc18e817880af015c02cce97221a0e8c181809500ce1e7c71040579c42007c76184d70bae3b1a029c4e91772444420286d101f20912024c0410016007a021c3e701c5) (ReplayFast.packedGroup 5 0x3840338077002a1aec0aa8012802b104c1c8807701260162007cb7900950036005800f00ee0032007c0050352003c02a9006801f1aec02a8015001e06a47b68af1002d0056002800f03520eb4004910700aa3fdc00a8e5f200e37bc77f817509ae026416f8f38801f002c0cb809b001b015c7d840078022009a002c00b000e00640024007800e00143098068800f00940118055003e0014006823b000e00a432a80d701223dac0b1800e800f008c02a800d003a014400384011fed00960118055001a3ffa011c02307da008c02a9023007a3992011c055000e402c5bc801f800a007403381a9003d00760058005003a008c02a80251f72399c0028029005a00d42ba804f1ee500960068055004601ec012802300aa130401e81530055009602a802316f2392a011c005003f015400f81510051007e002801d88260062002c01d000a0aa4152801f0c32009200fc023003e00ec04e80330051008e00282a9003a00dc0118030806f00dc0068040806f00dc01dc005055200c400e4037800a0aa4181842f02ce0122002c01f000a00fc01b80470106003400e8615003e181c02d803a808f007c002803f00aa011c025c1531ccd011e00f800516f200fa01bc055006e00a400f8033801a01c40194037800a007400f803f010619642234005801a015401b81a9003e0074002809b008211a40238fff15463972023c01f01a6163c047803d1bed010600f9029200200f47344037803a182c30a82d9063a0af402f82a701ee0c6200fc055003d009604682b1006d007e00580071cbe01b40058007003a0034012900b080e1b8200ec00d00aa002c00e8007004a4024806900b0d4a397c00f86ea803b0154020803f003a06a400680439ffe0af472e896b054d010600e800b001a011a00ec01d07da002c02a8e64803b0154005803d003a0104811804307ca00f481481f5022a01ca021c153007d01060058f72807b113c11f807d060200f42ea824710261fdc3b8844f0b1e0f841f28be1047e069413d80c317161ebc333403d8e2a230a00ec055003a00f4005800f0bae32d426a80b900e9007601e800b001e0fb40a990231f72182c30a801d063a012a01ec0550616230c185800b07da058c3cf902304663ee403780ad1bee010c7834039810202ba019c389200100b6014842f001d00662ad8018804b001c0058ff68033006401283b7005a00cc03b8039001632d41f6865b1f72408c0bb805f0e0e0aac29881cb0402025a01cc00b000e0182019d1070586237404d800b01a632d479f8f07031237da016c00b001a00b415e88dd1cba0a9c18188c31ffd00b6005800d00ee0132012c02500ee)) (q (ReplayFast.packedGroup 3 0x14942948064800f06a430780091e0e0ca4003800d064238b2008c0150002050c00280030352004c57881a9057a0a9c181801109ae3b8c0448e2c8023034c1d04003800a06a415e901d054e25ac7314001800a00540d4801701161aec0a18f030012000c00080110c1e0af488385f31be6056c15382c3203e3cf418180e5045e063c0b382310466014412880391051005e35d800503520af404d8e631be60d3432e8f7100be406a00ac005001601dc00b80291f5e3ee4220801501c21aec0098b3b018a0e8200bc005002a01dc00580e1014216da00ac07700163d64002800b01c201dc7d78fb9002a0e9c0144015800a) (q (ReplayFast.packedGroup 1 0xc00d80530041000e022800180aa000400a81a90085000600280150352000400980030022022c32b802f0286001c0d4860f0cae0e4404d8005001a) (ReplayFast.packedGroup 0 0x2c02a800f00060eb400040038016001400080e100a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34221 : (runProg 6 (evenMask 217) (s34221,get4 s34221 0) p34221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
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
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h57 h70 h73 h85 h89 h118 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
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
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s34221 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z7593,(R u65 Z19 65)⟩,⟨Z989,Z5253,Z989,Z989⟩,⟨Z1853,Z5966,Z1853,Z1853⟩,⟨(R u113 Z2511 113),Z6842,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z308,Z4779,Z308,Z308⟩,⟨(R u32 Z1215 32),Z5388,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,Z6136,Z2014,Z2014⟩,⟨Z2818,(R (R Z7011 u70 70) u118 118),Z2818,Z2818⟩⟩,⟨⟨Z512,Z4933,Z512,Z512⟩,⟨(R u96 Z1458 96),Z5545,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2212 u59 59),Z6348,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7219,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z694,Z5127,Z694,Z694⟩,⟨(R u96 Z1653 96),Z5764,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2345,Z6616,Z2345,Z2345⟩,⟨Z3399,(R Z7448 u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,Z7617,(R u65 Z118 65)⟩,⟨Z1038,Z5286,Z1038,Z1038⟩,⟨Z1900,(R Z6010 u118 118),Z1900,Z1900⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z6888 u70 70),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z344,Z4806,Z344,Z344⟩,⟨(R u89 Z1281 89),Z5422,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2039 48),Z6182,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2839,Z7069,Z2839,Z2839⟩⟩,⟨⟨(R Z560 u73 73),Z5027,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1523 32),Z5576,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u123 Z2235 123),Z6400,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3133,Z7300,Z3133,Z3133⟩⟩,⟨⟨Z745,Z5156,Z745,Z745⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5794,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2387 112),(R Z6686 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3514,Z7470,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4576,Z7750,(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1114,Z5318,Z1114,Z1114⟩,⟨Z1930,(R Z6050 u70 70),Z1930,Z1930⟩,⟨Z2672,(R Z6932 u70 70),Z2672,Z2672⟩⟩,⟨⟨Z377,Z4848,Z377,Z377⟩,⟨(R u122 Z1353 122),Z5471,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,⟨(R u122 Z2985 122),Z7099,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z614,Z5065,Z614,Z614⟩,⟨(R u32 Z1573 32),Z5669,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),Z6534,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3181 u58 58),Z7331,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5191,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5836,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2430 112),Z6751,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3620,Z7523,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z190,Z4754,(R Z7808 u118 118),Z190⟩,⟨Z1173,Z5353,Z1173,Z1173⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6100 u70 70),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2754,(R Z6963 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4904,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u123 Z1404 123),Z5502,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2166,Z6300,Z2166,Z2166⟩,⟨(R u123 Z3032 123),Z7188,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z658,Z5094,Z658,Z658⟩,⟨(R u96 Z1606 96),Z5730,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2327,Z6576,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7404,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z934 u81 81),Z5221,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1819,Z5870,Z1819,Z1819⟩,⟨(R u112 Z2474 112),Z6798,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3735,Z7545,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,Z7599,(R u65 Z27 65)⟩,⟨Z1005,Z5261,Z1005,Z1005⟩,⟨Z1863,Z5978,Z1863,Z1863⟩,⟨(R u113 Z2551 113),(R Z6851 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4784,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1221 32),Z5404,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z6144,Z2018,Z2018⟩,⟨Z2827,(R (R Z7022 u70 70) u118 118),Z2827,Z2827⟩⟩,⟨⟨Z531,Z4947,Z531,Z531⟩,⟨Z1482,Z5553,Z1482,Z1482⟩,⟨(R u123 Z2223 123),Z6364,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7226,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z720,Z5138,Z720,Z720⟩,⟨(R u96 Z1657 96),Z5776,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2352 48),(R Z6634 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3437,Z7454,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R Z7623 u118 118),(R u65 Z128 65)⟩,⟨(R u21 Z1044 21),Z5291,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1907,Z6026,Z1907,Z1907⟩,⟨Z2645,(R Z6897 u70 70),Z2645,Z2645⟩⟩,⟨⟨Z349,Z4811,Z349,Z349⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5429,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2047 48),Z6202,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2865,Z7081,Z2865,Z2865⟩⟩,⟨⟨Z565,Z5047,Z565,Z565⟩,⟨(R u32 Z1533 32),Z5582,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2254 48),Z6418,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3145,Z7307,Z3145,Z3145⟩⟩,⟨⟨Z771,Z5163,Z771,Z771⟩,⟨Z1753,Z5809,Z1753,Z1753⟩,⟨(R u48 Z2402 48),(R Z6717 u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3564,(R Z7479 u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z178,Z4735,(R Z7759 u118 118),Z178⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z5325,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨Z1937,(R Z6066 u70 70),Z1937,Z1937⟩,⟨Z2676,(R Z6945 u70 70),Z2676,Z2676⟩⟩,⟨⟨Z386,Z4860,Z386,Z386⟩,⟨(R (R Z1383 u25 25) u59 59),Z5476,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6266,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u122 Z2989 122),Z7103,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z621,Z5069,Z621,Z621⟩,⟨(R u32 Z1578 32),Z5693,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2304,Z6542,Z2304,Z2304⟩,⟨Z3211,Z7362,Z3211,Z3211⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5197,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1796,Z5850,Z1796,Z1796⟩,⟨(R u112 Z2434 112),Z6779,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3672,Z7527,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4759,(R Z7826 u118 118),(R u65 Z231 65)⟩,⟨Z1192,Z5363,Z1192,Z1192⟩,⟨Z1989,Z6108,Z1989,Z1989⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z6967 u70 70),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z499,Z4910,Z499,Z499⟩,⟨(R u32 Z1425 32),Z5506,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2170 122),Z6316,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u123 Z3042 123),Z7201,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨(R Z665 u73 73),Z5100,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1629 32),Z5739,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2331,(R Z6584 u118 118),Z2331,Z2331⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7410,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5227,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1828,Z5883,Z1828,Z1828⟩,⟨(R u112 Z2478 112),Z6802,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3760,Z7551,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3876,Z7605,(R u65 Z64 65)⟩,⟨Z1022,Z5265,Z1022,Z1022⟩,⟨Z1870,Z5994,Z1870,Z1870⟩,⟨(R u113 Z2558 113),Z6863,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z329,Z4795,Z329,Z329⟩,⟨(R u96 Z1236 96),Z5409,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2022,(R Z6152 u118 118),Z2022,Z2022⟩,⟨Z2831,(R (R Z7030 u70 70) u118 118),Z2831,Z2831⟩⟩,⟨⟨Z544,Z4961,Z544,Z544⟩,⟨(R u89 Z1499 89),Z5560,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u123 Z2227 123),Z6374,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3109,Z7272,Z3109,Z3109⟩⟩,⟨⟨Z735,Z5142,Z735,Z735⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5782,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2363 48),Z6652,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3454,Z7460,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z4212,(R Z7736 u118 118),Z141⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5304,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1918,(R Z6034 u70 70),Z1918,Z1918⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z6912 u70 70) u118 118),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z353,Z4817,Z353,Z353⟩,⟨(R u89 Z1335 89),Z5456,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2061 112),(R Z6216 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2876,Z7087,Z2876,Z2876⟩⟩,⟨⟨Z581,Z5057,Z581,Z581⟩,⟨(R u96 Z1547 96),Z5586,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),Z6426,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3152 u121 121),Z7313,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z775,Z5177,Z775,Z775⟩,⟨Z1759,Z5814,Z1759,Z1759⟩,⟨(R u48 Z2406 48),(R Z6727 u70 70),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3589,Z7492,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z182,Z4743,(R Z7771 u118 118),Z182⟩,⟨Z1148,Z5332,Z1148,Z1148⟩,⟨Z1948,(R Z6074 u70 70),Z1948,Z1948⟩,⟨Z2680,(R Z6951 u70 70),Z2680,Z2680⟩⟩,⟨⟨Z404,Z4873,Z404,Z404⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5480,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6276 u118 118),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7131,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5073,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1582 32),Z5706,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2311,(R Z6550 u118 118),Z2311,Z2311⟩,⟨(R Z3236 u59 59),(R Z7378 u118 118),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z922,Z5204,Z922,Z922⟩,⟨Z1800,Z5861,Z1800,Z1800⟩,⟨(R u48 Z2457 48),Z6786,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3688,Z7533,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z261,Z4763,Z261,Z261⟩,⟨(R Z1197 u85 85),Z5373,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1999,Z6114,Z1999,Z1999⟩,⟨Z2797,(R (R Z6996 u70 70) u118 118),Z2797,Z2797⟩⟩,⟨⟨Z503,Z4916,Z503,Z503⟩,⟨(R u32 Z1432 32),Z5532,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u122 Z2179 122),Z6324,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7207,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R Z670 u73 73),Z5107,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1645 96),Z5746,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2336,Z6600,Z2336,Z2336⟩,⟨Z3335,Z7416,Z3335,Z3335⟩⟩,⟨⟨Z968,Z5231,Z968,Z968⟩,⟨Z1844,Z5922,Z1844,Z1844⟩,⟨(R u112 Z2482 112),Z6810,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3764,(R Z7557 u118 118),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3880,Z7611,(R u65 Z71 65)⟩,⟨Z1031,Z5272,Z1031,Z1031⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6002,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2605 113),Z6870,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z336,Z4802,Z336,Z336⟩,⟨(R u96 Z1244 96),Z5415,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2027,Z6168,Z2027,Z2027⟩,⟨Z2835,Z7052,Z2835,Z2835⟩⟩,⟨⟨Z555,Z5001,Z555,Z555⟩,⟨(R Z1516 u85 85),Z5564,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u123 Z2231 123),(R Z6382 u118 118),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u57 Z3117 57),(R Z7286 u118 118),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z739,Z5146,Z739,Z739⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5787,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2377 112),Z6670,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3460,Z7464,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z161,Z4316,(R Z7743 u118 118),Z161⟩,⟨(R u21 Z1101 21),Z5309,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1923,(R Z6042 u70 70),Z1923,Z1923⟩,⟨Z2664,(R Z6925 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z359,Z4822,Z359,Z359⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5463,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u112 Z2070 112),Z6232,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2892 u118 118),Z7091,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z593,Z5061,Z593,Z593⟩,⟨(R u96 Z1557 96),Z5649,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),Z6434,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3157 u121 121),Z7323,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5185,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1763,Z5832,Z1763,Z1763⟩,⟨(R u48 Z2410 48),Z6738,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3616,(R Z7496 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z186,Z4749,Z7786,Z186⟩,⟨(R u21 Z1161 21),Z5337,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z1971 u118 118),(R (R Z6084 u70 70) u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6955 u70 70),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z472,Z4889,Z472,Z472⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5493,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R Z2159 u58 58),Z6292,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 (R Z2997 u121 121) 122),Z7146,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z647,Z5088,Z647,Z647⟩,⟨(R u96 Z1602 96),Z5721,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2315,Z6568,Z2315,Z2315⟩,⟨Z3261,Z7398,Z3261,Z3261⟩⟩,⟨⟨Z929,Z5213,Z929,Z929⟩,⟨Z1814,Z5865,Z1814,Z1814⟩,⟨(R u48 Z2467 48),Z6792,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3716,Z7539,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4773,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1203 32),Z5378,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2007,Z6120,Z2007,Z2007⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7004 u70 70) u118 118),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z507 u73 73),Z4926,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1450 96),Z5539,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2191,(R Z6332 u118 118),Z2191,Z2191⟩,⟨(R u123 (R Z3051 u121 121) 123),Z7211,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z678,Z5114,Z678,Z678⟩,⟨(R u96 Z1649 96),Z5752,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2341,Z6608,Z2341,Z2341⟩,⟨Z3393,Z7444,Z3393,Z3393⟩⟩,⟨⟨(R Z984 u81 81),Z5242,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1848,(R Z5956 u70 70),Z1848,Z1848⟩,⟨(R u112 Z2487 112),Z6814,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3830,Z7589,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7596,(R u65 Z20 65)⟩,⟨Z992,Z5258,Z992,Z992⟩,⟨Z1854,Z5970,Z1854,Z1854⟩,⟨(R u113 Z2513 113),Z6844,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z309,Z4780,Z309,Z309⟩,⟨(R u32 Z1216 32),Z5393,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2015,Z6138,Z2015,Z2015⟩,⟨Z2821,(R Z7016 u70 70),Z2821,Z2821⟩⟩,⟨⟨Z518,Z4936,Z518,Z518⟩,⟨Z1466,Z5547,Z1466,Z1466⟩,⟨Z2217,Z6350,Z2217,Z2217⟩,⟨(R Z3077 u59 59),Z7220,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z695,Z5131,Z695,Z695⟩,⟨(R u96 Z1654 96),Z5765,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2349 48),Z6628,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3433,Z7449,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R Z7618 u118 118),(R u65 Z125 65)⟩,⟨Z1039,Z5287,Z1039,Z1039⟩,⟨Z1901,(R Z6012 u118 118),Z1901,Z1901⟩,⟨(R u123 (R u113 Z2616 113) 123),(R Z6894 u70 70),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z346,Z4807,Z346,Z346⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5423,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2041 48),Z6184,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2840,Z7072,Z2840,Z2840⟩⟩,⟨⟨(R Z561 u73 73),Z5030,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1530 32),Z5577,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2237,Z6412,Z2237,Z2237⟩,⟨Z3139,(R Z7302 u118 118),Z3139,Z3139⟩⟩,⟨⟨Z748,Z5157,Z748,Z748⟩,⟨Z1749,Z5798,Z1749,Z1749⟩,⟨(R u112 Z2388 112),(R Z6688 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3533,(R Z7474 u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z175,Z4720,Z7753,Z175⟩,⟨Z1121,Z5320,Z1121,Z1121⟩,⟨Z1931,(R Z6052 u70 70),Z1931,Z1931⟩,⟨Z2673,(R Z6936 u70 70),Z2673,Z2673⟩⟩,⟨⟨Z378,Z4850,Z378,Z378⟩,⟨Z1360,Z5472,Z1360,Z1360⟩,⟨(R u57 Z2086 57),Z6254,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u122 Z2986 122),Z7100,(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨Z616,Z5066,Z616,Z616⟩,⟨(R u32 Z1574 32),Z5671,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),Z6536,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3184 u58 58),Z7355,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5192,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5837,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2431 112),Z6755,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3654,Z7524,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z191,Z4756,(R Z7818 u118 118),Z191⟩,⟨Z1181,Z5359,Z1181,Z1181⟩,⟨(R (R Z1976 u70 70) u118 118),Z6102,(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z6964 u70 70),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4905,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u123 Z1406 123),Z5503,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2167,Z6310,Z2167,Z2167⟩,⟨(R u123 Z3033 123),Z7189,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z659,Z5096,Z659,Z659⟩,⟨(R u96 Z1607 96),Z5731,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2328,Z6578,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7405,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z936,Z5223,Z936,Z936⟩,⟨Z1820,Z5871,Z1820,Z1820⟩,⟨(R u112 Z2475 112),Z6799,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3741,Z7546,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R Z7600 u118 118),(R u65 Z30 65)⟩,⟨Z1015,Z5262,Z1015,Z1015⟩,⟨Z1865,Z5980,Z1865,Z1865⟩,⟨(R u113 Z2552 113),Z6855,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4785,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1229 96),Z5405,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2019,Z6146,Z2019,Z2019⟩,⟨Z2828,(R Z7023 u70 70),Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4948,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u21 Z1486 21),Z5555,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2224,Z6368,Z2224,Z2224⟩,⟨Z3105,Z7250,Z3105,Z3105⟩⟩,⟨⟨(R Z721 u70 70),Z5139,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1658 96),Z5777,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2360 48),(R Z6636 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3439,Z7455,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R Z7626 u118 118),(R u65 Z129 65)⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5293,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1911,Z6028,Z1911,Z1911⟩,⟨Z2646,(R Z6903 u70 70),Z2646,Z2646⟩⟩,⟨⟨Z350,Z4812,Z350,Z350⟩,⟨Z1307,Z5430,Z1307,Z1307⟩,⟨(R u48 Z2048 48),Z6206,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2866,Z7082,Z2866,Z2866⟩⟩,⟨⟨Z567,Z5050,Z567,Z567⟩,⟨(R u32 Z1534 32),Z5583,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2255 48),Z6420,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3146,Z7310,Z3146,Z3146⟩⟩,⟨⟨Z772,Z5168,Z772,Z772⟩,⟨Z1755,Z5811,Z1755,Z1755⟩,⟨(R u48 Z2403 48),(R Z6718 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3566,(R Z7482 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z179,Z4736,(R Z7762 u118 118),Z179⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z5326,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨Z1941,(R Z6068 u70 70),Z1941,Z1941⟩,⟨Z2677,(R Z6946 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z389,Z4868,Z389,Z389⟩,⟨(R (R Z1386 u25 25) u59 59),Z5477,(R (R Z1386 u25 25) u59 59),(R (R Z1386 u25 25) u59 59)⟩,⟨Z2110,Z6270,Z2110,Z2110⟩,⟨(R u122 Z2990 122),Z7106,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z622,Z5070,Z622,Z622⟩,⟨(R u32 Z1579 32),Z5701,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2305,Z6544,Z2305,Z2305⟩,⟨(R Z3233 u59 59),(R Z7365 u118 118),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5198,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1797,Z5852,Z1797,Z1797⟩,⟨(R u112 Z2435 112),Z6783,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3677,Z7530,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4760,Z7829,(R u65 Z233 65)⟩,⟨Z1193,Z5368,Z1193,Z1193⟩,⟨Z1990,Z6110,Z1990,Z1990⟩,⟨Z2787,(R Z6970 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z500,Z4912,Z500,Z500⟩,⟨(R u32 Z1426 32),Z5508,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2171,Z6318,Z2171,Z2171⟩,⟨(R u123 Z3043 123),Z7202,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨(R Z666 u73 73),Z5101,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1642 32),Z5743,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2332,Z6586,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7413,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5228,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1834,Z5887,Z1834,Z1834⟩,⟨(R u112 Z2479 112),Z6805,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3761,(R Z7552 u118 118),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3877,Z7606,(R u65 Z65 65)⟩,⟨Z1024,Z5266,Z1024,Z1024⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨(R u113 Z2602 113),(R Z6864 u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z330,Z4799,Z330,Z330⟩,⟨(R u96 Z1238 96),Z5412,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2023,Z6154,Z2023,Z2023⟩,⟨Z2832,(R Z7033 u70 70),Z2832,Z2832⟩⟩,⟨⟨Z545,Z4962,Z545,Z545⟩,⟨(R u89 Z1504 89),Z5561,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2228,Z6376,Z2228,Z2228⟩,⟨(R u57 Z3111 57),(R Z7273 u118 118),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z736,Z5143,Z736,Z736⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5784,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2364 48),(R Z6656 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3455,Z7461,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z158,Z4224,Z7737,Z158⟩,⟨Z1095,Z5305,Z1095,Z1095⟩,⟨Z1919,(R Z6036 u70 70),Z1919,Z1919⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6913 u70 70),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z354,Z4818,Z354,Z354⟩,⟨(R u89 Z1336 89),Z5459,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2064 112),Z6218,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2887 u118 118),Z7088,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z588,Z5058,Z588,Z588⟩,⟨(R u96 Z1548 96),Z5597,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),Z6428,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3153 u121 121),Z7316,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z777,Z5178,Z777,Z777⟩,⟨Z1760,Z5816,Z1760,Z1760⟩,⟨(R u48 Z2407 48),(R Z6730 u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3591,Z7493,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z183,Z4745,Z7775,Z183⟩,⟨(R u21 Z1149 21),Z5334,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1950,(R Z6076 u70 70),Z1950,Z1950⟩,⟨(R u113 Z2718 113),(R Z6952 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z405 u70 70),Z4874,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u123 Z1395 123),Z5484,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6278,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7132 u118 118),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5077,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1599 96),Z5707,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2312,(R Z6552 u118 118),Z2312,Z2312⟩,⟨(R u123 Z3248 123),Z7382,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩,⟨⟨Z923,Z5207,Z923,Z923⟩,⟨Z1809,Z5862,Z1809,Z1809⟩,⟨(R u48 Z2458 48),Z6787,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3708,(R Z7534 u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z262,Z4767,Z262,Z262⟩,⟨(R Z1198 u85 85),Z5374,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2001,Z6115,Z2001,Z2001⟩,⟨Z2807,(R Z6997 u70 70),Z2807,Z2807⟩⟩,⟨⟨Z504,Z4921,Z504,Z504⟩,⟨(R u96 Z1440 96),Z5534,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2182 122),Z6326,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7208,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z671,Z5108,Z671,Z671⟩,⟨(R u96 Z1646 96),Z5748,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2338,Z6602,Z2338,Z2338⟩,⟨Z3337,(R Z7418 u118 118),Z3337,Z3337⟩⟩,⟨⟨Z970,Z5233,Z970,Z970⟩,⟨Z1845,Z5938,Z1845,Z1845⟩,⟨(R u112 Z2483 112),Z6811,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3827,(R Z7560 u118 118),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3881,Z7612,(R u65 Z115 65)⟩,⟨Z1034,Z5277,Z1034,Z1034⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6004,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6873,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z340,Z4803,Z340,Z340⟩,⟨(R u96 Z1245 96),Z5416,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2028,Z6170,Z2028,Z2028⟩,⟨Z2836,Z7054,Z2836,Z2836⟩⟩,⟨⟨Z557,Z5007,Z557,Z557⟩,⟨(R u32 Z1520 32),Z5565,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u123 Z2232 123),(R Z6384 u118 118),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u57 Z3118 57),Z7293,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z740,Z5147,Z740,Z740⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z5788,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2378 112),Z6672,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3462,Z7467,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4336,Z7744,(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R u21 Z1102 21),Z5312,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1924,(R Z6044 u70 70),Z1924,Z1924⟩,⟨Z2666,(R (R Z6927 u70 70) u118 118),Z2666,Z2666⟩⟩,⟨⟨Z360,Z4825,Z360,Z360⟩,⟨(R u89 Z1341 89),Z5464,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2071 112),Z6234,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7094,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z606,Z5062,Z606,Z606⟩,⟨(R u96 Z1558 96),Z5652,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),Z6436,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3158,Z7324,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5186,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z5833,Z1765,Z1765⟩,⟨(R u48 Z2411 48),Z6740,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3617,Z7497,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z187,Z4750,(R Z7787 u118 118),Z187⟩,⟨(R u21 Z1162 21),Z5338,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z1972 u70 70),(R Z6086 u70 70),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2748,(R Z6958 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z475,Z4900,Z475,Z475⟩,⟨(R u89 Z1400 89),Z5494,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2162 u58 58),Z6294,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z2998 122),Z7152,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z648,Z5091,Z648,Z648⟩,⟨(R u96 Z1603 96),Z5723,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2317,Z6570,Z2317,Z2317⟩,⟨Z3264,Z7401,Z3264,Z3264⟩⟩,⟨⟨(R Z931 u81 81),Z5214,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1815,Z5866,Z1815,Z1815⟩,⟨(R u48 Z2471 48),Z6793,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3719,Z7540,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4774,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1209 32),Z5380,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2009,Z6130,Z2009,Z2009⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7005 u70 70),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z508 u73 73),Z4929,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1451 96),Z5540,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2193,Z6334,Z2193,Z2193⟩,⟨Z3052,Z7214,Z3052,Z3052⟩⟩,⟨⟨Z679,Z5116,Z679,Z679⟩,⟨(R u96 Z1650 96),Z5757,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2342,(R Z6610 u118 118),Z2342,Z2342⟩,⟨Z3394,Z7445,Z3394,Z3394⟩⟩,⟨⟨(R Z985 u81 81),Z5243,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1850,Z5958,Z1850,Z1850⟩,⟨(R u113 Z2506 113),Z6817,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3831,Z7590,Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3862,Z7597,(R u65 Z23 65)⟩,⟨Z993,Z5259,Z993,Z993⟩,⟨Z1856,Z5974,Z1856,Z1856⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6847,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z310,Z4782,Z310,Z310⟩,⟨(R u32 Z1218 32),Z5394,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,Z6140,Z2016,Z2016⟩,⟨Z2822,(R (R Z7017 u70 70) u118 118),Z2822,Z2822⟩⟩,⟨⟨Z519,Z4937,Z519,Z519⟩,⟨(R u21 Z1474 21),Z5548,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u123 Z2218 123),Z6352,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R Z3078 u58 58),Z7221,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z697,Z5133,Z697,Z697⟩,⟨(R u96 Z1655 96),Z5767,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2350 48),Z6630,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3434,Z7452,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,Z7619,(R u65 Z126 65)⟩,⟨Z1040,Z5288,Z1040,Z1040⟩,⟨Z1905,Z6014,Z1905,Z1905⟩,⟨(R u113 Z2617 113),(R Z6895 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z347,Z4808,Z347,Z347⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5426,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2044 48),Z6194,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2841,Z7074,Z2841,Z2841⟩⟩,⟨⟨(R Z562 u73 73),Z5031,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1531 32),Z5580,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),Z6414,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3140,Z7303,Z3140,Z3140⟩⟩,⟨⟨Z749,Z5158,Z749,Z749⟩,⟨Z1750,Z5800,Z1750,Z1750⟩,⟨(R u112 Z2389 112),Z6698,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3542,Z7475,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z176,Z4732,(R Z7754 u118 118),Z176⟩,⟨(R (R Z1142 u70 70) u85 85),Z5323,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1934,(R Z6062 u70 70),Z1934,Z1934⟩,⟨Z2674,(R Z6937 u70 70),Z2674,Z2674⟩⟩,⟨⟨Z379,Z4854,Z379,Z379⟩,⟨Z1368,Z5473,Z1368,Z1368⟩,⟨(R u57 Z2089 57),Z6258,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u122 Z2987 122),Z7101,(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨Z617,Z5067,Z617,Z617⟩,⟨(R u32 Z1575 32),Z5679,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,Z6538,Z2295,Z2295⟩,⟨(R u122 Z3191 122),(R Z7357 u118 118),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z883,Z5193,Z883,Z883⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5848,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2432 112),Z6764,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3656,Z7525,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z192,Z4757,Z7822,Z192⟩,⟨Z1184,Z5360,Z1184,Z1184⟩,⟨Z1977,Z6104,Z1977,Z1977⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z6965 u70 70),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z497,Z4906,Z497,Z497⟩,⟨(R u32 Z1419 32),Z5504,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 Z2168 122),Z6312,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u123 Z3034 123),Z7194,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z660,Z5097,Z660,Z660⟩,⟨(R u96 Z1608 96),Z5733,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2329,Z6580,Z2329,Z2329⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7406 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z941,Z5224,Z941,Z941⟩,⟨Z1821,Z5872,Z1821,Z1821⟩,⟨(R u112 Z2476 112),Z6800,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3758,(R Z7547 u118 118),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3874,Z7601,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1018,Z5263,Z1018,Z1018⟩,⟨Z1866,Z5990,Z1866,Z1866⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6858 u118 118),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4790,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1232 96),Z5406,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2020,Z6148,Z2020,Z2020⟩,⟨Z2829,(R Z7026 u70 70),Z2829,Z2829⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4957,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R Z1489 u25 25),Z5557,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u123 Z2225 123),Z6370,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u57 Z3106 57),Z7256,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z723 u70 70),Z5140,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5779,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2361 48),Z6638,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3451,(R Z7456 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4172,Z7629,(R u65 Z130 65)⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5298,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1912,(R Z6030 u70 70),Z1912,Z1912⟩,⟨Z2647,(R Z6904 u70 70),Z2647,Z2647⟩⟩,⟨⟨Z351,Z4814,Z351,Z351⟩,⟨(R (R Z1330 u25 25) u58 58),Z5453,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u48 Z2050 48),Z6212,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2872,Z7085,Z2872,Z2872⟩⟩,⟨⟨Z568,Z5053,Z568,Z568⟩,⟨(R u32 Z1535 32),Z5584,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2259 48),Z6422,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3147,Z7311,Z3147,Z3147⟩⟩,⟨⟨Z773,Z5171,Z773,Z773⟩,⟨Z1756,Z5812,Z1756,Z1756⟩,⟨(R u48 Z2404 48),(R Z6725 u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3572,Z7485,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z180,Z4737,Z7765,Z180⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z5329,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨Z1942,(R Z6070 u70 70),Z1942,Z1942⟩,⟨Z2678,(R Z6949 u70 70),Z2678,Z2678⟩⟩,⟨⟨Z398,Z4870,Z398,Z398⟩,⟨(R u89 Z1388 89),Z5478,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2130 u121 121),Z6272,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u122 Z2991 122),Z7129,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z628,Z5071,Z628,Z628⟩,⟨(R u32 Z1580 32),Z5702,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2308,Z6546,Z2308,Z2308⟩,⟨(R Z3234 u59 59),Z7369,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5200,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1798,Z5857,Z1798,Z1798⟩,⟨(R u112 Z2436 112),Z6784,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3680,Z7531,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4761,(R Z7836 u118 118),(R u65 Z238 65)⟩,⟨(R Z1195 u85 85),Z5369,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1993,Z6112,Z1993,Z1993⟩,⟨Z2795,(R Z6993 u70 70),Z2795,Z2795⟩⟩,⟨⟨Z501,Z4914,Z501,Z501⟩,⟨(R u32 Z1430 32),Z5522,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u122 Z2172 122),Z6320,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u123 Z3044 123),Z7205,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R Z667 u73 73),Z5104,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1643 96),Z5744,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2333,Z6588,Z2333,Z2333⟩,⟨Z3331,Z7414,Z3331,Z3331⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5229,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1839,Z5895,Z1839,Z1839⟩,⟨(R u112 Z2480 112),Z6808,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3762,Z7553,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3878,(R Z7607 u118 118),(R u65 Z69 65)⟩,⟨Z1025,Z5267,Z1025,Z1025⟩,⟨Z1873,Z5998,Z1873,Z1873⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6865,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z333,Z4800,Z333,Z333⟩,⟨(R u96 Z1241 96),Z5413,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2024,Z6156,Z2024,Z2024⟩,⟨Z2833,Z7039,Z2833,Z2833⟩⟩,⟨⟨Z546,Z4971,Z546,Z546⟩,⟨(R u89 Z1505 89),Z5562,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u123 Z2229 123),Z6378,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u57 Z3112 57),Z7282,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z737,Z5144,Z737,Z737⟩,⟨Z1712,Z5785,Z1712,Z1712⟩,⟨(R u112 Z2375 112),Z6658,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3456,Z7462,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z159,Z4236,Z7740,Z159⟩,⟨(R u21 Z1098 21),Z5306,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1920,(R Z6038 u70 70),Z1920,Z1920⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6918 u70 70),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z356,Z4820,Z356,Z356⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5460,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u112 Z2065 112),Z6220,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2890 u118 118),Z7089,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z590,Z5059,Z590,Z590⟩,⟨(R u96 Z1549 96),Z5603,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),(R Z6430 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3154 u121 121),Z7319,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5183,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1761,Z5823,Z1761,Z1761⟩,⟨(R u48 Z2408 48),Z6734,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3614,Z7494,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z184,Z4746,(R Z7777 u118 118),Z184⟩,⟨(R u21 Z1159 21),Z5335,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1951,(R Z6080 u70 70),Z1951,Z1951⟩,⟨(R u113 Z2719 113),(R Z6953 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z4875,Z459,Z459⟩,⟨(R u89 Z1397 89),Z5486,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2136,Z6280,Z2136,Z2136⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7133,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5083,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1600 96),Z5714,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2313,Z6556,Z2313,Z2313⟩,⟨Z3251,(R Z7391 u118 118),Z3251,Z3251⟩⟩,⟨⟨Z924,Z5208,Z924,Z924⟩,⟨Z1812,Z5863,Z1812,Z1812⟩,⟨(R u48 Z2461 48),(R Z6788 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3710,Z7535,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z263,Z4768,Z263,Z263⟩,⟨Z1199,Z5376,Z1199,Z1199⟩,⟨Z2002,Z6116,Z2002,Z2002⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7000 u70 70),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z505,Z4922,Z505,Z505⟩,⟨(R u96 Z1444 96),Z5537,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2184,Z6328,Z2184,Z2184⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7209,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z676,Z5110,Z676,Z676⟩,⟨(R u96 Z1647 96),Z5749,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2339,Z6604,Z2339,Z2339⟩,⟨Z3339,Z7419,Z3339,Z3339⟩⟩,⟨⟨Z979,Z5234,Z979,Z979⟩,⟨Z1846,Z5951,Z1846,Z1846⟩,⟨(R u112 Z2484 112),Z6812,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3828,Z7563,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3882,(R Z7613 u118 118),(R u65 Z116 65)⟩,⟨Z1036,Z5280,Z1036,Z1036⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6006,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2613 113),(R Z6874 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z341,Z4804,Z341,Z341⟩,⟨(R u96 Z1247 96),Z5417,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z6174,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2837,Z7055,Z2837,Z2837⟩⟩,⟨⟨Z558,Z5008,Z558,Z558⟩,⟨(R u32 Z1521 32),Z5573,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2233,Z6388,Z2233,Z2233⟩,⟨Z3121,Z7298,Z3121,Z3121⟩⟩,⟨⟨Z741,Z5148,Z741,Z741⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5791,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2385 112),(R Z6674 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3465,Z7468,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4512,Z7748,(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R u21 Z1103 21),Z5313,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1925,(R Z6046 u70 70),Z1925,Z1925⟩,⟨Z2670,(R Z6928 u70 70),Z2670,Z2670⟩⟩,⟨⟨Z366,Z4839,Z366,Z366⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5469,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u112 Z2073 112),Z6238,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z2983 122),Z7097,(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z612,Z5063,Z612,Z612⟩,⟨(R u96 Z1559 96),Z5658,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),Z6446,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3167,Z7325,Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5188,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,Z5834,Z1770,Z1770⟩,⟨(R u112 Z2428 112),Z6741,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3618,Z7500,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z188,Z4751,(R Z7790 u118 118),Z188⟩,⟨(R u21 Z1164 21),Z5339,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z1973 u70 70) u118 118),(R Z6088 u70 70),(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨Z2749,(R Z6961 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4901,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5499,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2164,Z6296,Z2164,Z2164⟩,⟨(R u123 Z3030 123),(R Z7153 u118 118),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z652,Z5092,Z652,Z652⟩,⟨(R u96 Z1604 96),Z5727,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2319,Z6572,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7402,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z932 u81 81),Z5217,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1817,Z5868,Z1817,Z1817⟩,⟨(R u112 Z2472 112),Z6796,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3724,(R Z7541 u118 118),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4775,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1210 32),Z5381,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2010,Z6132,Z2010,Z2010⟩,⟨Z2815,(R Z7008 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R Z509 u73 73),Z4931,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1452 96),Z5541,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2202,Z6336,Z2202,Z2202⟩,⟨(R (R Z3073 u58 58) u59 59),Z7217,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z680,Z5118,Z680,Z680⟩,⟨(R u96 Z1651 96),Z5758,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2343,(R Z6612 u118 118),Z2343,Z2343⟩,⟨Z3395,Z7446,Z3395,Z3395⟩⟩,⟨⟨(R Z986 u81 81),Z5247,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1851,Z5960,Z1851,Z1851⟩,⟨(R u113 Z2507 113),Z6840,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3858,Z7591,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3863,Z7598,(R u65 Z24 65)⟩,⟨Z999,Z5260,Z999,Z999⟩,⟨Z1860,Z5976,Z1860,Z1860⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6848,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z320,Z4783,Z320,Z320⟩,⟨(R u32 Z1219 32),Z5395,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2017,Z6142,Z2017,Z2017⟩,⟨Z2823,(R Z7018 u70 70),Z2823,Z2823⟩⟩,⟨⟨Z522,Z4938,Z522,Z522⟩,⟨Z1476,Z5550,Z1476,Z1476⟩,⟨Z2219,Z6362,Z2219,Z2219⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z7222 u118 118),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨(R Z719 u70 70),Z5137,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1656 96),Z5775,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2351 48),Z6632,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3436,Z7453,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,Z7622,(R u65 Z127 65)⟩,⟨Z1041,Z5290,Z1041,Z1041⟩,⟨Z1906,Z6016,Z1906,Z1906⟩,⟨Z2628,(R (R Z6896 u70 70) u118 118),Z2628,Z2628⟩⟩,⟨⟨Z348,Z4810,Z348,Z348⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5427,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2045 48),Z6198,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2843,(R Z7077 u118 118),Z2843,Z2843⟩⟩,⟨⟨(R Z564 u73 73),Z5042,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1532 32),Z5581,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),Z6416,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3141,Z7306,Z3141,Z3141⟩⟩,⟨⟨Z761,Z5160,Z761,Z761⟩,⟨Z1751,Z5807,Z1751,Z1751⟩,⟨(R u112 Z2390 112),Z6700,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3543,Z7478,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z177,Z4733,Z7758,Z177⟩,⟨(R (R Z1143 u85 85) u118 118),Z5324,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1936,(R Z6064 u70 70),Z1936,Z1936⟩,⟨Z2675,(R (R Z6941 u70 70) u118 118),Z2675,Z2675⟩⟩,⟨⟨Z385,Z4859,Z385,Z385⟩,⟨Z1377,Z5475,Z1377,Z1377⟩,⟨(R u57 Z2095 57),Z6262,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u122 Z2988 122),(R Z7102 u118 118),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z618,Z5068,Z618,Z618⟩,⟨(R u32 Z1576 32),Z5692,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2302,Z6540,Z2302,Z2302⟩,⟨(R Z3208 u118 118),Z7361,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5194,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5849,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2433 112),Z6765,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3658,(R Z7526 u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z193,Z4758,(R Z7823 u118 118),Z193⟩,⟨Z1191,Z5362,Z1191,Z1191⟩,⟨Z1988,Z6106,Z1988,Z1988⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R Z6966 u70 70) u118 118),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z498,Z4907,Z498,Z498⟩,⟨(R u32 Z1420 32),Z5505,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2169,Z6314,Z2169,Z2169⟩,⟨(R u123 Z3035 123),Z7196,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z664,Z5098,Z664,Z664⟩,⟨(R u32 Z1628 32),Z5738,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2330,(R Z6582 u118 118),Z2330,Z2330⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7407,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5225,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨Z1822,(R Z5879 u70 70),Z1822,Z1822⟩,⟨(R u112 Z2477 112),(R Z6801 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3759,Z7548,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3875,Z7604,(R u65 Z63 65)⟩,⟨Z1019,Z5264,Z1019,Z1019⟩,⟨Z1869,Z5992,Z1869,Z1869⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6859,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4791,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1235 96),Z5408,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,(R Z6150 u118 118),Z2021,Z2021⟩,⟨Z2830,(R (R Z7027 u70 70) u118 118),Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4960,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u89 Z1498 89),Z5558,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2226,Z6372,Z2226,Z2226⟩,⟨Z3108,(R Z7260 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z724,Z5141,Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5781,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2362 48),Z6640,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3452,Z7457,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z4200,Z7734,Z139⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5303,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1913,(R Z6032 u70 70),Z1913,Z1913⟩,⟨Z2648,(R Z6909 u70 70),Z2648,Z2648⟩⟩,⟨⟨Z352,Z4816,Z352,Z352⟩,⟨(R Z1333 u58 58),Z5455,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2058 112),(R Z6214 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2873,Z7086,Z2873,Z2873⟩⟩,⟨⟨Z569,Z5056,Z569,Z569⟩,⟨(R u96 Z1546 96),Z5585,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),Z6424,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3151,Z7312,Z3151,Z3151⟩⟩,⟨⟨Z774,Z5173,Z774,Z774⟩,⟨Z1757,Z5813,Z1757,Z1757⟩,⟨(R u48 Z2405 48),(R (R Z6726 u70 70) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3579,Z7491,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z181,Z4742,Z7769,Z181⟩,⟨(R (R Z1147 u70 70) u118 118),Z5330,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1943,(R Z6072 u70 70),Z1943,Z1943⟩,⟨Z2679,(R Z6950 u70 70),Z2679,Z2679⟩⟩,⟨⟨(R Z403 u70 70),Z4871,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u89 Z1389 89),Z5479,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6274 u118 118),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u122 Z2992 122),Z7130,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z634,Z5072,Z634,Z634⟩,⟨(R u32 Z1581 32),Z5704,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2310,Z6548,Z2310,Z2310⟩,⟨Z3235,(R Z7372 u118 118),Z3235,Z3235⟩⟩,⟨⟨Z920,Z5203,Z920,Z920⟩,⟨Z1799,Z5859,Z1799,Z1799⟩,⟨(R u112 Z2437 112),Z6785,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3684,Z7532,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4762,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1196 u85 85),Z5370,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1996,Z6113,Z1996,Z1996⟩,⟨Z2796,(R Z6994 u70 70),Z2796,Z2796⟩⟩,⟨⟨Z502,Z4915,Z502,Z502⟩,⟨(R u32 Z1431 32),Z5524,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 Z2176 122),Z6322,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u123 Z3045 123),Z7206,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨(R Z669 u73 73),Z5106,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1644 96),Z5745,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2334,Z6598,Z2334,Z2334⟩,⟨Z3333,Z7415,Z3333,Z3333⟩⟩,⟨⟨Z967,Z5230,Z967,Z967⟩,⟨Z1843,Z5919,Z1843,Z1843⟩,⟨(R u112 Z2481 112),Z6809,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3763,Z7556,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3879,Z7608,(R u65 Z70 65)⟩,⟨Z1028,Z5269,Z1028,Z1028⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z6000,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R u113 Z2604 113),(R Z6869 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z335,Z4801,Z335,Z335⟩,⟨(R u96 Z1242 96),Z5414,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2025,Z6166,Z2025,Z2025⟩,⟨Z2834,Z7040,Z2834,Z2834⟩⟩,⟨⟨Z548,Z4974,Z548,Z548⟩,⟨(R u89 Z1511 89),Z5563,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2230,Z6380,Z2230,Z2230⟩,⟨Z3115,(R Z7283 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z738,Z5145,Z738,Z738⟩,⟨Z1723,Z5786,Z1723,Z1723⟩,⟨(R u112 Z2376 112),Z6660,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3458,(R Z7463 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z160,Z4240,Z7742,Z160⟩,⟨(R u21 Z1100 21),Z5308,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1922,(R Z6040 u70 70),Z1922,Z1922⟩,⟨Z2660,(R Z6923 u70 70),Z2660,Z2660⟩⟩,⟨⟨Z357,Z4821,Z357,Z357⟩,⟨(R u89 Z1339 89),Z5462,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2067 112),Z6230,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2891,(R Z7090 u118 118),Z2891,Z2891⟩⟩,⟨⟨Z591,Z5060,Z591,Z591⟩,⟨(R u96 Z1556 96),Z5638,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),(R Z6432 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3156 u121 121),Z7322,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5184,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1762,Z5828,Z1762,Z1762⟩,⟨(R u48 Z2409 48),Z6735,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3615,Z7495,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z185,Z4747,Z7778,Z185⟩,⟨(R u21 Z1160 21),Z5336,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1955,(R (R Z6082 u70 70) u118 118),Z1955,Z1955⟩,⟨(R u113 Z2724 113),(R (R Z6954 u70 70) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z471,Z4878,Z471,Z471⟩,⟨(R u89 Z1398 89),Z5487,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2145,Z6290,Z2145,Z2145⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7136,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5087,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1601 96),Z5720,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2314,Z6566,Z2314,Z2314⟩,⟨(R u123 Z3255 123),Z7394,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z926,Z5211,Z926,Z926⟩,⟨Z1813,Z5864,Z1813,Z1813⟩,⟨(R u48 Z2466 48),Z6789,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3715,Z7538,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z267,Z4769,Z267,Z267⟩,⟨(R Z1200 u85 85),Z5377,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2004,Z6118,Z2004,Z2004⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7001 u70 70),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z506 u73 73),Z4923,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1445 96),Z5538,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,(R Z6330 u118 118),Z2189,Z2189⟩,⟨(R u123 (R Z3049 u121 121) 123),(R Z7210 u118 118),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z677,Z5111,Z677,Z677⟩,⟨(R u96 Z1648 96),Z5750,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2340,Z6606,Z2340,Z2340⟩,⟨Z3341,Z7422,Z3341,Z3341⟩⟩,⟨⟨(R Z983 u81 81),Z5236,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1847,(R Z5954 u70 70),Z1847,Z1847⟩,⟨(R u112 Z2485 112),(R Z6813 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3829,Z7588,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3883,Z7614,(R u65 Z117 65)⟩,⟨Z1037,Z5281,Z1037,Z1037⟩,⟨Z1899,Z6008,Z1899,Z1899⟩,⟨(R u113 Z2614 113),(R Z6887 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z342,Z4805,Z342,Z342⟩,⟨Z1250,Z5420,Z1250,Z1250⟩,⟨(R u48 Z2035 48),Z6176,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2838,Z7068,Z2838,Z2838⟩⟩,⟨⟨(R Z559 u73 73),Z5016,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1522 32),Z5574,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u123 Z2234 123),Z6398,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨(R u57 Z3124 57),Z7299,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z742,Z5152,Z742,Z742⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5792,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2386 112),(R Z6676 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3512,(R Z7469 u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4536,(R Z7749 u118 118),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u21 Z1105 21),Z5317,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1929,(R Z6048 u70 70),Z1929,Z1929⟩,⟨Z2671,(R Z6931 u70 70),Z2671,Z2671⟩⟩,⟨⟨Z372,Z4840,Z372,Z372⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5470,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u112 Z2074 112),Z6242,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z2984 122),Z7098,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z613,Z5064,Z613,Z613⟩,⟨(R u96 Z1560 96),Z5668,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),Z6448,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3179 u58 58),(R Z7327 u118 118),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5189,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5835,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2429 112),Z6742,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3619,Z7522,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z189,Z4753,(R Z7803 u118 118),Z189⟩,⟨Z1167,Z5351,Z1167,Z1167⟩,⟨(R (R Z1974 u70 70) u118 118),(R Z6098 u70 70),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨Z2750,(R Z6962 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4903,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5501,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨(R u122 Z2165 122),Z6298,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u123 Z3031 123),Z7154,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z653,Z5093,Z653,Z653⟩,⟨(R u96 Z1605 96),Z5728,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2326,Z6574,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7403,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z933 u81 81),Z5220,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1818,Z5869,Z1818,Z1818⟩,⟨(R u112 Z2473 112),Z6797,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3733,Z7542,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z300,Z4776,Z300,Z300⟩,⟨(R u32 Z1212 32),Z5386,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2013,Z6134,Z2013,Z2013⟩,⟨Z2817,(R Z7009 u70 70),Z2817,Z2817⟩⟩,⟨⟨(R Z510 u73 73),Z4932,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1456 96),Z5543,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2204,Z6346,Z2204,Z2204⟩,⟨(R (R Z3074 u58 58) u59 59),Z7218,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z689,Z5122,Z689,Z689⟩,⟨(R u96 Z1652 96),Z5759,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2344,Z6614,Z2344,Z2344⟩,⟨Z3397,Z7447,Z3397,Z3397⟩⟩,⟨⟨(R Z988 u81 81),Z5248,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1852,Z5964,Z1852,Z1852⟩,⟨(R u113 Z2509 113),Z6841,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3859,(R Z7592 u118 118),Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34221 ok34221)
