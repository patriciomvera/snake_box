import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s34474 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539321) (lf 8560181060790966075442) (lf 90117)) (node (lf 11611185293) (lf 9372080996614564446262) (lf 11611185293) (lf 11611185293)) (node (lf 1486237360290627594) (lf 141300532723782) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 1675407239156768820) (lf 747675611656667150) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 927837191354318991) (lf 1135009369000722467) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443154611) (lf 9298140914424935563348) (lf 16443154611) (lf 16443154611)) (node (lf 120410953392339) (lf 10067329046) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827243728959) (lf 7231871356900223533078) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 50029859659787) (lf 9298239962830412316700) (lf 50029859659787) (lf 50029859659787)) (node (lf 67623924949019) (lf 945844441829752844) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 15570157672) (lf 14564384981) (lf 14564384981)) (node (lf 3490077) (lf 9076545766473557393434) (lf 3490077) (lf 3490077))) (node (node (lf 29140078370853) (lf 8043744281021662281772) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548449) (lf 141297579819034) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 801717706868277260) (lf 1827025) (lf 1827025)) (node (lf 3539273) (lf 882795695105933348) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10134610055) (lf 783705503086960656) (lf 1098976173398786098) (lf 10134610055)) (node (lf 1450033) (lf 9298122885732774887482) (lf 1450033) (lf 1450033)) (node (lf 120960239378628) (lf 17247977580) (lf 120960239378628) (lf 120960239378628)) (node (lf 1684415537923153974) (lf 9076680867865308987406) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 14295441541) (lf 1144031961552699427) (lf 14295441541) (lf 14295441541)) (node (lf 93694038668630720082395158) (lf 9372063002007264231514) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 108862657576996) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105599) (lf 801723205231722518) (lf 2105599) (lf 2105599))) (node (node (lf 119859250970779) (lf 8855364983772758523934) (lf 119859250970779) (lf 119859250970779)) (node (lf 8389107771) (lf 747675612126429198) (lf 8389107771) (lf 8389107771)) (node (lf 8255135771) (lf 7231763265011608305676) (lf 8255135771) (lf 8255135771)) (node (lf 3408169) (lf 9002893898167406329882) (lf 3408169) (lf 3408169))) (node (node (lf 1324083581899038754) (lf 9371864819434403758126) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1459212463588810756) (lf 1157560355171254308) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 66528037642281) (lf 1044912086746726412) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391829) (lf 90168141660196) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42333143965709) (lf 837756396002107422) (lf 9003056050843736145988) (lf 42333143965709)) (node (lf 11879686289) (lf 9372062992111659581512) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378695822) (lf 127552744914956) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905775554793) (lf 1044913187063660558) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1252030385236410391) (lf 8043618164838932889616) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 135801968320663) (lf 10805788698) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 11141070886) (lf 65426781003847) (lf 65426781003847)) (node (lf 3416479) (lf 945838392502534166) (lf 3416479) (lf 3416479))) (node (node (lf 34636696870927) (lf 8043600163634562908200) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091037) (lf 725164212468531222) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 675616917301673996) (lf 14832853205) (lf 14832853205)) (node (lf 3277107) (lf 1044919783193903130) (lf 3277107) (lf 3277107))) (node (node (lf 10920724719606218145828) (lf 9371864822732938641460) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 118211393167559) (lf 91268123033638) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930637) (lf 9076473702282449567758) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342691) (lf 8560181054193896308774) (lf 3342691) (lf 3342691)))) (node (node (node (lf 7527046286980976582788) (lf 918829986595848227) (lf 1098987168515080262) (lf 7527046286980976582788)) (node (lf 12483739827) (lf 9372081008709192351820) (lf 12483739827) (lf 12483739827)) (node (lf 14027448521) (lf 9530359822) (lf 14027448521) (lf 14027448521)) (node (lf 1702428837122097210) (lf 8559982887014198624278) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 963870386419859607) (lf 9372026936926361485336) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120639529) (lf 2105454) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 135253084520516) (lf 135804116164759) (lf 135804116164759)) (node (lf 3211543) (lf 1107967979893473302) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843104918) (lf 8043744278822639026216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819292319) (lf 141297311399958) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 7305649320498383061004) (lf 6375989279) (lf 6375989279)) (node (lf 3506497) (lf 7748380198661611896868) (lf 3506497) (lf 3506497))) (node (node (lf 12550791341) (lf 8855364996966898057270) (lf 12550791341) (lf 12550791341)) (node (lf 128106595147973) (lf 1157560356110778418) (lf 128106595147973) (lf 128106595147973)) (node (lf 1974385) (lf 7231862345302922264590) (lf 1974385) (lf 1974385)) (node (lf 3457393) (lf 1098969576329019430) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3244411) (lf 9076689894855773044786) (lf 1106053)) (node (lf 61026049777679) (lf 8855355991966666555450) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 1157559258746617938) (lf 1679437) (lf 1679437)) (node (lf 136905641074869) (lf 8560090969007209201678) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10035389090458612408334) (lf 1080976068271767587) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12685058213) (lf 9150566962934502342742) (lf 12685058213) (lf 12685058213)) (node (lf 14631485651) (lf 107762474844186) (lf 14631485651) (lf 14631485651)) (node (lf 115457138711701987074490430) (lf 747680008763654166) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10404368998033204142090) (lf 7896026205547059920926) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12685107379) (lf 141296640294924) (lf 12685107379) (lf 12685107379)) (node (lf 14564368585) (lf 16375513196) (lf 14564368585) (lf 14564368585)) (node (lf 3178789) (lf 7748434236359582302234) (lf 3178789) (lf 3178789))) (node (node (lf 10773132750418740527108) (lf 9150666019036560490540) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 2105529) (lf 1157560354500165658) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 7748515293456293724172) (lf 1810641) (lf 1810641)) (node (lf 3260747) (lf 9002902910864219226148) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355901063) (lf 981863889644052496) (lf 1107983372787761202) (lf 13355901063)) (node (lf 7583703087) (lf 9298140900131284402234) (lf 7583703087) (lf 7583703087)) (node (lf 990906280989720716) (lf 1157560360539963508) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140204310192311) (lf 891790798793261070) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14295670941) (lf 1144034160575987747) (lf 14295670941) (lf 14295670941)) (node (lf 135802102669491) (lf 9372081028500401651824) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564368581) (lf 11006754852) (lf 14564368581) (lf 14564368581)) (node (lf 3162371) (lf 882787997585014806) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020239958042) (lf 9298140884738121613342) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4094009373) (lf 882794047180668942) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867162) (lf 639588120148426764) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522857) (lf 8560181047596826542106) (lf 3522857) (lf 3522857))) (node (node (lf 96218610196615) (lf 9371873826633658515502) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747289221) (lf 882796790993436705) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621361844068098088) (lf 76974002110476) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3375457) (lf 801732000385220646) (lf 3375457) (lf 3375457)))) (node (node (node (lf 86321394720901) (lf 981871586225446942) (lf 107760327704644) (lf 86321394720901)) (node (lf 16174686353) (lf 8043735291414593568844) (lf 16174686353) (lf 16174686353)) (node (lf 122059683840142) (lf 135249326424076) (lf 122059683840142) (lf 122059683840142)) (node (lf 9445854497302812360920) (lf 1098956382189502478) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 87421443301511) (lf 9371873810140984098832) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076626847213796245654) (lf 11141390374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 127555295051826) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 1044917584304865302) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798358) (lf 7379535391378320605224) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 1157516373765963798) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 7231817308207136849932) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 1044919784133427226) (lf 3424565) (lf 3424565))) (node (node (lf 101716168335525) (lf 9298140896832749518900) (lf 101716168335525) (lf 101716168335525)) (node (lf 117661570236615) (lf 1157559255793827878) (lf 117661570236615) (lf 117661570236615)) (node (lf 1639378441600868428) (lf 6567734522651896659982) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3178861) (lf 9076689888258703278118) (lf 3178861) (lf 3178861)))) (node (node (node (lf 43433863553039) (lf 1080959575597105187) (lf 1107994368172539974) (lf 43433863553039)) (node (lf 93091568025198314593337380) (lf 9298122896727891165262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948557) (lf 84672461881366) (lf 16174948557) (lf 16174948557)) (node (lf 68727732019293) (lf 9076491721079005593622) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10330573028833030774806) (lf 9371765730346996776988) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416639129) (lf 17248993398) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 13288439878) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326231) (lf 7748371185964799000602) (lf 3326231) (lf 3326231))) (node (node (lf 270367) (lf 9372026945722454507560) (lf 270367) (lf 270367)) (node (lf 17114325151) (lf 1157560354231730198) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 7305658327697637818380) (lf 17114587355) (lf 17114587355)) (node (lf 3195205) (lf 9002758795676143108132) (lf 3195205) (lf 3195205))) (node (node (lf 12483674284) (lf 8043744286519220420662) (lf 12483674284) (lf 12483674284)) (node (lf 128107668906181) (lf 141300398391364) (lf 128107668906181) (lf 128107668906181)) (node (lf 111225898279995991730552880) (lf 738668411596603406) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3178869) (lf 91267653287974) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 4630618117) (lf 3391869) (lf 945853785665323058) (lf 4630618117)) (node (lf 11879702695) (lf 8043708259921224646714) (lf 11879702695) (lf 11879702695)) (node (lf 7315497029) (lf 141302814310504) (lf 7315497029) (lf 7315497029)) (node (lf 138554908508340) (lf 9076599803072016171022) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 114910844559501) (lf 963883575726948387) (lf 114910844559501) (lf 114910844559501)) (node (lf 1499191) (lf 9298239994716249522262) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 10335649818) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153061708849987774) (lf 747680009703178262) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 102815008792731) (lf 9297996769550045495326) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 1157560353560641548) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564270233) (lf 999534) (lf 14564270233) (lf 14564270233)) (node (lf 3309861) (lf 9002812833374113513498) (lf 3309861) (lf 3309861))) (node (node (lf 99517413499013) (lf 7896026214343152943150) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445588753034933305504) (lf 747687706754334756) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 891789699281633292) (lf 2105561) (lf 2105561)) (node (lf 3490125) (lf 945846089083928612) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1812045835) (lf 1143997876691820568) (lf 891820485741428804) (lf 1812045835)) (node (lf 3288670225) (lf 8855355999663247949896) (lf 3288670225) (lf 3288670225)) (node (lf 5302181903) (lf 82472767504396) (lf 5302181903) (lf 5302181903)) (node (lf 136356019486902) (lf 891790799732785166) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 116560313417880) (lf 1144050653250650147) (lf 116560313417880) (lf 116560313417880)) (node (lf 105015642841239) (lf 17247862817) (lf 105015642841239) (lf 105015642841239)) (node (lf 16443416773) (lf 107763280150566) (lf 16443416773) (lf 16443416773)) (node (lf 3227907) (lf 882787998524538902) (lf 3227907) (lf 3227907))) (node (node (lf 14832345243) (lf 9372080983420424912926) (lf 14832345243) (lf 14832345243)) (node (lf 12685107373) (lf 1157540562485264398) (lf 12685107373) (lf 12685107373)) (node (lf 122060489244826) (lf 639588121087950860) (lf 122060489244826) (lf 122060489244826)) (node (lf 3359023) (lf 9076689881661633511450) (lf 3359023) (lf 3359023))) (node (node (lf 100067236446375) (lf 8855419035764380090414) (lf 100067236446375) (lf 100067236446375)) (node (lf 116561655931012) (lf 891803994342080550) (lf 116561655931012) (lf 116561655931012)) (node (lf 136905372803241) (lf 6567716508253387145230) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490145) (lf 7748515307749944885286) (lf 3490145) (lf 3490145)))) (node (node (node (lf 112710479126669) (lf 918826688060915747) (lf 945864780781600838) (lf 112710479126669)) (node (lf 1378131176279400482) (lf 8855419052257054507084) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436465169) (lf 90169483231246) (lf 5436465169) (lf 5436465169)) (node (lf 9445854496202495295672) (lf 1098956382592204814) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 118207768879239) (lf 9372080975723843518480) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655861) (lf 13288874054) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 135251876560946) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211535) (lf 82470754942998) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031895) (lf 7600959370658021179432) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228243487) (lf 891801246972297238) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 693631315676971020) (lf 14832738461) (lf 14832738461)) (node (lf 3473719) (lf 84670583504922) (lf 3473719) (lf 3473719))) (node (node (lf 128104984289445) (lf 8043618185729653817398) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 891810587452260385) (lf 1646665) (lf 1646665)) (node (lf 69826572574799) (lf 8559982882616152113166) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342701) (lf 945847188595556390) (lf 3342701) (lf 3342701)))) (node (node (node (lf 87420906365063) (lf 918833285130780707) (lf 115456909099090) (lf 87420906365063)) (node (lf 101716973740197) (lf 9298140911126400680014) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948497) (lf 107762206408726) (lf 16174948497) (lf 16174948497)) (node (lf 140754468896988) (lf 7305649325995941199894) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14563877015) (lf 9371846795140289593372) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 725162012774154252) (lf 16711622837) (lf 16711622837)) (node (lf 5973401673) (lf 13288554566) (lf 5973401673) (lf 5973401673)) (node (lf 3195163) (lf 9002749782979330211866) (lf 3195163) (lf 3195163))) (node (node (lf 1319071) (lf 9371765739143089799212) (lf 1319071) (lf 1319071)) (node (lf 96718788214909369626001440) (lf 1157516374034399258) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 9002758782482003574796) (lf 14967038111) (lf 14967038111)) (node (lf 3162439) (lf 7748434241857140441124) (lf 3162439) (lf 3162439))) (node (node (lf 59927477723149) (lf 8855419040162426601526) (lf 59927477723149) (lf 59927477723149)) (node (lf 1044953874296258756) (lf 107762945048644) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 140753663295664) (lf 7231871352502177021966) (lf 140753663295664) (lf 140753663295664)) (node (lf 3252619) (lf 7305793456577180106802) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 13221601413) (lf 3473791) (lf 1044932977467654194) (lf 13221601413)) (node (lf 11745419407) (lf 8043735281518988918842) (lf 11745419407) (lf 11745419407)) (node (lf 59928551661581) (lf 141302814425192) (lf 59928551661581) (lf 59928551661581)) (node (lf 69827109511223) (lf 8560172033800502018062) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10537345157) (lf 1144027563506122787) (lf 10537345157) (lf 10537345157)) (node (lf 65424633258023) (lf 9150666044325327929434) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368595) (lf 10335764506) (lf 14564368595) (lf 14564368595)) (node (lf 1056895) (lf 8560090973405255712790) (lf 1056895) (lf 1056895))) (node (node (lf 102265185861787) (lf 8855355976573503766558) (lf 102265185861787) (lf 102265185861787)) (node (lf 1548349) (lf 725164211931660302) (lf 1548349) (lf 1548349)) (node (lf 67626341195859) (lf 5682236762817187397644) (lf 67626341195859) (lf 67626341195859)) (node (lf 3260711) (lf 7748515301152875118618) (lf 3260711) (lf 3260711))) (node (node (lf 98967322140804) (lf 9150485876150976970798) (lf 98967322140804) (lf 98967322140804)) (node (lf 46734143692805) (lf 1157533966891794468) (lf 46734143692805) (lf 46734143692805)) (node (lf 9445732885817342951584) (lf 891789700221157388) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3227987) (lf 1044925281691566116) (lf 3227987) (lf 3227987)))) (node (node (node (lf 221195) (lf 1134992876326117404) (lf 945863681269973060) (lf 221195)) (node (lf 11879702697) (lf 9371873840927309676616) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929432590) (lf 97865930522636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528440393833) (lf 945833995261329422) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 30238650343447) (lf 8043564121643404345360) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 10805690382) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106587159) (lf 11140956198) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293443) (lf 9002902903167637831702) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939724) (lf 9150368779262130241576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058205) (lf 1157559254183215118) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 7231799293808627335180) (lf 6241820749) (lf 6241820749)) (node (lf 3506479) (lf 945840591525789722) (lf 3506479) (lf 3506479))) (node (node (lf 1384489) (lf 9372062977818008420398) (lf 1384489) (lf 1384489)) (node (lf 1468220762757857351) (lf 1157540564095877158) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136355549880488) (lf 8559964868217642598414) (lf 136355549880488) (lf 136355549880488)) (node (lf 3195235) (lf 9002893904764476096550) (lf 3195235) (lf 3195235)))) (node (node (node (lf 918820095555379332) (lf 927836086473162787) (lf 1044943972583931974) (lf 918820095555379332)) (node (lf 102266796671155) (lf 9298239989218691383372) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965257) (lf 108861181181966) (lf 7583965257) (lf 7583965257)) (node (lf 69827243499579) (lf 6567734527049943171094) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 118209782210711) (lf 8043699234030272217112) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639465) (lf 17248878696) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068499) (lf 127556503011396) (lf 135804653068499) (lf 135804653068499)) (node (lf 3408145) (lf 1107967979624972310) (lf 3408145) (lf 3408145))) (node (node (lf 122608365592731) (lf 7896134297435675148328) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 1044923634303172630) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 693631316616495116) (lf 8523604059) (lf 8523604059)) (node (lf 3375425) (lf 1098962979661971482) (lf 3375425) (lf 3375425))) (node (node (lf 1044931881915957412) (lf 9371846809433940754486) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57730333745221) (lf 1157552659529269298) (lf 57730333745221) (lf 57730333745221)) (node (lf 1648386740367253582) (lf 9076491716680959082510) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3309935) (lf 1044926380263669798) (lf 3309935) (lf 3309935)))) (node (node (node (lf 113811198828687) (lf 1144014369366392867) (lf 134148204118124) (lf 113811198828687)) (node (lf 12685058227) (lf 9372026966613175435342) (lf 12685058227) (lf 12685058227)) (node (lf 1522266157846528083) (lf 10067214358) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1153060609204125884) (lf 738672809643114518) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 32437673631771) (lf 8855401011470265925660) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 801729253753634828) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 134154512400466) (lf 8120901717) (lf 8120901717)) (node (lf 3326235) (lf 7748380193164053757978) (lf 3326235) (lf 3326235))) (node (node (lf 303139) (lf 7896134299634698403884) (lf 303139) (lf 303139)) (node (lf 1564833) (lf 945844442769276954) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 7305712370893166362636) (lf 761937) (lf 761937)) (node (lf 3293511) (lf 7305793448880598712356) (lf 3293511) (lf 3293511))) (node (node (lf 90673421238059478307602444) (lf 9298239977124063477814) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302231051) (lf 141300532609094) (lf 5302231051) (lf 5302231051)) (node (lf 68727597867061) (lf 747675610717143054) (lf 68727597867061) (lf 68727597867061)) (node (lf 3424633) (lf 882803390882021426) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 891810590002561074) (lf 286725)) (node (lf 12684992653) (lf 8043681238323460374586) (lf 12684992653) (lf 12684992653)) (node (lf 181424653697034) (lf 1157552661676752978) (lf 181424653697034) (lf 181424653697034)) (node (lf 1675405039931916340) (lf 7231925395697705566222) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 927837191354310790) (lf 1135017065582231587) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416622757) (lf 9372026969911710318676) (lf 12416622757) (lf 12416622757)) (node (lf 119861130461395) (lf 90170288537626) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827243663455) (lf 7305658333195195957270) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 50031738740763) (lf 9372026939125384740892) (lf 50031738740763) (lf 50031738740763)) (node (lf 11584834534455804051482) (lf 1157540562351046668) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564384969) (lf 134155988795496) (lf 14564384969) (lf 14564384969)) (node (lf 3359007) (lf 747682208726433818) (lf 3359007) (lf 3359007))) (node (node (lf 29139809902597) (lf 8855419034664868462636) (lf 29139809902597) (lf 29139809902597)) (node (lf 2105533) (lf 141297579835418) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 9076599801972504543244) (lf 2105567) (lf 2105567)) (node (lf 3162443) (lf 7748524313849688014884) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208351879) (lf 918813493921341456) (lf 1107983372787744818) (lf 11208351879)) (node (lf 3288719405) (lf 9371909862027747311674) (lf 3288719405) (lf 3288719405)) (node (lf 114362968211596) (lf 141303619682414) (lf 114362968211596) (lf 114362968211596)) (node (lf 1684412239320891446) (lf 882783600478027790) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14295670937) (lf 1080983764853276707) (lf 14295670937) (lf 14295670937)) (node (lf 93696104730989123407855654) (lf 9372081016405773746266) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916741) (lf 115459727441956) (lf 14295916741) (lf 14295916741)) (node (lf 2105597) (lf 7305793441184017317910) (lf 2105597) (lf 2105597))) (node (node (lf 1286173) (lf 9371873817837565493278) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 1157516373229092878) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439131) (lf 7305550241306580729868) (lf 121510733439131) (lf 121510733439131)) (node (lf 3424553) (lf 9076680874462378754074) (lf 3424553) (lf 3424553))) (node (node (lf 1324087979945549858) (lf 7896134300734210031662) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1459212463857246212) (lf 90168141053985) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 62129453998121) (lf 9003056020057410568204) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359063) (lf 1098968477220110372) (lf 3359063) (lf 3359063)))) (node (node (node (lf 42334217707533) (lf 918821190502735902) (lf 1044942873877610564) (lf 42334217707533)) (node (lf 16174686381) (lf 9372081006510169096264) (lf 16174686381) (lf 16174686381)) (node (lf 114363102445710) (lf 9396125708) (lf 114363102445710) (lf 114363102445710)) (node (lf 136905775456473) (lf 78072708431886) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1252047977422454807) (lf 9150485859658302554128) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 7010591510958326464662) (lf 10335821850) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 107764085456946) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 9002956946363166375958) (lf 3449251) (lf 3449251))) (node (node (lf 52228882915343) (lf 8855256902879259574312) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341815) (lf 1157509776696098838) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 6051225687487578062860) (lf 14832853197) (lf 14832853197)) (node (lf 3309875) (lf 1044919783328120858) (lf 3309875) (lf 3309875))) (node (node (lf 89464347826477860678582308) (lf 9298086853637220974644) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 113812943986823) (lf 141298385125414) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930605) (lf 675618017618608142) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178857) (lf 891803992932794406) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1171471) (lf 927837185984806947) (lf 1107994367904038982) (lf 1171471)) (node (lf 1482805) (lf 8043744299713359953998) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 134149948997646) (lf 16174948559) (lf 16174948559)) (node (lf 1702429936633724986) (lf 693636813235109910) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 963870386017198214) (lf 9372080980121890029592) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8120639513) (lf 16375881844) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 13154336836) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227927) (lf 6125057707475405668378) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843104910) (lf 8855419032465845207080) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325175) (lf 1098966829831716886) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 738667312084975628) (lf 8523603999) (lf 8523603999)) (node (lf 3522881) (lf 8560036937906308562980) (lf 3522881) (lf 3522881))) (node (node (lf 1433773) (lf 9150512902146787754038) (lf 1433773) (lf 1433773)) (node (lf 128107132035271) (lf 141299190546482) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856946281) (lf 7305649321597894688782) (lf 62129856946281) (lf 62129856946281)) (node (lf 3482023) (lf 91267653271590) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1097860) (lf 3277179) (lf 891810590942085170) (lf 1097860)) (node (lf 11142112670088899641358) (lf 9298077849736501100602) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436448837) (lf 1157560358258262098) (lf 5436448837) (lf 5436448837)) (node (lf 138555110105300) (lf 801718806245687310) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 10035389090458612408332) (lf 1117004865827602467) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 134702859460773) (lf 9298140915524447191126) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 108861986488346) (lf 1744981) (lf 1744981)) (node (lf 140204310257855) (lf 747680008897871894) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10404369013426501156891) (lf 9150404802561591132190) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916399648923) (lf 88520082178060) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885013) (lf 16509747308) (lf 16711885013) (lf 16711885013)) (node (lf 3195173) (lf 8560090975604278968346) (lf 3195173) (lf 3195173))) (node (node (lf 99517413531813) (lf 9298239971626505338924) (lf 99517413531813) (lf 99517413531813)) (node (lf 1450145) (lf 88521021800474) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 9076680866765797359628) (lf 2105565) (lf 2105565)) (node (lf 3293515) (lf 9076689887159191650340) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13356032135) (lf 1134986279256350736) (lf 97864723054642) (lf 13356032135)) (node (lf 3288703017) (lf 9371927876426256826426) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 141303619731572) (lf 1695823) (lf 1695823)) (node (lf 139654621749462) (lf 891790798927478798) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 14295670917) (lf 1135039055815114787) (lf 14295670917) (lf 14295670917)) (node (lf 101717107859607) (lf 9372081032898448162936) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443449557) (lf 135250937036836) (lf 16443449557) (lf 16443449557)) (node (lf 3187075) (lf 882787997719232534) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 9371927861033094037534) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107757) (lf 891801246435426318) (lf 8389107757) (lf 8389107757)) (node (lf 999920078253867162) (lf 639588120282644492) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375405) (lf 891797395863027738) (lf 3375405) (lf 3375405))) (node (node (lf 100616656707719) (lf 8043744282121173909550) (lf 100616656707719) (lf 100616656707719)) (node (lf 116561924391109) (lf 882796795087323174) (lf 116561924391109) (lf 116561924391109)) (node (lf 1621357445551554600) (lf 5682272792713718054926) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408225) (lf 801732000519438374) (lf 3408225) (lf 3408225)))) (node (node (node (lf 95117487743109) (lf 1080950779503992862) (lf 1107993268660912196) (lf 95117487743109)) (node (lf 1466419) (lf 9371900864724097204300) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 9396240396) (lf 1712209) (lf 1712209)) (node (lf 9445854497302812360888) (lf 1107963581578461198) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 100615985504407) (lf 8043744265628499492880) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 11946696754) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 11946262578) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178765) (lf 9003056025554968707094) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572614550798350) (lf 8043618178033072422952) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 801729254424723478) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 7305604284502109274124) (lf 16980353237) (lf 16980353237)) (node (lf 3359031) (lf 84669778198554) (lf 3359031) (lf 3359031))) (node (node (lf 128104447402149) (lf 9371927873127721943092) (lf 128104447402149) (lf 128104447402149)) (node (lf 113263121064070) (lf 1157560355305472038) (lf 113263121064070) (lf 113263121064070)) (node (lf 1639378441600868396) (lf 7231817309306648477710) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3244397) (lf 891803993872318502) (lf 3244397) (lf 3244397)))) (node (node (node (lf 43433863667727) (lf 1116988373152940067) (lf 1044950569519480914) (lf 43433863667727)) (node (lf 11363716799950966136882) (lf 9371909873022863589454) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027432081) (lf 90170020102166) (lf 14027432081) (lf 14027432081)) (node (lf 68727732019261) (lf 693636814174634006) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10330573028833030774806) (lf 8043618171436002656284) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622839) (lf 1319034) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 13288456262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3408153) (lf 8560027925209495666714) (lf 3408153) (lf 3408153))) (node (node (lf 270365) (lf 9298275998224501112872) (lf 270365) (lf 270365)) (node (lf 9371806279240076607646) (lf 88520753365014) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070879) (lf 7748380185467472363532) (lf 14967070879) (lf 14967070879)) (node (lf 3227973) (lf 9076545771971115532324) (lf 3227973) (lf 3227973))) (node (node (lf 1417261) (lf 8855401025763917086774) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 141300398407748) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 111225898279994892218925104) (lf 9076536752677232869390) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3277173) (lf 9076897053841562697766) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 4630814725) (lf 3416479) (lf 9002956961756329164850) (lf 4630814725)) (node (lf 11879702671) (lf 8855364999165921312826) (lf 11879702671) (lf 11879702671)) (node (lf 5167947789) (lf 141302814326888) (lf 5167947789) (lf 5167947789)) (node (lf 1135043461982617780) (lf 801718807185211406) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 792721505079378060) (lf 981897974504865827) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 31339772796967) (lf 9372026971011221946454) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262711230546) (lf 10335666202) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140754602934462) (lf 7231925400095752077334) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 120407194837147) (lf 9371783745845017919518) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325083) (lf 88520082276364) (lf 12819325083) (lf 12819325083)) (node (lf 16711884953) (lf 16375562356) (lf 16711884953) (lf 16711884953)) (node (lf 3326245) (lf 9076599809669085937690) (lf 3326245) (lf 3326245))) (node (node (lf 810742502202318980) (lf 9150404811357684154414) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1613893) (lf 1157516374705487908) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 891789699415851020) (lf 1777825) (lf 1777825)) (node (lf 3490127) (lf 945846089889234980) (lf 3490127) (lf 3490127)))) (node (node (node (lf 106507) (lf 711654505380560924) (lf 9002902928456405270596) (lf 106507)) (node (lf 7583703081) (lf 9371864833728054919240) (lf 7583703081) (lf 7583703081)) (node (lf 7449862223) (lf 84671790792716) (lf 7449862223) (lf 7449862223)) (node (lf 1144050661371592886) (lf 945833994321805326) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 116560313385092) (lf 1144052852273938467) (lf 116560313385092) (lf 116560313385092)) (node (lf 135802505322675) (lf 141303619682337) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406084) (lf 108862791794726) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3252619) (lf 7748524306153106620438) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186381) (lf 8855211866882985787432) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107357) (lf 1157552657113350158) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 5682272791614206427148) (lf 6241869909) (lf 6241869909)) (node (lf 3408175) (lf 891797396802551834) (lf 3408175) (lf 3408175))) (node (node (lf 95668787273862) (lf 9371927869829187059758) (lf 95668787273862) (lf 95668787273862)) (node (lf 116561924366468) (lf 1157533967026012198) (lf 116561924366468) (lf 116561924366468)) (node (lf 132506789159081) (lf 7231799294908138962958) (lf 132506789159081) (lf 132506789159081)) (node (lf 3514795) (lf 8560172046994641551398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112711552868493) (lf 981877083783626787) (lf 9002956972751445442630) (lf 112711552868493)) (node (lf 1378133375302656034) (lf 9298140910026889052236) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5436448841) (lf 91268994875406) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979483) (lf 1107963581846962190) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118209782161559) (lf 9371765728147973521432) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655849) (lf 17248600134) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 11946377266) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 1107967979624955926) (lf 3244303) (lf 3244303))) (node (node (lf 122606218076311) (lf 8043681228427855724584) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341871) (lf 1157533965952270358) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 693631315811188748) (lf 16980353181) (lf 16980353181)) (node (lf 3391803) (lf 1098962979259269146) (lf 3391803) (lf 3391803))) (node (node (lf 128105521160357) (lf 9297996782744185028662) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453701) (lf 891810591411847218) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574767) (lf 693632415188598798) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211631) (lf 9002956955159259398182) (lf 3211631) (lf 3211631)))) (node (node (node (lf 96216999387271) (lf 981883680853491747) (lf 9076897078030818508882) (lf 96216999387271)) (node (lf 12416622771) (lf 9371927887421373104206) (lf 12416622771) (lf 12416622771)) (node (lf 8855378520966094717072) (lf 108861718052886) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140754468896956) (lf 7748371183765775745046) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 14564139161) (lf 8855355975473992138780) (lf 14564139161) (lf 14564139161)) (node (lf 12416524441) (lf 725164211797442572) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 127557442535506) (lf 8120901719) (lf 8120901719)) (node (lf 3244315) (lf 9076536759274302636058) (lf 3244315) (lf 3244315))) (node (node (lf 1319069) (lf 8043618180232095678508) (lf 1319069) (lf 1319069)) (node (lf 1564861) (lf 882794047985975322) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 9076545758776975998988) (lf 17114587343) (lf 17114587343)) (node (lf 3211591) (lf 801730901007810596) (lf 3211591) (lf 3211591))) (node (node (lf 11068316686594672459788) (lf 9150566945342316298294) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1044953874766045382) (lf 1157540566243360838) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1153054011328954544) (lf 7305658328797149446158) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3277175) (lf 7748515314347014651954) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1351813) (lf 3506559) (lf 9003056040948131495986) (lf 1351813)) (node (lf 12819226767) (lf 8855392020763685584954) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114897932) (lf 17247879276) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528440148023) (lf 882783599538503694) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12147990681) (lf 981902372551442467) (lf 12147990681) (lf 12147990681)) (node (lf 65424633258007) (lf 9298239996915272777818) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510330785989) (lf 91270471270436) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056893) (lf 801723204292198422) (lf 1056893) (lf 1056893))) (node (node (lf 119857371906203) (lf 9298077834343338311710) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094124085) (lf 738668406630522894) (lf 4094124085) (lf 4094124085)) (node (lf 8255135827) (lf 6051171644292049518604) (lf 8255135827) (lf 8255135827)) (node (lf 3309863) (lf 8560172040397571784730) (lf 3309863) (lf 3309863))) (node (node (lf 98967590576260) (lf 7600977388355065577518) (lf 98967590576260) (lf 98967590576260)) (node (lf 46734412128261) (lf 141298250907684) (lf 46734412128261) (lf 46734412128261)) (node (lf 2900002) (lf 9002956940865608237068) (lf 2900002) (lf 2900002)) (node (lf 3277139) (lf 90167336337444) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1155085) (lf 774706000279396382) (lf 9076743947946906239044) (lf 1155085)) (node (lf 11879702673) (lf 8855419050058031251528) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 107761535320076) (lf 114912858267791) (lf 114912858267791)) (node (lf 113643749955258445950812216) (lf 1044913186124136462) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47830836387863) (lf 7896026197850478526480) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 17248141326) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254343) (lf 11140972582) (lf 65426915254343) (lf 65426915254343)) (node (lf 3318163) (lf 9076689879462610255894) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 7379517376979811090472) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 1107974028549603342) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 7305586270103599759372) (lf 8389369941) (lf 8389369941)) (node (lf 3162419) (lf 9002956948562189631514) (lf 3162419) (lf 3162419))) (node (node (lf 26940786663461) (lf 9372080992216517935150) (lf 26940786663461) (lf 26940786663461)) (node (lf 179225630408775) (lf 1157552658723962918) (lf 179225630408775) (lf 179225630408775)) (node (lf 131957033337000) (lf 675618016679084046) (lf 131957033337000) (lf 131957033337000)) (node (lf 3228003) (lf 9076680881059448520742) (lf 3228003) (lf 3228003)))) (node (node (node (lf 918828891648401540) (lf 981879282806915107) (lf 108859034009670) (lf 918828891648401540)) (node (lf 102266796671155) (lf 9372026965513663807564) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436416017) (lf 115458251046926) (lf 5436416017) (lf 5436416017)) (node (lf 1702429936701104218) (lf 7231817313704694988822) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 118209782145159) (lf 9371864807339775852568) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639449) (lf 1319020) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 13154222148) (lf 122609976631447) (lf 122609976631447)) (node (lf 3440913) (lf 82471560265750) (lf 3440913) (lf 3440913))) (node (node (lf 122606218043535) (lf 8855364989270316662824) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 1157552657650221078) (lf 12819325087) (lf 12819325087)) (node (lf 6376054863) (lf 6125057699778824273932) (lf 6376054863) (lf 6376054863)) (node (lf 3408193) (lf 1107970178916728858) (lf 3408193) (lf 3408193))) (node (node (lf 1044936279962468516) (lf 9298077847537477845046) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101532535098593321028) (lf 97867340283954) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1648386740367253550) (lf 693632416128122894) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3375473) (lf 1044926380397887526) (lf 3375473) (lf 3375473)))) (node (node (node (lf 783713206245908614) (lf 963872580610506787) (lf 135248118464620) (lf 783713206245908614)) (node (lf 134702859460787) (lf 9372062995410194464846) (lf 134702859460787) (lf 134702859460787)) (node (lf 185823237144659) (lf 10067230742) (lf 185823237144659) (lf 185823237144659)) (node (lf 2089087) (lf 9002749780780306956310) (lf 2089087) (lf 2089087))) (node (node (lf 50029859676187) (lf 8855419025868775440412) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064487963) (lf 882794047046451212) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901705) (lf 135254024044626) (lf 8120901705) (lf 8120901705)) (node (lf 3391773) (lf 747682207786909722) (lf 3391773) (lf 3391773))) (node (node (lf 319523) (lf 8855364991469339918380) (lf 319523) (lf 319523)) (node (lf 2105535) (lf 1157540563290570778) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 7748434228663000907788) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3342663) (lf 7748515306650433257508) (lf 3342663) (lf 3342663))) (node (node (lf 11879686309) (lf 9372026953419035902006) (lf 11879686309) (lf 11879686309)) (node (lf 6107537419) (lf 141300532625478) (lf 6107537419) (lf 6107537419)) (node (lf 66528305913909) (lf 747675610851360782) (lf 66528305913909) (lf 66528305913909)) (node (lf 3449251) (lf 9002893911361545863218) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286731) (lf 3195259) (lf 891810590136778802) (lf 286731)) (node (lf 846773498580074636) (lf 8855337977568157040698) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 181425459003402) (lf 141301337915474) (lf 181425459003402) (lf 181425459003402)) (node (lf 1675407238955171892) (lf 7305712371992677990414) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1187857) (lf 927853678659469347) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 9372081013107238862932) (lf 134702591025317) (lf 134702591025317)) (node (lf 14363033811) (lf 91269800181786) (lf 14363033811) (lf 14363033811)) (node (lf 69827243663423) (lf 7748380190965030502422) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 50031738707979) (lf 9372080982320913285148) (lf 50031738707979) (lf 50031738707979)) (node (lf 11585104751533025091634) (lf 1157552656979132428) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885015) (lf 135255500439656) (lf 16711885015) (lf 16711885015)) (node (lf 3490079) (lf 7231925402294775332890) (lf 3490079) (lf 3490079))) (node (node (lf 10773096719422698307588) (lf 9150566939844758159404) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1515697) (lf 1098966830100152346) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 801717707673583628) (lf 1826977) (lf 1826977)) (node (lf 3195211) (lf 891802893421166628) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355835527) (lf 927820693310300176) (lf 97864723038258) (lf 13355835527)) (node (lf 3288719401) (lf 8855419042361449857082) (lf 3288719401) (lf 3288719401)) (node (lf 120960239378572) (lf 141303753916526) (lf 120960239378572) (lf 120960239378572)) (node (lf 1684415537855774774) (lf 7748524301755060109326) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 12147990661) (lf 1117012562409111587) (lf 12147990661) (lf 12147990661)) (node (lf 101717107957927) (lf 9298276037806919712880) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416787) (lf 127554355527716) (lf 16443416787) (lf 16443416787)) (node (lf 2105593) (lf 7748515298953851863062) (lf 2105593) (lf 2105593))) (node (node (lf 10478020867438799962124) (lf 8043744273325080887326) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094074909) (lf 801729253887852558) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 7748272099076415275020) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457321) (lf 882790197547794458) (lf 3457321) (lf 3457321))) (node (node (lf 1324087980348203042) (lf 8043708253324154880046) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 117111747322053) (lf 90168611520548) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500509225) (lf 76973196804108) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424599) (lf 1107975676474867748) (lf 3424599) (lf 3424599)))) (node (node (node (lf 42334217805837) (lf 927828389891694622) (lf 1098986069003452484) (lf 42334217805837)) (node (lf 11879653521) (lf 8855365009061525962828) (lf 11879653521) (lf 11879653521)) (node (lf 122059751022734) (lf 9396142092) (lf 122059751022734) (lf 122059751022734)) (node (lf 136905775456441) (lf 1107963581578444814) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1252047979033067543) (lf 9371864802941729341456) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 9076653869361651925158) (lf 11007172644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 108863597101106) (lf 65426781003799) (lf 65426781003799)) (node (lf 3482023) (lf 9076743922658138800150) (lf 3482023) (lf 3482023))) (node (node (lf 34636696838159) (lf 9150404808059149271080) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341807) (lf 738678859641421846) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 6125012663782550487052) (lf 16980353243) (lf 16980353243)) (node (lf 3326259) (lf 9003056027753991962650) (lf 3326259) (lf 3326259))) (node (node (lf 10920940896786848227364) (lf 8855419039062914973748) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 118210990497927) (lf 91266847391777) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129722466349) (lf 6051225688587089690638) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211625) (lf 891803993067012134) (lf 3211625) (lf 3211625)))) (node (node (node (lf 25840603766799) (lf 963865983540641827) (lf 108859839332422) (lf 25840603766799)) (node (lf 64324987412517) (lf 8855401038958056620110) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448465) (lf 135249460641806) (lf 14027448465) (lf 14027448465)) (node (lf 2072701) (lf 693636813369327638) (lf 2072701) (lf 2072701))) (node (node (lf 963870386419851398) (lf 9371657643955939688476) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12416639157) (lf 17248977012) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 115462009143366) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277079) (lf 7231862351899992031258) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843072142) (lf 9150566937645734903848) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 1157559254720086038) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 9002749775282748817420) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 747687705345048612) (lf 3547567) (lf 3547567))) (node (node (lf 1532077) (lf 9298086854736732602422) (lf 1532077) (lf 1532077)) (node (lf 128107668906183) (lf 1157540566109143108) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856946257) (lf 7748371179367729233934) (lf 62129856946257) (lf 62129856946257)) (node (lf 3506545) (lf 1098969576329035814) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1089541) (lf 3309947) (lf 8560235103986494619698) (lf 1089541)) (node (lf 11142328850567662002214) (lf 9371864826031473524794) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7315529805) (lf 115459526443090) (lf 7315529805) (lf 7315529805)) (node (lf 138555110105268) (lf 801718806379905038) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 97316511015053) (lf 1135019264605519907) (lf 97316511015053) (lf 97316511015053)) (node (lf 16443154597) (lf 9371927891819419615318) (lf 16443154597) (lf 16443154597)) (node (lf 51132995625029) (lf 115459056353306) (lf 51132995625029) (lf 51132995625029)) (node (lf 140754603131102) (lf 9002758787979561713686) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 10404369013426366930954) (lf 9371765731446508404766) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685107355) (lf 141296640311308) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 999532) (lf 14564368537) (lf 14564368537)) (node (lf 3227941) (lf 801725403315453978) (lf 3227941) (lf 3227941))) (node (node (lf 95119098552453) (lf 9372026947921477763116) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105521) (lf 141297579933722) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 7748524300655548481548) (lf 1810593) (lf 1810593)) (node (lf 3342667) (lf 891802894360690724) (lf 3342667) (lf 3342667)))) (node (node (node (lf 891803995751956615) (lf 1143993478645309456) (lf 9076897060438632464434) (lf 891803995751956615)) (node (lf 3288702993) (lf 9150666026733141884986) (lf 3288702993) (lf 3288702993)) (node (lf 5436465223) (lf 141303753949302) (lf 5436465223) (lf 5436465223)) (node (lf 139654621749430) (lf 9002902898769591320590) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 98966516727940) (lf 1144046255204073507) (lf 98966516727940) (lf 98966516727940)) (node (lf 135802102669479) (lf 141300398063649) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 11006853156) (lf 134705007206597) (lf 134705007206597)) (node (lf 3195139) (lf 9002893895968383074326) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020239958028) (lf 9298239963929923944478) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8389107741) (lf 1157533965415399438) (lf 8389107741) (lf 8389107741)) (node (lf 122060556427418) (lf 9002650696090946486284) (lf 122060556427418) (lf 122060556427418)) (node (lf 3391789) (lf 891797395997245466) (lf 3391789) (lf 3391789))) (node (node (lf 100617059360903) (lf 9150548926545760272430) (lf 100617059360903) (lf 100617059360903)) (node (lf 954875284611965060) (lf 1157532867514368038) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1621361843598065704) (lf 6051207674188580175886) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3440993) (lf 801732001324744742) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112709673787525) (lf 1134993975837745182) (lf 8560235114981610897478) (lf 112709673787525)) (node (lf 32439284441139) (lf 9298122895628379537484) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 82472901722126) (lf 5436465225) (lf 5436465225)) (node (lf 9445854497302812229816) (lf 78073513754638) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118208171548823) (lf 9298239956233342550032) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 13154656324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 11946278962) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244301) (lf 9076843001849941131286) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614550765582) (lf 8855274917277769089064) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228309023) (lf 1157522970835828758) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 7748326142271943819276) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 1098962979259252762) (lf 3408183) (lf 3408183))) (node (node (lf 128104984289447) (lf 9372026952319524274228) (lf 128104984289447) (lf 128104984289447)) (node (lf 117661167575174) (lf 141298385240102) (lf 117661167575174) (lf 117661167575174)) (node (lf 1639371844329504812) (lf 7305604285601620901902) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3260781) (lf 8560235097389424853030) (lf 3260781) (lf 3260781)))) (node (node (node (lf 9961593097067841052682) (lf 1135002771930857507) (lf 1098993765584846930) (lf 9961593097067841052682)) (node (lf 11363716797751741530148) (lf 8855419053356566134862) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16174948553) (lf 91269531746326) (lf 16174948553) (lf 16174948553)) (node (lf 114852675792889672658288700) (lf 6125057705276382412822) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1261056277933719577) (lf 9297996768450533867548) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12416622761) (lf 2105466) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 134153707094086) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3424537) (lf 738675008532152346) (lf 3424537) (lf 3424537))) (node (node (lf 270361) (lf 9372062974519473537064) (lf 270361) (lf 270361)) (node (lf 516157) (lf 141297311498262) (lf 516157) (lf 516157)) (node (lf 14967038159) (lf 747674511205515276) (lf 14967038159) (lf 14967038159)) (node (lf 3293509) (lf 747687706284572708) (lf 3293509) (lf 3293509))) (node (node (lf 59927477723173) (lf 9150548930943806783542) (lf 59927477723173) (lf 59927477723173)) (node (lf 972891882211819716) (lf 1157559257807093828) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140753663492304) (lf 738668412401909774) (lf 140753663492304) (lf 140753663492304)) (node (lf 3309941) (lf 1098969576731738150) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1155205) (lf 3506557) (lf 9076743938051301589042) (lf 1155205)) (node (lf 97318524477583) (lf 9298086856935755857978) (lf 97318524477583) (lf 97318524477583)) (node (lf 7315628109) (lf 1157559260223012968) (lf 7315628109) (lf 7315628109)) (node (lf 2023543) (lf 7305793436785970806798) (lf 2023543) (lf 2023543))) (node (node (lf 936845490254913678) (lf 1080977167783411747) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 31339772698647) (lf 9298276023513268551766) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262711230532) (lf 134150754304026) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1153061708849987774) (lf 7305712376390724501526) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120409073885339) (lf 9150485867354883948574) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824091) (lf 725162012908371982) (lf 12550824091) (lf 12550824091)) (node (lf 1794139) (lf 16509780086) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 801725404254978074) (lf 3211559) (lf 3211559))) (node (node (lf 98967590600869) (lf 9371783754641110941742) (lf 98967590600869) (lf 98967590600869)) (node (lf 46734412161093) (lf 1157522971775352868) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 9002902897670079692812) (lf 2105553) (lf 2105553)) (node (lf 3162451) (lf 1044925280886259748) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1812062219) (lf 918820090991108124) (lf 9076689904751377694788) (lf 1812062219)) (node (lf 7583703057) (lf 8855365006862502707272) (lf 7583703057) (lf 7583703057)) (node (lf 7449731087) (lf 90169349013516) (lf 7449731087) (lf 7449731087)) (node (lf 139654554370230) (lf 945833994456023054) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 116560313417860) (lf 8043492064049366286352) (lf 116560313417860) (lf 116560313417860)) (node (lf 100617327796375) (lf 10805673996) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 115459861659686) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 891795196839772182) (lf 3260675) (lf 3260675))) (node (node (lf 12684861581) (lf 7379481348182792060968) (lf 12684861581) (lf 12684861581)) (node (lf 16980091067) (lf 88520216395790) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 6124994649384040972300) (lf 6241869901) (lf 6241869901)) (node (lf 3440943) (lf 8560235090792355086362) (lf 3440943) (lf 3440943))) (node (node (lf 100066833784966) (lf 9150666020136072118318) (lf 100066833784966) (lf 100066833784966)) (node (lf 1630279) (lf 945847186716147745) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 7305586271203111387150) (lf 136904835670185) (lf 136904835670185)) (node (lf 3539297) (lf 882796793678037030) (lf 3539297) (lf 3539297)))) (node (node (node (lf 112711552966797) (lf 1134999473395925027) (lf 9076743949046417866822) (lf 112711552966797)) (node (lf 1378133375436873762) (lf 9371927886321861476428) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 7583965261) (lf 97866064740366) (lf 7583965261) (lf 7583965261)) (node (lf 69827377979451) (lf 6051225692985136201750) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 100615985488007) (lf 8043618169236979400728) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655833) (lf 14094180434) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 108864805060676) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293455) (lf 82471560249366) (lf 3293455) (lf 3293455))) (node (node (lf 105014032031887) (lf 9371846801737359360040) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 945844442500841494) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 9002704739286475030540) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 1107970178648227866) (lf 3506491) (lf 3506491))) (node (node (lf 828759099802173604) (lf 8855337975369133785142) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 48933166964805) (lf 1157533967831318578) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856700463) (lf 693632415322816526) (lf 62129856700463) (lf 62129856700463)) (node (lf 3244399) (lf 9076743931454231822374) (lf 3244399) (lf 3244399)))) (node (node (node (lf 113809185431687) (lf 981884780365135907) (lf 1099005860212752488) (lf 113809185431687)) (node (lf 134702591025331) (lf 9150666037728258162766) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 115458787917846) (lf 1728595) (lf 1728595)) (node (lf 1153060609204125884) (lf 8560027923010472411158) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 972878685320454294) (lf 9371864809538799108124) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16711622825) (lf 738678858970333196) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 14093746258) (lf 5973401625) (lf 5973401625)) (node (lf 3277083) (lf 738675009471676442) (lf 3277083) (lf 3277083))) (node (node (lf 1319065) (lf 8043699245025388494892) (lf 1319065) (lf 1319065)) (node (lf 1564857) (lf 1157532866709061658) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 747674512145039372) (lf 14966972575) (lf 14966972575)) (node (lf 3227975) (lf 9076599815166644076580) (lf 3227975) (lf 3227975))) (node (node (lf 11068532865974057410596) (lf 9298140897932261146678) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1044953874766045380) (lf 1157552660871446598) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2007157) (lf 7748380186566983991310) (lf 2007157) (lf 2007157)) (node (lf 3309943) (lf 8560172053591711318066) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1613957) (lf 3539327) (lf 1044932978272960562) (lf 1613957)) (node (lf 105015105872015) (lf 8043744288718243676218) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 141303619682412) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826975031351) (lf 882783599672721422) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295474329) (lf 1080981565829988387) (lf 14295474329) (lf 14295474329)) (node (lf 34638307581975) (lf 9372026973210245202010) (lf 34638307581975) (lf 34638307581975)) (node (lf 134705007206611) (lf 97867541135396) (lf 134705007206611) (lf 134705007206611)) (node (lf 1056889) (lf 801723204426416150) (lf 1056889) (lf 1056889))) (node (node (lf 981886983952629915) (lf 9371864810638310735902) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124077) (lf 738668412871671822) (lf 4094124077) (lf 4094124077)) (node (lf 6107586587) (lf 6124958620587021942796) (lf 6107586587) (lf 6107586587)) (node (lf 3326247) (lf 882790196608270362) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 8043699246124900122670) (lf 1368103) (lf 1368103)) (node (lf 1459212463857270853) (lf 141298250924068) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1908841) (lf 945832895749701644) (lf 1908841) (lf 1908841)) (node (lf 3293523) (lf 1107975676206350372) (lf 3293523) (lf 3293523)))) (node (node (node (lf 42332338626565) (lf 783713199668355102) (lf 945863682075279428) (lf 42332338626565)) (node (lf 16174686383) (lf 9298239987019668127816) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 108861046964236) (lf 122609439662223) (lf 122609439662223)) (node (lf 113643749955258445145505848) (lf 1044913186258354190) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47832447000599) (lf 9150404794865009737744) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 17248206870) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470535) (lf 134151559610406) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326211) (lf 891795197779296278) (lf 3326211) (lf 3326211))) (node (node (lf 17044242358287) (lf 7600878305864728363048) (lf 17044242358287) (lf 17044242358287)) (node (lf 12684992669) (lf 1157560353694859278) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 7748308127873434304524) (lf 8389369933) (lf 8389369933)) (node (lf 3195187) (lf 9076743924857162055706) (lf 3195187) (lf 3195187))) (node (node (lf 31338833174565) (lf 9371765743541136310324) (lf 31338833174565) (lf 31338833174565)) (node (lf 179226167279687) (lf 91266713174049) (lf 179226167279687) (lf 179226167279687)) (node (lf 136355079848104) (lf 675618016813301774) (lf 136355079848104) (lf 136355079848104)) (node (lf 3260771) (lf 882796794617561126) (lf 3260771) (lf 3260771)))) (node (node (node (lf 918828892453732493) (lf 1080958476085461027) (lf 1107994367904022598) (lf 918828892453732493)) (node (lf 12215287987) (lf 9298276018015710412876) (lf 12215287987) (lf 12215287987)) (node (lf 7583965201) (lf 127552879132686) (lf 7583965201) (lf 7583965201)) (node (lf 1702429936701104186) (lf 7305604289999667413014) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 819742003801809030) (lf 8855419023669752184856) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8120639541) (lf 2105452) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 13154238532) (lf 135804116164807) (lf 135804116164807)) (node (lf 3457297) (lf 9076897045045469675542) (lf 3457297) (lf 3457297))) (node (node (lf 7010483411371519295630) (lf 9150512894450206359592) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 88520753250326) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 6567779557548658819084) (lf 6376054815) (lf 6376054815)) (node (lf 3440961) (lf 7231871364596804927524) (lf 3440961) (lf 3440961))) (node (node (lf 1044936280432255142) (lf 9371864823832450269238) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 114912455614661) (lf 141299190431794) (lf 114912455614661) (lf 114912455614661)) (node (lf 1648379043718479918) (lf 6125057700878335901710) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3408241) (lf 1044926381203193894) (lf 3408241) (lf 3408241)))) (node (node (node (lf 927828394321764486) (lf 981886979388424227) (lf 1108019656671527022) (lf 927828394321764486)) (node (lf 12148170917) (lf 9372081009808703979598) (lf 12148170917) (lf 12148170917)) (node (lf 185823505580115) (lf 134150485868566) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827243729007) (lf 9076536757075279380502) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 50031738724379) (lf 9298140883638609985564) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232307) (lf 1157532865769537548) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973286937) (lf 14093860946) (lf 5973286937) (lf 5973286937)) (node (lf 3440925) (lf 747682207921127450) (lf 3440925) (lf 3440925))) (node (node (lf 417827) (lf 9371873825534146887724) (lf 417827) (lf 417827)) (node (lf 1548473) (lf 1157552657918656538) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 8560090967907697573900) (lf 1827037) (lf 1827037)) (node (lf 3375433) (lf 882795694300626980) (lf 3375433) (lf 3375433))) (node (node (lf 11879686285) (lf 9298276005921082507318) (lf 11879686285) (lf 11879686285)) (node (lf 6107553803) (lf 1157559257941311558) (lf 6107553803) (lf 6107553803)) (node (lf 68727329169461) (lf 9002758783581515202574) (lf 68727329169461) (lf 68727329169461)) (node (lf 3473785) (lf 882803391687327794) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 141839281766404) (lf 3219847) (lf 9002902918560800620594) (lf 141839281766404)) (node (lf 1433647) (lf 8043699252721969889338) (lf 1433647) (lf 1433647)) (node (lf 181425459019786) (lf 141301337931858) (lf 181425459019786) (lf 181425459019786)) (node (lf 139104933028021) (lf 7748434229762512535566) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907429036952849072140) (lf 981896874993221667) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443187381) (lf 8855419057754612645974) (lf 16443187381) (lf 16443187381)) (node (lf 14631469267) (lf 97866870046746) (lf 14631469267) (lf 14631469267)) (node (lf 69826975227999) (lf 8560036930209727168534) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10404224882845128286218) (lf 8043564129339985739806) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 11585104751533025091610) (lf 88520082161676) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384921) (lf 15570255976) (lf 14564384921) (lf 14564384921)) (node (lf 3522847) (lf 7305712378589747757082) (lf 3522847) (lf 3522847))) (node (node (lf 10773132748219717271556) (lf 9298140892434703007788) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1515681) (lf 1157559254988521498) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 7305793435686459179020) (lf 1810649) (lf 1810649)) (node (lf 3244363) (lf 891802893555384356) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208417415) (lf 963849490866135056) (lf 1098976173398802482) (lf 11208417415)) (node (lf 3288719377) (lf 9150566947541339553850) (lf 3288719377) (lf 3288719377)) (node (lf 120960037978252) (lf 17247977582) (lf 120960037978252) (lf 120960037978252)) (node (lf 136905775308983) (lf 8560181040999756775438) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14295474309) (lf 1135026961187029027) (lf 14295474309) (lf 14295474309)) (node (lf 101717107957911) (lf 9372063014101892137072) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 11006738468) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105585) (lf 8560172038198548529174) (lf 2105585) (lf 2105585))) (node (node (lf 10478164982626875817996) (lf 8855419026968287068190) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8389107765) (lf 1157522970298957838) (lf 8389107765) (lf 8389107765)) (node (lf 122060556427474) (lf 8559928838321111941132) (lf 122060556427474) (lf 122060556427474)) (node (lf 3506473) (lf 7748524308352129875994) (lf 3506473) (lf 3506473))) (node (node (lf 100617059377319) (lf 9150512897748741242926) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111478853765) (lf 1157522971909570598) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361844068098120) (lf 1107962482066817036) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3318163) (lf 7231925408891845099558) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000834017453136196747268) (lf 963857187447529502) (lf 1107993268392411204) (lf 81000834017453136196747268)) (node (lf 16174686377) (lf 9298086866831360507980) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378695822) (lf 134149814779916) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905641238745) (lf 78073513738254) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1252047979033116695) (lf 8043708236831480463376) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9076653869361651925142) (lf 17248321572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65427317907527) (lf 115460666966066) (lf 65427317907527) (lf 65427317907527)) (node (lf 3514795) (lf 945838393307840534) (lf 3514795) (lf 3514795))) (node (node (lf 52231030431767) (lf 9371765736944066543656) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228341791) (lf 747686058896179222) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 6567734521552385032204) (lf 14832853149) (lf 14832853149)) (node (lf 3391797) (lf 9076843004048964386842) (lf 3391797) (lf 3391797))) (node (node (lf 97318121824421) (lf 9150566944242804670516) (lf 97318121824421) (lf 97318121824421)) (node (lf 118211393151111) (lf 141298385141798) (lf 118211393151111) (lf 118211393151111)) (node (lf 68726792233005) (lf 6125012664882062114830) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309929) (lf 9002902911963730853926) (lf 3309929) (lf 3309929)))) (node (node (node (lf 43432789811215) (lf 981880382318559267) (lf 9076897071433748742214) (lf 43432789811215)) (node (lf 11363464596172608782372) (lf 9150548944137946316878) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027432137) (lf 9530458126) (lf 14027432137) (lf 14027432137)) (node (lf 68727732084845) (lf 9002704744784033169430) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1253401) (lf 8043555121041219354652) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 16510099574) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 127556637229126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293463) (lf 7305649328194964455450) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 9298239969427482083368) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 1107974029086474262) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 7231871351402665394188) (lf 14967070927) (lf 14967070927)) (node (lf 3178821) (lf 747687705479266340) (lf 3178821) (lf 3178821))) (node (node (lf 1532079) (lf 9371900852629469298742) (lf 1532079) (lf 1532079)) (node (lf 128107132035269) (lf 1157552660737228868) (lf 128107132035269) (lf 128107132035269)) (node (lf 111225898279995991998988336) (lf 738668411462385678) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3539313) (lf 1107976775717994534) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 2483134469) (lf 3342715) (lf 945853785531105330) (lf 2483134469)) (node (lf 11142328850567662002190) (lf 7896134307331279798330) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 6241755205) (lf 141301338030162) (lf 6241755205) (lf 6241755205)) (node (lf 136355885252788) (lf 9002812826777043746830) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 114908697059469) (lf 1144026463994478627) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857885867424759972) (lf 9150666042126304673878) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327672045651) (lf 127553684439066) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754603131070) (lf 9076545764274534137878) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 10404369013426501148682) (lf 8043618172535514284062) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325107) (lf 1157559254048997388) (lf 12819325107) (lf 12819325107)) (node (lf 16711885001) (lf 16509747310) (lf 16711885001) (lf 16711885001)) (node (lf 3260709) (lf 801725403449671706) (lf 3260709) (lf 3260709))) (node (node (lf 99517145063557) (lf 9372080991117006307372) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105505) (lf 747687700647411745) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 8560181039900245147660) (lf 1777873) (lf 1777873)) (node (lf 3457357) (lf 945846088949710884) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1006739467) (lf 981868287690563608) (lf 891820485607211076) (lf 1006739467)) (node (lf 7583703085) (lf 9298239979323086733370) (lf 7583703085) (lf 7583703085)) (node (lf 7449731143) (lf 78074720927756) (lf 7449731143) (lf 7449731143)) (node (lf 1144050661371592886) (lf 9076689875064563744782) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 116558702772356) (lf 1135043453861691427) (lf 116558702772356) (lf 116558702772356)) (node (lf 105015642841255) (lf 141301337702433) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832804037) (lf 97867675353126) (lf 14832804037) (lf 14832804037)) (node (lf 3219847) (lf 9076680872263355498518) (lf 3219847) (lf 3219847))) (node (node (lf 10537361549) (lf 9372026940224896368670) (lf 10537361549) (lf 10537361549)) (node (lf 12685107381) (lf 945844441963970574) (lf 12685107381) (lf 12685107381)) (node (lf 120960977617050) (lf 9076437672385918910476) (lf 120960977617050) (lf 120960977617050)) (node (lf 3440941) (lf 9002902905366661087258) (lf 3440941) (lf 3440941))) (node (node (lf 819750800968704134) (lf 9371909855430677545006) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 112163609419908) (lf 891803990382395425) (lf 112163609419908) (lf 112163609419908)) (node (lf 136905372803273) (lf 6124994650483552600078) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473761) (lf 7305793449980110340134) (lf 3473761) (lf 3473761)))) (node (node (node (lf 95118293082253) (lf 1144001175226703902) (lf 945864780647383110) (lf 95118293082253)) (node (lf 11289668611578937106466) (lf 9371909871923351961676) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 7583965263) (lf 84671925010446) (lf 7583965263) (lf 7583965263)) (node (lf 9445854497302006923448) (lf 9076897040647423164430) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 100615582834823) (lf 9372026932528314974224) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515577) (lf 17248583748) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 134152364916786) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326221) (lf 1044917585110171670) (lf 3326221) (lf 3326221))) (node (node (lf 87421577519247) (lf 9150422822457658785832) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341879) (lf 882794047717539862) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 8559982881516640485388) (lf 16980353229) (lf 16980353229)) (node (lf 3424567) (lf 1107970178648211482) (lf 3424567) (lf 3424567))) (node (node (lf 128105521160359) (lf 9372080995515052818484) (lf 128105521160359) (lf 128105521160359)) (node (lf 117661570228358) (lf 1157532868319674418) (lf 117661570228358) (lf 117661570228358)) (node (lf 1639378441399271468) (lf 7748326143371455447054) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3309933) (lf 945847188461338662) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9961593105864873598986) (lf 1144009971319816227) (lf 1108000964973805650) (lf 9961593105864873598986)) (node (lf 11363716799950966136868) (lf 9150566958536455831630) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027399313) (lf 97866601611286) (lf 14027399313) (lf 14027399313)) (node (lf 114852675792886373586534460) (lf 7231862349700968775702) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416393367) (lf 9371783744745506291740) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 725157614727577612) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 135253218738246) (lf 5973401685) (lf 5973401685)) (node (lf 3490073) (lf 738675008666370074) (lf 3490073) (lf 3490073))) (node (node (lf 270353) (lf 9372080988917983051816) (lf 270353) (lf 270353)) (node (lf 499761) (lf 747686059164614682) (lf 499761) (lf 499761)) (node (lf 17114587351) (lf 747674511339733004) (lf 17114587351) (lf 17114587351)) (node (lf 3342661) (lf 7231925407792333471780) (lf 3342661) (lf 3342661))) (node (node (lf 59926403915789) (lf 9298122883533751631926) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 1157560357318737988) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140753663492272) (lf 6567788565847425204238) (lf 140753663492272) (lf 140753663492272)) (node (lf 3211639) (lf 1107976775986495526) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 11074117765) (lf 3383707) (lf 945853786470629426) (lf 11074117765)) (node (lf 12819226791) (lf 9371873833230728282170) (lf 12819226791) (lf 12819226791)) (node (lf 7315496973) (lf 1157560359734657128) (lf 7315496973) (lf 7315496973)) (node (lf 69827109511255) (lf 7748515294555805351950) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 936845490254913676) (lf 1135020364117164067) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 30239992635415) (lf 9372081014206750490710) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 135250265948186) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105473) (lf 7748434234160559046678) (lf 2105473) (lf 2105473))) (node (node (lf 120409073901723) (lf 8043699237328807100446) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221082) (lf 1157507577135939598) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8255152219) (lf 5534662810227242549260) (lf 8255152219) (lf 8255152219)) (node (lf 3227943) (lf 7305793443383040573466) (lf 3227943) (lf 3227943))) (node (node (lf 94569275629700) (lf 8855337970971087274030) (lf 94569275629700) (lf 94569275629700)) (node (lf 42336097181701) (lf 882795697723179044) (lf 42336097181701) (lf 42336097181701)) (node (lf 1712289) (lf 9076689873965052117004) (lf 1712289) (lf 1712289)) (node (lf 3195219) (lf 9076843009546522525732) (lf 3195219) (lf 3195219)))) (node (node (node (lf 122891) (lf 981870486713819164) (lf 891820486546735172) (lf 122891)) (node (lf 11879702701) (lf 9150512912042392404040) (lf 11879702701) (lf 11879702701)) (node (lf 61028197523471) (lf 91268860657676) (lf 61028197523471) (lf 61028197523471)) (node (lf 2039929) (lf 9076743918260092289038) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 8043555114444149587984) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 17248124940) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587207) (lf 127554489745446) (lf 48934106587207) (lf 48934106587207)) (node (lf 3285391) (lf 891795196973989910) (lf 3285391) (lf 3285391))) (node (node (lf 14832345229) (lf 8855220874082240544808) (lf 14832345229) (lf 14832345229)) (node (lf 12685058221) (lf 141296774529038) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 6567716507153875517452) (lf 6241869853) (lf 6241869853)) (node (lf 3457327) (lf 945840591391571994) (lf 3457327) (lf 3457327))) (node (node (lf 100067236438150) (lf 9298239972726016966702) (lf 100067236438150) (lf 100067236438150)) (node (lf 47834058006599) (lf 945847189870624806) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355549880520) (lf 7748308128972945932302) (lf 136355549880520) (lf 136355549880520)) (node (lf 3162467) (lf 882796793812254758) (lf 3162467) (lf 3162467)))) (node (node (node (lf 774704907479523460) (lf 918828887084204067) (lf 945864781586907206) (lf 774704907479523460)) (node (lf 102816619602099) (lf 9150666036628746534988) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448785) (lf 107761669537806) (lf 5436448785) (lf 5436448785)) (node (lf 68727731871803) (lf 6125012669280108625942) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 118208171532423) (lf 9371846792941266337816) (lf 118208171532423) (lf 118208171532423)) (node (lf 8120639543) (lf 17248698450) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631495) (lf 115461874925636) (lf 122609976631495) (lf 122609976631495)) (node (lf 3375377) (lf 1098960780236013590) (lf 3375377) (lf 3375377))) (node (node (lf 122606218076303) (lf 9371864816135868874792) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325111) (lf 1157540563022135318) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 9076491715581447454732) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 84670583521306) (lf 3350935) (lf 3350935))) (node (node (lf 8560118009301034123428) (lf 9150485880549023481910) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259987013) (lf 1157540564901183538) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438094895) (lf 9002704740385986658318) (lf 69826438094895) (lf 69826438094895)) (node (lf 3285391) (lf 945847189400862758) (lf 3285391) (lf 3285391)))) (node (node (node (lf 96217938927759) (lf 1135007169977434147) (lf 1099005860615454824) (lf 96217938927759)) (node (lf 103915996995749) (lf 9298239990318203011150) (lf 103915996995749) (lf 103915996995749)) (node (lf 50033618231379) (lf 127553416003606) (lf 50033618231379) (lf 50033618231379)) (node (lf 140754468700348) (lf 738672809508896790) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1269787) (lf 9371873816738053865500) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 747686058225090572) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 14093762642) (lf 5973385289) (lf 5973385289)) (node (lf 3293467) (lf 7231871359099246788634) (lf 3293467) (lf 3293467))) (node (node (lf 1319057) (lf 9371864818334892130348) (lf 1319057) (lf 1319057)) (node (lf 1564849) (lf 1157533966220705818) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 7231925394598193938444) (lf 17114587295) (lf 17114587295)) (node (lf 3260743) (lf 801730901813116964) (lf 3260743) (lf 3260743))) (node (node (lf 11068532865974057410572) (lf 9150666024534118629430) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 6107553869) (lf 108862456561734) (lf 6107553869) (lf 6107553869)) (node (lf 68727597867093) (lf 8560036925811680657422) (lf 68727597867093) (lf 68727597867093)) (node (lf 3408249) (lf 882803390747803698) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 13221798021) (lf 711647908310794256) (lf 97863917731890) (lf 13221798021)) (node (lf 855780697969049742) (lf 8855401027962940342330) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793800333) (lf 141303753916524) (lf 121509793800333) (lf 121509793800333)) (node (lf 1684415537923154006) (lf 9002893891570336563214) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 12147957893) (lf 1135024762163740707) (lf 12147957893) (lf 12147957893)) (node (lf 65424633159703) (lf 9298276025712291807322) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804051) (lf 107763145932836) (lf 14832804051) (lf 14832804051)) (node (lf 1056881) (lf 9002812831175090257942) (lf 1056881) (lf 1056881))) (node (node (lf 119859250954395) (lf 8043708244528061857822) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094124061) (lf 747686058359308302) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694811) (lf 6567680478356856487948) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375401) (lf 882790196742488090) (lf 3375401) (lf 3375401))) (node (node (lf 10846928735012546469922) (lf 9298077843139431333934) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1459208065542299652) (lf 1157559255659610148) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 66528037642313) (lf 1044912086612508684) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342675) (lf 1107975676206366756) (lf 3342675) (lf 3342675)))) (node (node (node (lf 24740957921293) (lf 810734797835231262) (lf 1044942873072304196) (lf 24740957921293)) (node (lf 11879686313) (lf 9372026963314640552008) (lf 11879686313) (lf 11879686313)) (node (lf 122059751022790) (lf 115458116829196) (lf 122059751022790) (lf 122059751022790)) (node (lf 113643749955257345633878072) (lf 9076842997451894620174) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47832447049751) (lf 9371765723749927010320) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322647) (lf 10335035418) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641470487) (lf 135251071254566) (lf 52232641470487) (lf 52232641470487)) (node (lf 3350935) (lf 945838392368316438) (lf 3350935) (lf 3350935))) (node (node (lf 34636696870935) (lf 7896026211044618059816) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091053) (lf 141296774627342) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 675616917167456268) (lf 8389369885) (lf 8389369885)) (node (lf 3227955) (lf 945840592331096090) (lf 3227955) (lf 3227955))) (node (node (lf 57727112241189) (lf 8043618184630142189620) (lf 57727112241189) (lf 57727112241189)) (node (lf 179226167328839) (lf 91270270517286) (lf 179226167328839) (lf 179226167328839)) (node (lf 1117024664621220008) (lf 9002686725987477143566) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3309923) (lf 7748524314949199642662) (lf 3309923) (lf 3309923)))) (node (node (node (lf 918828892453707908) (lf 1135001672419213347) (lf 108859839316038) (lf 918828892453707908)) (node (lf 12483723443) (lf 9372062994310682837068) (lf 12483723443) (lf 12483723443)) (node (lf 14027448525) (lf 9530343438) (lf 14027448525) (lf 14027448525)) (node (lf 13946306041455445753914) (lf 7748326147769501958166) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 963857191877664902) (lf 9298239960631389061144) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825541145) (lf 1319022) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 134153572876356) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490065) (lf 1098960780638715926) (lf 3490065) (lf 3490065))) (node (node (lf 8191075032088930599054) (lf 9371873823335123632168) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292335) (lf 88520753266710) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 7231862344203410636812) (lf 8523604047) (lf 8523604047)) (node (lf 3473729) (lf 7305658340891777351716) (lf 3473729) (lf 3473729))) (node (node (lf 1044936280432255140) (lf 7896134305132256542774) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 119310502125765) (lf 141299190448178) (lf 119310502125765) (lf 119310502125765)) (node (lf 1648386740299874350) (lf 6567779558648170446862) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3441009) (lf 91266847965222) (lf 3441009) (lf 3441009)))) (node (node (node (lf 927837190414786694) (lf 1080966172666970147) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 134702322573477) (lf 8855419056655101018196) (lf 134702322573477) (lf 134702322573477)) (node (lf 185823505596499) (lf 135249997512726) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827243728991) (lf 738672810448420886) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 32437673615371) (lf 9371927859933582409756) (lf 32437673615371) (lf 32437673615371)) (node (lf 67624193450035) (lf 891801246301208588) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901657) (lf 15570141288) (lf 8120901657) (lf 8120901657)) (node (lf 3473693) (lf 9002758790178584969242) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 8043735273822407524396) (lf 1351717) (lf 1351717)) (node (lf 1548465) (lf 88521021685786) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 801717706734059532) (lf 1827033) (lf 1827033)) (node (lf 3457353) (lf 9076680879959936892964) (lf 3457353) (lf 3457353))) (node (node (lf 12684992677) (lf 9372062982216054931510) (lf 12684992677) (lf 12684992677)) (node (lf 181425459019852) (lf 1157560357452955718) (lf 181425459019852) (lf 181425459019852)) (node (lf 1675407239156768852) (lf 9076545759876487626766) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3506553) (lf 7748524321546269409330) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p34474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c42e18c1d23e317e48f851ef8d4e1a948ed85b723dd022e01d86a10d4e27ec35289ff23b627642cf84fb08b21a5c171863f0ff21b0c0a1816d0db623a402788bf046a022a0a1c03b0d421a9c4fd86a513fe476c4ec859f09f61a8c50086970cde050c2e088bf00a627728f7c5f513ce1a8435389fb0d4a27fc8ed89d90b3e13ec3518a010b2a162c60885c30b8225c44ee91ef085200ec0298055117e23a40a182e305ba234c8f8c0a3137947be25889e6a3db00741d851eb803a0eca8f4c5b907e9479e014800aa3cb1a94351860a921b005400541438d461a84500832d0a7e1a9c4fd845d046a05bc35289ff0d2e0e3c31f87f70ff21b0436186fb0db61eb409580870af603dc0a18063236224328f1c5e31845478604586db23bf1b0c37680ec828f02dc35186a114021a5c2c1838f06f614fc196857b02560dc40a380f702c224328edc6a10d4e27ec3518a010b2a162c56e85c30b8225c44ee89e723b610a401d805300aa22fc474816f046a14fc19691d70db21b0437d812ca3bb009c00549e78d421a944ff89e70d4628042fb860b15c9475e01d8053117e05bc8eb51db8d421a9c4fd86a314020e944ee91d98b822b728ebc45d0115460611a845d0bd519be196853f0c7e19bc3fb88131021124e2fb84f90a7618fc24991810fed475638891d38f4e1db28e8c6a50d46473e146860ca39b12c430551cb8a7e04b28e4c59b0ece200c3db51c787060dec18b51c5806e100a8e1cc01085e309a8e0c47f0f37001c3cd87d70d6946fe0a7811aa37b43c40d25119814e046a38ec71d22320ef28ddc29721bd46e626f83cea36f00a41e751b5847e062c0ea51a788ce469a8d9d189025946c61bd858302c546be2b38444a30715ec8c18494a35b1d1c13751ab834e087a199c17306660d5c1c851a9896202ca8d3c3a507d9464e2b391a1232517ce353846d0be52bf657d8afd072146962c185850721468e35385f2a34315042a183b2a33f1d6c1b8519d8bc617728c9c461232616628cdc42100b146662c8857f0d25465e0db81d4a32b06a410f519387be11028c8c3c30015463e11c81e8a31b1b243da518b8d861fe28c4c57b0df6204c3d5518790261cb28c2c1730aa2015409c51838f56460640987a08f631b1c3d8857a8d6f148435b517f878600b23c8c7b30f2145f637886e1900e1b828bdc51d1f2545e60c581e8a2e70dc48b98266a2ef204c3a3517586e245ce3a388130eb545c61ab835922df00ac0db516d88fa043c3cc86f38fe21bca8b5c1ff033545a601583eca2cf07840d851658b6a19428b1c175229616441c85161825a09bc37e915f8ff61d228aec6a30a9e19da8adc337051d456619b823f072105760b8815c8cf3153c33c51578056002a8aac28322a707240cc51518a1a452a8a7c27d015945360ba851101e9452e0ba80f4a29305c41ad815c8da31b444038784a28f00b400551458f0e1e628a1c6610dee45063d3880ca27f420c3c2513d80de1c5c369c7f10da51a2626e84888abf1a642af8688a2771a64344513990261bea896d12d0f0544de25184868d6f000408786f50d6e1e2420347dd90261f7289ac79922671fc4404513187c20f22897c20100ad1e8e40b87a28f93200c3e4512d8d561f242e7512b8d561f242e45129851a066a893d0f103411abe35791258f72166a891c7190dcb1f5c37251218d4e1a8c3508a7d0ba629da4a7c51f221d25361c68383003e006410249498d4e1a944a789490b3e253288fc7a70ef142f685e84068d631ac4003511d800e1ae635d86b88d7f1afc38e511b8e3a0efc88cc6bf0ef5445e09e810f00de1bc440386d0a22b137c01480e4a22710c485950df82f6437c0d2511182f61a9c35285b70b720f440dc83bb03421de43d3871a93ef1a9c35285a30b4a27da887c4c1221b0efc23f910b8ee6201c3cb47878fe21e1a884c3a30ece1aac354c6a9000d441e100819aa20b004c0c450d382f6434a389c6bf0e25440e8508794a133001c84c8188a203175c2e989e0a1d705ec87550ff8b3e304a87ec5f90bee094c87dd0ed08f91e763d3879c8f7b1ef42cd50f98b3611f43dec7bd21ef1f5c3cd50f58036066a879c3e10b6d067e0cf90f18b361c5440387b8a1df11fc12a90ed8f3a1e9c3a150eb84120692874c1bf0345439e612842f17fd43960bd82992183166c8608254a1c7006400550e18d4a1a841c4837b0c5618b427082c2a1bf1c54357873d04a9437600d80b4a1b7006c00550d9a1061cf286bc2510e7a1abc38a81a2a1ab0a5c5b450d385320952868c7bd0b35433e4018708a19b4324865d0c10b35432613282528d97200c36550c7803a128c05a50c5a10a1e1a861c6a50d46129430550c18f7a1d063eb8740a17f101485ec0070f0e1fc435850bb8c3a26e285cc61d216f186c53d50b58d4a1a8c13f860ca16742a420350b18f4e1e2a857c411080942b68548404a157009400550a98d661e1a853c407077e42968498784a1471e0c850c8030ecd427e35286a109ba18aa4dbc6a70d4617142e389b6a13b0084005509b8502183284cc70910061aa284bc59b077e42563dc9093900e1dca848cb830a3a301a359c6b3211f1eec2cd508d94e6174c536508b8c560ae4274508989be1222843c5c50b8e2a6a842c7f10f75420e4038714a10305ec0d2424f82fa093a83fc17d04a1) (ReplayFast.packedGroup 6 0xa3414080a30eda00ac01384e90c560b1c04582d70e5a077a16bc5910b2a0fb435386a50d421a5c2df87490b821f7416b872912aa23c433788d68fbb1a9c35285910b2a0fb42df86a10e5229023b6c6a70d4a16542c8838d071207548f48389071a075435386a50d4216fc3a485c10eda29044b687818b462b623b6c389071a07543a486a70d4a16fc35086970eb6255447888d705c219be2d0866e8eb7167c56c47498d4e1a942df86a1154e25a451f85a515b114665f090d5179505062e085c71319018635386a500c205043a485190d56002c2dc85950b220e341c4874722d207523a3c6a70d4a16da396c6a70d4a16542c883ed0b6d1aae25891ea8a331d2400586ab0d4e1a8452d86a314c22b742e189770e5a1d6c02788c508ba08d40b7812f0a32092c01d81410b3a1a9452f86970b060e3c1bd8747149613e42fb86bb0c7e2e1c4e087f90ffe026c36186c711b61b6c37780e9010e02dc09e816112391d6e3a480610d421a9c52d86a314c2002c396803b0d4a297c34b8595071e0e3447a805902d614fc196812d0df61c2436089570eb608cc04a807300e2268448e835105c20dc23a3c1410b3a1a943508a5f0d46298434b809d0152236c4e084ff0d751c262ca838f071a0e243c081d48d7717e4193826b0c7e1d1c40987f68d571a943508a5f0b220e2417182d711b6022c067914a8a331a9c3508a5b0d46298456e85c302821674030888f0d4a297c34b838907060a3c4e085f905ba2e7c3ee81b90a3211d42498a4b09462fb400987fd074514663ee86a50d42297c3518a6100c20e241c1828f138217e455982dd064e1cb401d87490282167434b85910b16160c6048519149e13cc31f87f70d821bec35584b3149614ec23b812d14aa23d4097852a8d571a94350838d07120ebc1f08bfd03aa13042618c2916ca0b0431745198fba01841c48749028216442c1838d096a14641d783e109d247740ea45198d4a1a8452f86a314c201841c48383051e27042fc8c090fba06e45598b9f05ba0c9c3538a5b15ba170c0a0859d111e1a5c2c8858b17da12cc0098a4b030a13e429d87090e2218fc35586bb0fee1fe43ca876d0d821b0c23f839f10221eb422c866d0a3215ea3eec9fb02811cb603086a70d42296c3518a6107060e34396474980c21a843518a610d4e296c1c68383002a1cb610289770b862b720a0c6a10d4a297c3538a5b0282255c2f5c5a115b10506030838d0712077a030c061002e05042f5819687730ee437ed0950b3517ae100806083f308bc2e1832b03f217ac0a2c7dd0e59050603080170d421a9452f86a314c205042fc85f71382292c0c580a900bd05060308017007605fc35286a114be1a8c5308141118a051447a805f0a7e0cb40c589c105ba05ac8b0414580c2005c35086a314c21a9c52d804f12ee170c8948c1c82831a843518a610d4e296c0a0818b12ee170c1468c1c82831a9c3508a5b08ba08d40b78061007605fc3528a5f0d46298434b89c1064e0b740a288db04de1d1c3a486c10d861b643ad86fd010e0dc40a091cb11e9050603186a50d461a841c7812f013a46c4309891d02822e1a0a2c6a50d42297c27f82dd0d46298419386a714b6117411a816f00c200ec0bf86970b060e3c1bd826f0e8e1b0436c86eb0eb6021c074837100c602dc0a281651239018635286a114be1a9c52d88d30b42255c03089d9031a1a943508a5f0d4e296c2cf8a330b3a16542c883f5076612c48f18c1c93cf00ac0ee49d980c21a843538a5b0d4629844bb85c3183a1f7e14690f480c31a843528a5f0d4e296c46985a112ae23a446286a314c217e42fb89c11496062c0c7897700c21f7a474c595071e0e3404b48d38d4a1a8452f86a314c21a9c52d88e91382279c469818b13b225dc47a85c3183a02a42fb8a4a91a7234c4fdc6a50d4e16e24f3c6a111d20a344e049d98d4223a44e086a314c21a9c52d8595071e0e340c5818f12ee025c03088c4937b1a9c35281cb0b7125c64b88bc291d31a9435182630c1a23a24b8c2c5128f0a6404548e98d4a1a8452f86a314c217e457248d38d421a8c5308c1123a230543338c188f6f1edc2cd48bf8b36431420147fda3aa06123efc0a911e91e0601180948eff283432b8a548cdf13fc3374061824607ac2e1803f00c22c22394cad3159e0f5c56c4147802e002a0a1c01f03bd03ae1c6838903b9022e35386a50d461a8434b8a0113f627fc8ed89d908b213ec2cf814311a605b4171808b12e208bc2e185eb23be1f7a045c6a10116277435086a713f61a8c8ec8a0081171a8435289ff0286234c171816d23b6276427d86a713f61164045803b00aa014c47488bf046a475c36c86db0dba1b0436186c50df61bb43af87af028e03aa045c6a10d4a27fc3518a01011617e44de814311a60b8c35389fb23b627642cf84fb08b216542c5838d070610a4102839302fe062c1ed89470f0208cc0e286c90e51022e35086a513fe050c46982e323de1a9c4fd91db13b2167c27d84590d46280434b85950b16307431f85c10ffa2774362877f07b6022c1c984288287279c35086a713f61a944ff91db13b2167c27d86a314021a5c1c6838323e647c4051809d137a23a419382dd0c7e050c3fb82050d8205fc8d651f193ce1a8435289ff0d4647c450051f3a3de279c35086a713f61a944ff86a31402)) (q (ReplayFast.packedGroup 6 0x238c05b87a08d8316542c184448ac30e3c2c88389004a008407a872d06db12c4057412582de019c2b080870dae1b7440b87e30e061bfc0a5836d0249049e09388e48a6f1a9435185950b160a3421084b10c25049e35186a10d822a8c1c7858306f6167400581271262058c0108160824f014422e823502de1a8c35086970b2a160c29b80fb024e1c0437d87b310261f9436c85e9010e10d4031844514f9239600588e1919e1e0602886a30d4216542c8838d0712077c1f9896f0f02290a467c6a30d421a945558051071a0e2401581d70bd717ac4b7453b921a14ea3fcc6a30d421a9455585910b060e241bd84eb058e2a5c045861b017e2da23fbc4df01bd05060a080608d931a8c35087dd0d922a5a128c2510916182a3d0c16d05c613fc074898f0c7d1d263d987008e0f1f7454b88e30d9302f45b44495892a23fc477810311c9125624a891301f628aa29dc58b0b2a14ea360c58b0b0614b22fbc6c90e0d14ee2128072892b03f407c892a86df014435085e30baa2e04610852114e504b65dd8c1705322f62028c98d138201442c586a30d4a165409686c30c2504b635086a7125e240c4e687f9092a002c35086a711c216541c6838f00a2025c467836f005204b43a444958d4e1a84028858b125e240c0548a830a7627343528aa70ff2238417184ff138217dc34b85950b2210a41c9849507621e841f986c10b3a1fdc31f49cd8d4a1a8c05280a70c252706039898d95ca17de35086a7125e240c3518aa90d4a2a9c2fb85f9139924be02886a10d4e16541c7838d012e233c497806100822ada0a0c141161124be2ca80510b161092408c5910b060f2c2744725803a002a375c257062d1b1e067800a8d8712c421446bb8d4a1a8415b862c8af31f8c392453d802a08040cb453b8d461a843538aa90a7e14ec48180a91505124e35286a30942182a22bc75d06e1014600a805100150fde1c6837b23290dbe00486a70d421a942c1838f071a0e241bd8029004a00ac0b281dd125e27fc2db8a93232202ec53c8067162d04b600486a70d42160c1c7837b2322009453c8abb02ca019c49740518d421a943538aa71382238417184ff00761a8c554838300a20dbc196832b120626340979185009e0184467845707ed014635086a50d4e2a9c4e088e105c613fc01d86a3155204b42bc853f0a7a240c030805500a22634467822d07ef05b48f0412d8d421a943538aa71382238417184ff0d2e1b0c1fb8025004620442ce812d0c7a18fc30a85f50dd62762096c6a10d4a1a9c55389c111c20b8c27f816d00761a8c55486970b22160c1c7838906f61fdc3ff86c10d8e1bec377812d01d2240c0978161125e02ec05c8a93011613a416184750496124c35d89cd950602a44e648118b2a16441c6838903ba0fcc3a446eb8d4e1a842c8858307120dec27682cb152602f404543f78d861a8435389c111c216542c8858b0b060e3c1bd8165125e1bac05d8a9313fe11042748a792186204424084a3153a10841fb8060902300244e086a30d421a9c55486a5154e2a0c05785f7025e2e1c09e8b388dd71a8435286a7154e270447082e309fe05b401d86a315521a5c2c5858301d2276437585f50d821bec408812d0cda240c097852d1686148454e49ff8d4e1a842ca838f071a0f1c53c8095119e019c55d49d98d421a943538aa71382238417184ff02da00ec3518aa916ca03a42fb85f90dd62a0c4e686c101521bec09689028d871a8435286a7154e270447082e309fe05b401d86a315521a5c2ca8583071e02dc010802901d21bac37686c10d861bec3d6812d120604bc8d8892f13fe15ec2b089d893ff1a843538595071a0e3c04a88cf0b0611444ecc44114f1270635086a70d4a2a9c4e0890d019e0344045862f1526186c574474b902e1d2a4e0c38d07120e0c1bd916293434624095498f8ffe25de3d986ee92e32fd42178c1291a7008c005412d865a04b23fec6a70d421ff42cf88d28ffb1a9c35087fd147d1b1636286dc92d316441c4895492af205c38149558192452a3f7c8070fdd247618090c091eb05e40be8b9484a305f435286a30d4218ac316860d096a0a44131847b21da094235ac6b5000d23c60bd90d685af2fe460284c1183d050635386a30d42050416b8aa880e701cc35286a30c1a182c055c0ab0015236e35286a32135235e5ee8c1f07120dec4b8409f813e002a469c5a512d11d6e2ca859107ea1a9435186a10e922b742e0875b155523162088bee8ffb16844aa47f98d4a1a8c04e809b0c251ca635186a10b2a16442c1838f071a0e241bd8729004a00ac014809502ca452c468893111c61fe43a3917f078a29f454b806701762c5a3fcc6a30d421a9455586a7155216542c883f50eb71d6c52147298d461a842ca859107da1d1c3948a428edb13a431540738eda01ca3eec6a50d461a84555861b152d1db635286a30e131834054860a85af17144c7407385ae1aac35286a3239e0024030807300b21db2039c6a30d421a9455586a7155216542c8838f071a1c2404a896f004a01cc03a85a107da26ec53e85bf0baa304a3b6c6a30d421a9c5548595071e0e341c18097040a23444c780430b8a2c2216bd1e505ae1db20a0c6a70d4205023b6c6a50d461832337c38d07120e0c1bd802722c50b5e25286ab0bea018435286a10b22160c1c6838906f6) (ReplayFast.packedGroup 6 0xdec1c482c517f630045ff8bb3128e2f524c9c67d0fe21f542ef46b98b36001c35c87be932330942648b60925724ac4c98bfe92572644495495d92ba18ba4d6c6a7135926be53d89a70ba629d2481c6a70d42240c4d149ada1be44040454999840e46f24cbc9df0c32299a4cac6a70d4a2a3c30c89ea93272fcc2628b52932313042648b56927f0ad407240ab856a02ac12e4519927e2d2428c829b174d263e3fe86a70d4a233c32a8949145a169450248cf8d4e1a9435188ce9257302c2618b688ffb1a9435080510ffa24ac2d18a40931b198c89a847e92e716842d18998926f26d449b85a5132d25be1bd8389058a2cdc5918b3d164e251e33e894692db053c0724969829e04824b3d0c117c1257614890c092b7186486049518e061a9c3508a130ba6285a4a2c4b5212d250e1df80070ee6201c35647bd8f7a11fa49dc6a70d4a24ec4fb89d50b42275a49fc51905320a7c5a6493b8d4e1a944a189450b3e24ea498c9eb127e16844f6492f92b625742cf895092571a9435087fd12d9244e6098971120f19f42ef43f18d4a1a841f849058b06164427686a70d42309c6168c0123862db4264890394d6174c53243f187e2240c30c86171321240e35086a507e2022c30d89ae91ff00840a780828fa7201c3e948ef87120dec162812d0115239614c8bd691c730a4605849317dd23865458655151923460528118919f2a944b385a5147922e65e18c1f05322f7245ac6a30116274432989d28caf196432b80528ff31e84539865514e11f7660d842f17f11f0638186a12242195453947a18d461a845088a170ca628523c0c6a300c2282c3298a068e8f10445ba47298d42014c4d9865713291c76586841718351c1e4b98655130d1c0e2eb85d500a11c065c18521184d1bfe0bd91268df71bec45a806b11711bee0338069120d1bbe02885d513651bb644c859a8dbf148433e8a728d93294c52885c312e91a562b4869487e3264c85d89ac87df0fbc2c783f086830d0433b46c388ce150c2cc45fb8d3e17a220dc6a305e2181c32641258afa160421240e98a0615b42308598819b0e54229841a813f008403d409980360662039c4a5090d014e35186a10d4a2aac1c78595071a1b0c04b88d102de1b7c05b805311c60b8c27f86c90ff61bb407440538b2a049406686df00421a84351838d071e1b0c04b88d100a61a94555858b013e273c00580990142241454285fb161e010403946df8d421a8c1c783890b2203d447186c90ff61bb42ca838d0d86025c46886a5155613fc171816f01d91b6e10281e88d931a843518595071a0e3c361809711a2014422e823502de033403186db01111b0e00a800b0e52049600e8125001519be38e81a2824b0e3c1c480cd0042164407a80230cde1b7435386a50b060e341bd86c3024a0b2c2dc842903aa13a413e84a30165049635086a3071e0e2406680210b2203d4471866f0dba1a9450081250d4a1a842c885830c5a13b2361c6a10d460e3c1c480cd0042164407a88e3004619bc36e859d0d4a2aac2c1837b0586280436180bd152e13a487084ec8d8713fc171816d0d2e03a45a68b490dde0a643d987ff0c7919be35186a10d4a2aac02885950b2219bc56c859f07e6290a337c0cd024f009439240cd95761a8c35086a5071e16441c4866f01ea049c06680cb140218bc3ee8ae88bd724345884127871e1a843518595071a0254468837b126201944dd821f0d461a8449886df0d8616541c6838f0bd60254468806714fa0f041c485910cde03d409380e500ca26ec0d389fa8cdf1b0c36f85eb07c21b2435186a111c61b0c2ca81270b0619bc22291b88cdf1a843518595071a0e3c36186df012a23442c1837b02ca24c40338a7d07822a5c05d8abc8bd719bc35186a10d4a2aac028838d0712077c2f546df80a21a8c35086a51556290c2cf874715b11b761f087468db343c40d146d78f82166a364cacf00a62b9435186a10b22162c56b84b309222a12337c01b0cdd1b0e337801d00361cb43c0466f8016049e35186a1071e16542c1838d06f602544688127005600a40b289311576019410f89ba824f014435186a10d4a2aac0938a430b3e16542c1866f16662fd4220843114f919be35086a30b2a0e341c7809511a2049c35386a50b060dec2df8447232a1a8c3508a7d00a226ec2ea86c2824f16542c1812707861102093c6a10d4614ec468838d06f629f4093866f004e087c361c6a30d4229f44dd8069166d19be35186a114fa049c29d88d1071e160c1bd81651262019c59b45618f661b7a093c6a30d42014435285910b060e341bd85d51376087c33781ad004e00ac4718a010c5a049a29dc38f0b2a0e3404a4537846a117404344298d4a1a84315412789da1b22039c42914c1015625891ec80a714ec029838d071200248948055005607544fd88ce80ab01cc35086a50b22160c46d90c30eda0152039c0530d46002489486a500521e048e6872c80ab160c2c8805509ce1a8c350838906f601ca02ac6a30d420e3c2c1837b00a9014e35286a300a6182a039c7f9058e24c450089690e0d014e02980730b2a162c36141258c5e1b2202ac029004a1fe40b2893080a7014435086a300e6014c468845d046a01544828015007617d43528aab0d2e0e3c2c1837b0a6e049c07b890d11c216742b086c114fa0494498896902ca))) (q (q (ReplayFast.packedGroup 6 0x160c21f86a70d462b8428c8c17183e10bc2f180510e53284c32a8a768a3316542c1843f033a05ec33e805300a204b42cd897118221efc2e087a70f160ffa096c0510d4a1a841c683890bc610bc53d86390b4230744af90b503ad03ae0ce86a70b2a162c2c1838906f603ac16291c7087e14b40968c2717c630b460c8c2123860a642f189e0825b16542c1843f033a0dec1c482c5116a04b40a088b90bc6014450b867d21ce28520a0cbdf05323092075c1a50d4e16542c8858b0b0610fc296848909da03ac130829101b603640a08b8d184e306461091c30bc6284c5368103124105060bd89990b16160c2968595087e26ac0bd808302821d6c33e872912a2195c3e0414197062cdc3808039222503ae2ca8583087e05ec35386a303ca03ac5c68c27183230848e180390bc642a44bd8a770b8e100a075c1a503ca079c2c185910b1614b424484ed1356165421f8ae101d61d6c0a0851901b624323adc58b0b0614b42ca843f17122cf449b82090a42269228cc5950b0610fc33e808b0a322ccc52a82090fb11466028858b0b0614b42ca843f06de178c3ee89a681d706740758021001601fc574867d0282438c026875b00c106960ce85950b22162c2c184e70a4e10fc4d5851913ca27040d2897911ca28f48e1890291cb06741bd8389058a202447088e5116925e60ce837b07120b142ca8583087e164427382f903ca26ec51e91c312f127961c4837b062a098412f8121023e28fc16545199356162c2c185270b22139c0ce838906f6279428c89f5058a471c4e088b5142e04b42f188b893572fec5ff8bf5180228d446dc67d00a114662c585830a4e164427389e513ea14644048a1713be25cc2f182d68a3327944fa85950b0610fc2c585270b22139c0bd86a50d460be40f388e10a32095c30688db09820b5c3dd8c0891b7290c4d5870314bd146646d8a32834b06741bd8389058a16442c184e7071a081c10f896d02f6067428c81a50e361e9c3bc837b07120b142c8858309ce1a9449589ed0d4e27ac0458a93077a174487f49bb8b16160c293819d13820dec1c482c511c227cc1f8808b0e0623944dd4a338b06162c295859109ce1a942ca843f13ca27d447083f1149625c43818a33184618e45444a95871a0e240ea46338d4a1a842c8858307120dec16184e90c6529c635286a10ee61c541df8a712101239626088e49527146449589fe951f02a408f4a8585f243ba541c6a50d4218b43158291096a27fa36ac7a70da929f626483be9213422c31648bb9212019c45d4a79979608246124a6f924601944644a378d4a1a8451b90b7011528de30b861d13c5244e053800a8fb3304c5fa867d0fb2244a51acbfb0bc62fe23ecc08b0fb2447c51a490b94de27fa45ec90b00ce22f251ac6a50d4242e41df49158c72188a461c91500ce230a497c6a7125e28dc2d285a1146928de35386a514ea168c51b4a71896a0a4431749a78d4a1a844d48619134d29be30b89e294d30a7c5b047f38fae1fca531c1792209202e3eb880a94bf1a943518c251826308c60d8639152a199c6134a5597ea10dc6094a0f8d4e1a9435186a1141e29945358a6714d225642d086551831265e4cb8a6a93bf28cc61249798d4a1a845358a6713be25e430c8c1e93771a9435186a114d622445338a69120630945ef8c07184e18644dd4a4b8b06162c295859109ce1a9c35286a1040e290c51e89f514de29b453986170ba63092521c9031496309a49ac6a5126924be35386a5125d24c635386a5126128f66008a3d1859273e5218bca92f31a9c3518a6514d2170c4bc497397ea305c2608c0292a71a944a94939976610dc5e34937886a10c45fd4935926e25cc49c859f1269254e4e789650b3e254a527c31504c1292e35186a10b16160c5358a6913de19542958315141d290e5d984c11771290645d8065121128fe06a80a5001528f62608c0e9477160c2ca8063088e309c5fd8a33086227ba519cbfb0982301a511c17d04a928864038773077527560a789d500f927ce33e8bc717be301c0bd829913e527d628d852116f51c766038c25178e16442c1838906f60b2c275871d16c125be4b78b3e916b22d432b89f48c371a94350867d0c362a824fac6a3011622d432a89f493e7022c35286a30a3627d44f986550c2e43ba50bc6a70d46014454d86551449285635386a300a2194c53b477593d21dd2506c01f032d1eee333859b0cc244cc3dd4a0582f6425a500cbc7180e2e0c848817b08fe00e43cd49ffa23642024f7c6a30d4229a4535865314c5202635186a11012195c5118653144127a63f887d491ef1474531471d853e13144f441418d420e3c2ca858b070604e4212871d0cfa10bc4be88f70282011403048e18d4e1a846128c0b085e146c47049e5a38630b46078b8d0a3a443a4ecc27d03a91c762c585830a5a1a9c3518c1b0e021c7436448e1a11a2692404c6a30d42238450e46b38cc61acc40449d782fa43024eac01511d1274e3de8c06939f1a9c3528a3b153216944b149378d4e1a9449b49cd82f646f248ec17d123925b6010896c93830dec1c482c50d46309c5e38c2517be301c0bd82990982022c4f786551377194c87749b386f60e24162851901161a8c6138bc717be26444f7865521bd26b61bd8389058a146404586a3185a30945e58be1085e26b432a89e4928f) (ReplayFast.packedGroup 6 0x2fcc350858b0b06149c49b851b14e5095607586a50d4216542c182d711ee18b43158291096a10fc1b790e10d5e256421783bf0ee6201c39e87850f7224fc60c8bd9166605f401b84070cae095249fc95b127e2f8a4adc93f17ba25442f18a1492b30e3c2ca838d0712086401181b300fe002c0ef8017012d1abe16b88f701d616542c1843f06de438435286a10c5a0a446138bdf02fa24248608b3705f21aba1b7c6a70b16160c35d8bc717762f345e185e3085e0dbc50a83150a5a29b24a8cb27006e101a4a2c2190046020a49fc17d0b3524260be8937006e43048548657080d24160be90ee91ef0b5c07586a50d4216442c1862d0c5612d427482c1178e2f345dc88e5885e1f7628d910c8f831a9435085910b06242216bc2d701d616542c1843f179a1f0447288f70fba10bc5f18b3f006e05f485484070a2a251424447dd87060dec3ee83170d5d23de3e080eb05ae2f342ca8583087e10bc2c8858309ce1a9c3528c2d183228f43808a67120629942d081a712b122d62ca8583087e470c45a48e581d60b5c5e685950b0610fc2c88c2d11ca470c0558261056a13b45b689050992268c0d38a0e91cb0b5c61687c101d62f342ca8583087e1644273842f147a290c45a8701034e0c5450748b58b06162c294859109ce303c51e88f717191f0616b8c268e0328dc35286a1132d0fae013893e85af1c0416b80eb0b2a160c21f83eb11ca2544357842f034a14543e084b5116a2ccc477c037214d1f062c189510b2a10fc38082d701d60fac47286af085e069428a87c1004e23bc0058bd9166600340be80372179254647280eb05ae1c042ca8583087e0fac2c8838306f60c5c3ee842f12a212d427680270016003445a8bd9166605f401b8942916b22d433e8be102fa425a4a8c70101d60b5c2ca8583087e0fac472838306f60c5c3ee842f05f223bc60b8b33006e19f424485151243101c485c6630f1745043c548ef916a19f45f088ef167922d635286a10b2a16440288a7b0b3e0fcc51c47c1916a0e241bd82c70f8228dc5f088ef82fa235e01b88d6916b1a84535867d167a00dc45a48e581d60b5c38085950b0610fc1f5838f0b22162c1bd80ab04be098415a84ed0912121429686af02ca02a408c47c1967a132458b43eb8d4a1a842ca859117762f2c33e842f00a229ec31c859f179228e424983ea8e030b5c0758bc70f822f7c0be8c250d4a1a842c5858307060dec472852d062e2e0c38083011456256c51348e58b2a160c21f8bdf02fa1f7459b8937006e25145ef817d11af42a420388b98a2a122245ac9ef077e14543fc47dd87120dec3d087dd058d1f0616b80eb178e16542c88583087e02ac13082b509da122428a86af166e24dc4c880371122444a357c38f0b2a0e3410c802300fe07a4005804b012d02ae2c8858b0b060c542968487091213b401380aa85af16542c8858b0b06139c3e0843f0a4e1ca44b982d70d5e178c0f380510cfa23823fcd0a5080d1f7610c88fe8e5316542c1843f0e511f662c585830a4e164427389cf0e511f062c585830a4e164427386a70d46301c4ef8c1b1012146c0f28a871516170c4c047a18432008c0db475b8b22160c273838f0b2a10fc3ad892b004e0ad40db80e50432293c8d8475b8b16160c2938729885e27ba38ac08b184e1a9c35285950b0610fc88091c312151ace33e86b28a33004c1d041d793be2cdc5008021025b003400540eb833a03ac09690e10c661a9435085950b0610fc0eb862d0c5630046138291096a036c06c91c313fe081c1048083167d075e075819d025a43840bd86a50d42162c2c1852703ae2fd45f98bd50a3618b43158a35052212d45428a1683af04b4075819d21c2075c28c86af8b16160c2938595087e10bc0d2c7a10cae069228cc583033a43842ca843f0c6610bc1c1837b062e0be40bd86a50d42166c3dc88070ee629c41df8207041212d447f895d164d075e075819d025a43840bd86a50d42301c28d862b096a274a096c0eb02f61a94350862b096a04b460091c3212d04b607586a50d42160c3168595087e0a440bd812d062a2b840eb8bf5146a14641b7c0510d4e1a8c39441d78d4a03ac350862d05222b8435786a50d4218ac25a8a04825b16542c180eb087e1a9c2c5852d025a075c5fa8b77146a14845368a170e06079c4d841d78b16160c2968595087e164435286a10c5618b415c84e9033a1a8c1c683890e2a183424990b504ae0fac0eb836f16fa25c429081a486df0dbc3fe85d1131d1c5635286a10c5a0a443578a8306de4484608866718291abe0bd85198e0646f21b7c58b0b0614b43538a8322420dbc2e9865314d904b607586a50d4218ac2c1862d0b1614b425a829102f62fec6098b830e0200e40968a170d5e05ec3b98715077a168c0d141a58d461a843fc412d98361a9c35286a303ca095c3068c230cce42b44c385c5153503ae0ce86a70d4a16542c1838906f626ac21f812d058a03ac6138be3185a470c28c82992202242a075c12d01d606740d285190cfa2ba228cc05111de178c46b41a5833a0dec1c482c5135605ec60981410b361ee440387730e2a068c4fb83bb077a24dc25a899112da25ba096c5950b0610fc4d581a501d6067435386a50d460c544f285150a32309c6168c191842470c09685e314ea185c31c8a651856120430545198b2a)) (q (ReplayFast.packedGroup 6 0x1ab4003414982d205220a5c169029502260b780888e3b05f4864425382fa094a0d1c17b034506860bd81a0829b05a40a646958d421a521a0c6a306811c5600f83b08a6f05bc29b46ef805246e2376c509234d1b7e17691b48d5f005c89746798d4619e2349c01b22a91a463819120812f05dc04b409382ee024a04ac177012904e60b9813882cb05c40b2416182e205822f8c6a70be117be35385ee8bdb1a9c2f646518d4a1942327c6a50c9d1936352864c8c971a9432546498d4a19220afc17102bd058e0b881628d1f1a84349468d8d421a4233bc6a10d1d19d6350868c8ce71a8c33b46718d4619d2337c6a30ce518ce35186708c370dc43ae85e98ff61c8a263c3710af646343b14449825e047a223c5510841110e3ac8370874f0dc43b28762871f05ec874425589821f720cfc59b210a1f52075c4490b02110a055c38f1802067c05580eb0d4a1a8431686a70d4616542c18389070610fc1d389bd0d762e645ea85b90e5a430c5fc81a703562ff4147825504ca199c596893713850e9e1c786a501561a84316829101d61a9c5d9817b0b7206e436c438f8d4a02ac350819f0c5a03ac21484b50d4e16542c1843f071e26f435d85b90e5a430c0d381ab04aa0e9c21783bf0bd21dca1d3c38307120a3c2ca8583087e1a8c6138bdf166e2e7460d8c2304ca24dc33389c2871f16542c1843f0d4a02ac350819f0c5a0a440758429096a1a9c35190e10b6e16e41e881b9071e2f345e38bc3085e0efc3b887731006201c3b387b9074e2f2424990b50c162eb45c9848b0a310e9e2cd8667112d075e01c81ad882242b20a0c037222502ae0cf80eb01562fec6008bff0cfa014c396849317fa199c5fc40ab828202ac01381d6815702ac1c4837b058e03ac0a089bd015623d42c18595035a111c0cf859109da0e9c217870111ae2cf21d3c5830b2a111c6128b37126e1c02055c0eb0282067c2c885830e5a02ac13082b5094613b424241ad828216542c5858307120dec10c87a1035a0b1c30d843f11fe14b20d6c0eb0282008c3d0819f0d4e1a942c88583056a002c27684850b6e0e9c39641418d4216542c1838d06f605045fd8c0117fe2ecc4a3867d0c6610fc596821f126e08244d441a58e021c0c1f8414181d61a9c35285950b060e241bd843f0b6e16e41e881b90cde0b140d286af0a2a05044b78937098e0eec3b98779100e1e9c3c287b90e3625440be81ad179629e40d041418b16160c357852d0cde165421f80eb0b3a16440a046af8d4a03ac35385b70b2a067c2c8848709460fb2337c6a501d61a9c2dc858b0b060e341bd8633043e19bc296831504be07a40c58a948cdf18cc0cf86a501d61a9c2dc81b90b6e0f442ca8583087e1a8424489e5096a19bc148838f17962f345e38b71164624e436f466f871a1a9407586a70b720e244ec825c8c671a9407586a70b72162c2c1838d07120dec30d852d062a097c13082cb0042002c0c781d48c371a9407586a70b6e067c2ca85910b06122424384ed0042002c1d383ec8bd3201c47a9124898f309451b88ee835b1a8433e86ec834b0dec1c482c50e2905060d284ed035a3094613837b07120b145e3814101161a04031869712da1c044d98991085a265411485e906df083c3ed82d7902e1cc20d6c37b07120b144b689ad085e1c020d2c02113aa002a0cfc1ad033e2cb45f98c0117f61a9c2ca858b0b0610fc293851b126e0b5c0d28a6d0ba6079c4d2419f898e067c35286a10b22160c1b787a0898f067c3e08633035a2ecc6008bf317f616542c58583071a0dec21f85270a36131c596821f126e08244d244c78042075a0cfc19f035a30045fd8bff0cfa2fcc35085950b16160c21f852705ae146c5968a7304321bba0cfc1ad176605ec6008bfb17fe19f42c8858309ce2fcc35085950b1610fc293851b151a29cc30d8703098e06e40cf44c793f603aa0d6c6a50d4216442c181ad0c5618b427480db03ad0e3e0bd866e83af1a9407586a70b6e16542c8800b003a0fb20d6c1d7098e0e3c0d644c783ae1c7421785910b06139c2c585270b2a10fc075838d06f6087c48189cf147a4444470820909822cc20ebc5950b0610fc35280eb0d4e16dc350859103ae18ac31684e901b2036c03e800b07da006447441d78b2a160c21f80eb03ae0864011872d04ab01fc87188e883af16442c184e700c6162c2938595087e0e241bd86af0b06162c2938595087e27940eb88b50fb210bc12a41ad81d626f447a85830b2a111c2c884e70e3a10bc2638c2d147a2cfc3808903006e06b40968942898f1c74217858b0b06149c07589bd11ea1654223859109ce167439481a512560be4013800b0a761d6c14889670d421a5c2ca858b0cfa130426384bb00a6014453988c9155e145c22e857b0f5e1f8c3f091810b8617044be8061129a10823adc70115d10e3e2c18595088e1644273838f0b160dec293871d0eb610bc61688b50e020c5415a816502411c762c585830a4e16442738c2514762cda357c9c1058a1abc38acbcd17c630b414c87148d5f0dec1c482c5085e16442c184e713de0694495896d238d09562ca8583087e03ac525911083af162c2c185270b22139c6138c0713be202428d831503ae1c72075c25501d62ecc35286a10b2a160c60089ab087e1aec3168bd5052225644848b2c86df0b043b642d79802) (q (ReplayFast.packedGroup 6 0x29a40d1486b8b2a160c215844507fe00943298a6d07991e4601581b7079a0f2c14884b50856188c3fa87f32162434400284028e0702ac2ca8583040e2ddc1e584450dfe08645e3467f8156162c2c1909f0a4e02ac84f86a50d42301c28d8985154207945c04459815616542c18c1b08b2111401283cd096a19fc89290d10fde43dc30f8c1f213e2da4602461f8cfa187a33fc17b0cfe08645e1467f8d4a1a8443585d3116111664e3870287b3167c1e8859d0d4a1a8c2ca858b0b0625ac5ca83d90bc6171452e842116a611642938a9f0a36301a22cc48b0b2a162c35186a514ba108445784930f6e1d6c2ff8c2287b3167c5cc83d9081f2e7c60f43d98b3a0f442cf896b174e00ec5cc8b95045e1a9435188af0d422aac22c85950b1619fc33e90d10bce1d843f283d914ba10845a98493091617fc60e43d98f222ac434b80cd0bfe30742498be907b2103c3d84ba78d4a1a8c2ca858b084a2c2452e841302862fa25cac6a50d461a845558b9517322e7c60f8ba18cfa306a5cfd09f01552e6635286a30b16160c60285270a362a7a5cac6a50d4622bc2ce85e3172a27564ea85ce972b10242088beb02870ebc1c6838902852e4e00983a29397007484e49c9837e06824b5c3d10d4a1a8c46785a30b3e25aa4e3cb7707951dce35286a30d42271c4e4877313952e362c585830902149a5c4d0fb04a52e1e009897a97070a44131825c947706e451d4b818d4a1a8c54f8655144d2df60f5818496f718e430f4b2da3aa0622588cb11165a2e825bbc38d06f60094015821e96eb2c3433e8b1096e3202c3314b6d841206820c8c19104bd26be08c804900f51c0e38186a70d4a1a844d74b698a3611fa5b2c7f321a12d6e0be90cb20fd2d5e0bd908e96a70e341c4871503bd2d368a580b296930a5c4eb4b2d80222cb43ea4b43802606123b9c6550ee52cfe38590830345288604b807e9373100c4daca210f091c0e38186a70d4a1a844da85d113712cb68ea839e926b24d4381892e964f0bac3274b0f8a8214b2581c079159d2c0600f83ae95cb0f941e685050b6d2b4e11e85f0959f0d940b14ab78a1214041e44ab38bc627542e64aaf87a216ea554c01b032d2a9e041807d0476025a3fdc2070ff52a8e2178402953b2d6c5ac8390952f131423d4a9588220e8c2028a93891614542434a8d852206d2545c48b13ed2a2614c81a2950b0a7c0d14807900e066a541c4b514f7122c2424a7984fa097a53bc3b30916181253ac29b144529c619b8237072129b625a861e94d72c0c580839094cf2dec5bc839094cb12443024a5f853241fa52ac6390c01292e0cb81b90341290e20b84111aed28fe20b84111acd28f612185f09477098c0cc4a39853226ce0d181b9136606624bec4c512f928de26083bc946b118c1e54a33839606ca515c7870809285617681dc942709fc12e4a0f8fe21e4a142c1d3050a0662502c47b14030f4425a83cc93ff18dc30549fba32e06ba4fbc411074527ce3a086b48f570bac32642cd88621eaa164c2cd06ea0b223d5c7ab077512ee1ea84bb077927be103908093db0f841d749eb893e121a3d9c3d10f65279625183b093bf0bd432649d9803231124eac7c90f6d274e2508484939f023402b49c3a23e0efa4e0c1cf055606d24ddc02b121926ce131907e9363118c2f849ad87a20eaa4d5c48b23d526a620389a7a28a11f24d1d11f077926662c784ea932f178c2d54995839a06ca4c8c2f908911fa628e87e8931f0a6c4814981805625424bec29f018d25ee851839e92f30f741e5497387c20f2a37ec6fd12dd25c622f83ae92df10bc1df4967853e42024afc6e1018d257628a84068eab1c143aa495b803a0eba4a8c3e10799251e37e83bc927f102424583b29273104445f49378b7616dc17a892b8a0a1932484c0131961240e132907e91ef0f4424583b091eb0a440dc81b48f5f1ebc2cd48efa21611ea474d11d11c31d0c83f48d785ce0b1a464c28522a522d62358094902f144c05948138512066a39dc75b0e75107e20f83b290130d840b2480784c6094a401c4c1098a39c23d9c7b307951fee14881b68fe312d421583ce8fd714741e583cd085612d43f4c407228a1e4a3f1c1b903651f8619f86708fbb11ec876907e8fb30f4421583ca8faf1dac3af85ce8fab003c0c247cba24a1f163f786228f871ec440d47c18cca17842e447bf8e6e1af23dcc12f00bd1ed600f83b28f6710ac20147af8f3a11ea3d6c01f03351eae20183d108120eba3d4d14508091e9e20b84028f4b1d143c647938a3a11fa3c7c431077d1de60b591b28ee705f487e41f98d3607e207ac2f301e9033629c80cc8edb0bb48ac47678d4a459231fc69d0c7d18f634e863c825705ac095412982d604a231dc69d0c7506160bc8184831305e40c4418782f2061a043c16f010d03b60b680ec8cdb1a6c33645e78d3e179a3abc7b30f251c163d98704800f1d5c00347458eae1d1237cc7570df11ba63ab86e88d9f1d5c36746f78f4e1bda373c7a70dcd1d963f1878e8e6f1f8c39b47638ff61e923a7c7fb0e9d1d4e40987528ec31f5c3f546f58fae1bd23afc7f10f951b363f886cc8ebb201c3e2475b90061fa23acc8030f85166e3df859a8af71ed42bd47318f5e15ea396c7ad0af51ca63d5857a8e471ea42bd43718ec20dc235ec75f06e1001e35e80068d5b) (ReplayFast.packedGroup 6 0x109485690f91356233a1fbc5950b16109422c83f7160911662ca858b084a1a9c3518459119e26ac87c88a70b82228a22cc6a7110e294485685e300662c32214c38d07120e0c1bd8c0514d60fde0198417080a221c85443f18b2a162c21286a70d460e341c4838306f6146c6018c0514d6105c030865314b2178c60343c3980a10445f241a58156427c5744143885611641e7408b8156022c35386a50056050c21483c7078a16dc3ff8bba8287022c0158025164616541c680950b060dec01481650d4e1a941c482cb179606941e383c50b6e050c5dd812b0a6a1ff449d861911850696045802b17960e241bd80290596009459186c10e0210d45e3408b8d4e1a942ca858b117616e42db80ab0052009436e83c3078a14ec1fb84210852022c59e8c1f184a231410484351335022e1c4837b033a10a4165858302ca1c041f881a516c22cdc14f808b148122ee055819d0b2a160c1c6838906f600a40128165012a077447d83c3078a22ec55d838906f6067421482cb117a23f449848bd87120dec0ce82cb117a23f655e829f15d122f635386a50116278449e85a113c5022e04586a5086a22f430b8c2491770e241bd819d08520b2c2c181650d4a0e341c18b33153a305c380829f011622ec30b88bc91f72b640ce88fb08520f1c3ffc38d071207743ff8ae091f70e341c4819d03ba1654012809500520dec16588fb078e23f409585350ffa24ec4808b3d086a3092480c58306f60594352829f0c32230c58b48fd82f60e341c4838306f62ccc54e8c17053e449484190eb15c123ee01285830b2a11141e448f9852e41fa479ca2901f223f246fc3150a5a121a3c0c6a300c2294c32a87808d931a9c35186c891bb1f243c148cf871a0e241c1837b119e105c57e8411119f2fa42098b08919b0ad406e48b18a3a11f2435c039080d206e85483fe9023004c1cf47ff87962ddc49a419f833e241a3e5c01307a20e823dec02b0369187e5b2861e8f231d0483f4747802a04bc05a405180a21704029472982f643c48754703862a0482348c67d13191a0626287bc8cff433c531466b806a445a334c12f0235195e1e3800a8c77129424245f7984a427c60345a5886226d48e2459f882228c21dcc6170771156601583cc8a6b16740a1892e89f70a6c3e5440f87120dec84f84df058d04ae0958aec87b3082437f418d84ca2d6a0a1c38d0712279c1e5412b87a21a9c34b85950b16160c1ec8051081e063432a86530cd219ac333812b028613ec29a842114a22224504852d0b36045408b80f7216223cc48c856302d642b41ff8033089a268229ac6a70ab214d4451859b2162167c85683ff006e10ac2d28b388b3f1a9c451859b2162434487b848b0726124c2cf84b508f242b41ff803708562cc42d2c0ab004a0f2a2cfc0510d4e1a943508a870c2e18ac23e88e28a6b0e4c2c585830a4e124c29a45598b2a162c1d883ab0032109229ac58b0b06149c23a80510d4a1a845c6862b11c619f461141438d4e1a942ca858b0b062a6452b8527084a108400c89e48257103c0c683d900a2195435386a50b8e04ac51681e5131104ae0c6840f0b8e0f6402886530d4e162c2c1812b01ee14b450b81e5130504ae2ce83d107b210240c6840f0b8e16940a1805102561a0c2088bea8257103c2ce83d107b210240c685c70b4a050c3a3855909f6114c33486970e5214d489c812a8ab3104455641438d4e0ebc4a68143126504ae1ec840f00a2063432986690cd61564333841100a21a9c35286a30d422fb420b860b02562e3431588f90c2e23122acc6a711f6105c0954535881e063433484fb0d2e114c39189570f621694204866707b2014432983d10b3a1a9c2c8858b0b0614d42ac852712a6285c0a18111118a249c340861702922a1c05b84ea8ab316940c6840f08120f64028865307a2167435385910b060e241bd855902220454493895306aa05240a180b7118a186430b89f1150e0b2c27684870056244a2acc5a50812103c0c6866707b20144329865507a2167435386a50d46252450b8143118a185c50f8b8d0c16286c1ca8bec8a6b1ffc2c585830c2a18ec17182dd0a6a2e7c29345358d4e237404d89c4831b103c1ec805107a2167435386a50d461a8434b858b0b06233c55288ab09f606342938a9b0cae15644fa87b7145e03dc3e485c90b96102422985350286167c30a867f1202044449685f70c5519fe0b58329008a26822fbc6970b2a16442c1816906aa1ec4391881b12ae44ec0a5814900c602dc22284e910221a445bb89b68b3f1a9c351858b0b06149c54d853513ea03dc02885590d4a2a9434b8591118a1a0430c861713f22a4427580b701a6036446f892d02da05242bdc5f70af506361ec859d07a2233c5cf80ab0d461a9c02885950b160e341c481dd03be00ac0058017031a10945ba8097119a262c0218a58881f0f6435386a30b3e19fc54d851b180a103c5d080508cff1a8c35286a707b2167c55283d1119e014433f8c1f0c72185c60e8a91171a182a33fc58b0b06149c1e8859d0d4a1a8484f8bf90c560f5c5c68b5317d1167e1ec80510d4e1a94350858b0b06194c0558c1b0cfa307c84f8c050a4e228c86890f70c56116625a847e87b30f442d1859f07b211642f185c30b8202ac33f8c250e061e445e3817b0dae44942cd86bf0fde42c443583cb0052))))) (q (q (q (ReplayFast.packedGroup 6 0x174443149a9913222b42ea886e9343226442780671059267e287850b0e29103e2b2840e933b178c2e6499b8ae22b3a4c6c06900ce20f2409c8130721262e28d89a89313146c23e498782fa05ec657498583360bb40cb48898402005c29e82ed0335204e49981ff1112204a4c1ccc5086e33324bfc02b079520ae42f8839007e20aa4bac01b032525ae3b88759132d25662a483f092a71394071494d8396065c4a4c009036924f601583ce9113006c499488583fe0024409485990ba0494496842790b222542e188968847109c2c484228b8b216444a85c51109217642e888910ae170c446493582fa332a42ec85d0b8a170442f485d926a217249dc5e3115924d62e388aa926705e40be8c9c926318b431a85050ca124be2b9868e925b117c2224929840604cc02e49278ad21a3a48dc90d1ab92466032882c92270bcc06e48cf8a36233a480c4d9091123f617381b291f70f5c1d048f5890a2c3c24448f382f205ec16f861b8c360702476c47111c709242f8440f8a06103a46fc00511b710d420348cf880e23368a2847e918b0ab41c848c3914622b432c887e917b0b9c41148bb86c203642b88164915f03ac01583610aea03ac222816508c203641e64883800a10d4368c4070da201ba43bc027036d215610b81e8904708fc1988390902b086401181b28fff072c2de47fd85d206d23e3c69307211e0600d877383fe204a364c0230d911db60b8817511991d9e0b88173062a046236ec17702e21b2236cc6dd0db11d2600d817302ea453a380c6bb07451b760ba801b02e605f4056827d15951b660bc8ac48d93086403d46c3807e208a360c01500ad1aee881847c8d4f007405746a582e605d405745ab87ae16ac1dd911f0f8d1a8e23685ec8d43031c1df86e90ef51a5e1ad856b022e0582342c521080d1a0e31387aa8b33170c2cc46298a0a193a2fbc501090213aa2f5c4e10909179617a87668b3308bc2f345958ade0d8c314868c8b230cfc339458b8492025a2c1c27b04b515ee09a853b802a02b229ac02909ca0f3a28bc5430a92121a279c05f00b2090404a41378b0e04dc249c49f08b302d405782ef229510a60e782ad036901460288a70881f014436140e980a203a2205c05123250fde028876c8667014419943f180a216621c8c05107210f0e479892881f703ec476439d805e44721c6d1d30fd90e2613186048707005c02f437b8c0a11f4128c79d0fd906963a282528287004c1d091d5030d04ae0dc819880a30144576412980321082055c39d0745022e892875d132d018640a87490251014e3ae87ef0b5a23d431140518156022c2ca858b00a61b742108ae100a20694030867d183e427c0958c051736146c0bc8142834b02ac02986dd07ee233a095c0510156427c602812b216a09445ee405195c216542c580ab00a61b7421086a70d4a0e341c485b90b06014433e838303aa069446288cf213e149c1e1851b04020fc20d2cae10b2a162c05580530dba1084028867d0b060dec21481a50a4d0dee1c18ae10b2a162c05580530dba108402886850d061a9c35285b70d461a5c1c6837b0a2e14843298a5914ba174c2f285d1133e291c10f80790782018c48d8a4d02d2052c279857a87072b842ca858b0156014c36e842100a219f44de8383158d0146028806087e31a9c35183f112ea261c2e089828707103c02989bd15c216542c580ab0dba10841c48383081610a420888c5213e1aec1e18bcf04a22fb414782650ee510a635380610d921e0452881e10ba62672205c4290d4e1a9402985b707a216e40dc80ab0dba162c2c185270816427c01d841716222fba214c40f0b2a162c05580530dba10840f7840b07e1103e055851b081e427c56b440f82f202ac02986dd0d4e1a942db83d1118a2fbc8e488108817162c055808b0b06149c84f85ea87e307ac35386a3210e1b221cec179239107e60bd86d8825705fc602851b0b16160c29380ab00a61b745f4859508421a9c2ce86a30b223074259849114922a0453f84130816233c0fc820112fd014e56e80ab07e2427c214812b08ea1a9c35286a30b2a162c22c805311c630a41c984110c161084245839d0bee474c2f188890b35014e21480530bc6236a029c05308b20fc4214812b0d4a1a8c2ca858b1846124c305842117d6122c208839d00c21dac8e986530f0e166c002840480a7116405583f1213e10a409586a70d4a1a8c2c1838906f6014c33e840f1156220c45786170c32168444f887710aa137c1e082cb12b2225c0d38b3702ca21b4035884c881f103c208853517d5103e2cd91d3081e14d62498c22881f014c09580ab0d4a1a8c2ca858b0842297430b8619149a276c6118beb081e204485a8b9c88b3199c02980ab07e2427c214808b0d4e1a8c22c85e30cfa22ac847875f0b92105c46290e316e9116605583f1085204ac23a86a50d46162c2c185f70c7222bc89290d10eba1d842d68a550bfe06e4131848b08b22f7c46f825e88b3098c1328099173910a605583f1213e304460b8459182a199c214805288b302ac1f8909f182e30442ca858b092610845f3841100c210a633e8c128287423c3c390d121ee050c1ff42518d4a1a8c12843f187e20fde045890c87e3162c2c185270d42165421283f108520fdc60d845902f605f44548bc317ba19f435d8c1e88b32c2401985950b16) (ReplayFast.packedGroup 6 0x16342128421003205dc02b81eb02e204740448b7f046a05d45c28b8b0cce173c3e687610d4a122c1c480ac86e32334202423596fe05dc0b98409157a104402e86af158e2dca0b3c17302ea285a044caeb0b0a0de4347808881f71cb43b184ca811316341c0867302ee05c40b98597092a0f0c07d88c10112059c11682350e0e28f4512416782e623ac2c683810ce628a429f832d02e2243c2b1835502ea23540bb88c10d32059c2cb838b09ea0dc41d3881d100244ec30a845d144a468c2ce83b9144e16bc501845b09fa131a1dcc17311d616341c08673145214fc0b8890f0ac605d446a817711821a6436c81670c2e13fc50e87b10c7e116c228866714060ee450883c117ed11760b383a70fce05d446a81771182164c1c3845d13c6131c2ce84ff0c9e289a27ac171121e158c1aa817511aa05dc46086990b260e1c0b382df05aa0b8c16d894b13a2289c4df84f5144a11742d8864f0c1218543138a192276287427787c28b6316742da85fb14061f9427e87b089eb165c1c585b1234502262c683810ce605c40b98495078603ec4758a290a7e243c2b1817511aa05dc46086990b0a059c2cb838b0be2289411a845d0ba2284421f844500c613d439886c5011113d627a84fd143a0f0450143c382e205cc32c8655078503ee0b881730ca603ec4884ac782ee05cc1c0838b040a006402c4abd95e6105c5bf4abb85ca0b2a485c03906021484342867d12150c2e185825e931b2a844c6494787ae251a558c54702712ab606c857102c1182617886090ca12aae1208096895b00d400344a7894e12b41f84aa582f6001a3f4c0390fd11b4621a82090da12a861e68461079d2a7e09e80c08253017402b854302511c2e3ae870a953b128c8f54a9b886a42f254cc78d080d2a4618a8a788e7f1cfc3cc825308fa098c543c48b01692a062bb868c94ff09fc3084a718436084c1c8441f8032107a536c25f05ca098245ec357033622f40cc4a6b807210bc4b790a50d0929a61ef83b094bb125c1d8475588fa44d43304307a11e27a48ce414b868e0c1c3aa814a94b30f842dd47f78b1a16143fb84750a4d1f560f787d494af09fc0cc4a5584c6294617c8252949b13144824a4780021c021bdc66706f5290617c8118946305dc0b98a408fef1fdc0bb817102e614540198039006e2c645778b2f166a04643b382f9164a28c458f8a41006600dc57785970b1a102421090e300562cac2178a2e9483005402c4a3182e205d487289d716760a4414b8b1509c203823fbca310b0a05dc0b881730b2e1fdc21f808100fa2514004802100b205c40b9803300722bcc08c8767148d1fde518838702ee05c40b9838107160de4012807b0dba081c0198039149a2bdc5358af30fee2bc408c876705f22902526c17702e205cc02e81e102322b02518ca3102ee05c403e842b0812145451747f782e205d43fb4a318b0a1634518852c949319043064a4785f205dc0b9820703c2015c5234a318b2e16345188424948f2bc457b8a41a3762be2518c17302e20464004817700ae102428a81e1010210ac517c005103528b633389d4943f005455a466d865a19b250dc1eb031127ce4f98a22942f122c0584a0985da0b940da49f98a3e11fa4fac39106160b1a4f8c4311285279e21b83d70775278e11a845d0bf527862bb8164938f2784130914906b6058c26d89c693c30d8445d8163138f15ac24449c58a3e11f24dec5090a020f324dbc02b0a5e14b42b384d7079d26d62be85890889261e015821d00f60d848b7426da2ea09b249ac28d033124ce28286488577009c15d81b6918b130c23d4885825e0462412c4630bd9204e0da835f05ca01422e2c9351026261c41282170422221449986d90bde171401581b5118a0e4417288dc931b0fd41e648dd83c60652462c1ff0a7a065c0ca801f0676108c42e45c5910a261c41282110bde204c10c893302fa03ac44a81e3032a109c2e2833b22b9204e4c38825042e084449986d90392204a44ac983138921a61b4857702c520960be8ccd10d224d436c8987126607fc0fd8895118a209444285ef03d605f44d4842b11ba178c664498586c20e4246ec005082e100c46e85cc904b221449981fb0bde08040ff882502fa36046be8d850bc6230e43f88c31277151433948c586c6231433b4895926a2214499886903f617bc4c3916f0f4203ac49d817d1306333444a8cc8927703ac0be8e0d1c12271444ac5e3112921a641281e890c70d8c3474825930e24cc0f281e7104a063c0cb81c7126607944c381e7104a063c4c2832f110a1b640be85ef07220d5c1ad835d22de1e840758869104226a404a901f200a11ac21885c4831f00240c781b2904b079487a893290432084422898d103d2086431882100d62092431c065131a218a434c17d1c12382c7068869127522164998987039626dc2dc89490b76143c36c89bd146622140d88009032e06640fd89b4938b38342178e04937b24cc4c381cb136e16e44a4853d0db2084410b81e30722065c0ca833b003e108c42e8934936f24cc4c381cb15521b644998987039607fc0fd81e30be228cc0d8858f08da00243ff819905d626d61c882bd051a1eaa4a4c1cb05e20bac456c949033122ae1eb839e90ff21fc456865511551c0624887009357195432c88a6935326a4434c9ab10d2175c44a49ab8ba6)) (q (ReplayFast.packedGroup 6 0x1fcc11a50fb80663512878c03700663472877c3c1128943b6320860ea1d310ac29a50e784021f7a870c6410c55437e2908404a1b319040cd90d78c1e196632c860ca1ab0f8c2f850cd872229c4865c31303d14326186820303d1431609e867d109d28ce25a8234902728cc0e581991026065a095c12b0345309e318862b184e0f3a861c17d217f43c485f50c18a4245ea4ffc66513fd42fe14b8b5b1476068a85ec6110c160bc43144bef82f62fba3d9d1d321621ecc1cf4f019cd20a5c78043a78cca0e9a85dc51d0072104451550b986ce24ba85bc5750889173620c81ef0b9942d60bd910891d30a5c47450af841246724f9c29713e542a61e8848b07414236009908ca14f104484a509f89ba0f3a84dc43d08760fc284bc4e3087a0f3a84ad1d321621ecc4084bfd97fa288a501c00123a61e7450183a2945728ac1d15091886a42ca846c1790d71422e0bd81791ebd421e5f4807e83af14740eb50858dea043a738c79d0fe9389e1318b5a9b0b1e7c3b78a049afb474c3ce8a05940a0e826aec4c50f5d30b614b90ea985719943094c298c62309e1b1892e984b0a6c11a4c2387ca134c1e64c21807214748574aed80722bb23d4c4110f512a6601c8431095a2a6260fc2eb0ca1307621887f90f1d306e26186b90b36447c3ce8bc307fa11fa60cc57f02c9305e86c8a2292bf257c5114c1589861e4a609c4310fd1304624887ae981f0f5c5dd47a9807214743d48c0b892222c2604c0351a99301e2ba8160980b12444624c038062001a477c4c3092223bc5dd4c0182fa147c18087ba97ff106445548fb892223ea5fec10f0dee1d0a5fdc74304a52fe63338f6c97ef039c0604bf5a39222aa5f9cb3f030d2fbe01a86b897db199459e4beb8c6e16b25f2c1bf17c923f647e81b697d309145ea495f92be1cf25f3d12312f929963338a6497cb0a5c0d14be381ce03125f0c2ad036d2f7e2488bdd84ca171a5ecc3d719492f5e10c85b097ab06cc0db82e703bd16ae2f185aa92d725ac1dd45cd8b36423c3db91d30ebe433c40885cd0b462d0a386c70d0b9924163cb89050dc203fc0634bcf858206d2407c745101d28a62618a288f37147401c879a979b130c28e910c979715f42c4843e97930adc3d04bc7856e18c25e1c4c3077d28ae515876a9777130c1de4bb98afa161c2744bb38ace2c3a5d6c4b512792e9e1e8842b12fd2e8626f83cc973f06fc62e4b9d825e02ba5cdc5890a9213ca45ac057116a017a5ccc2f10ca12e56177850722952e4e0b9817700ad2e36091810c970b0f5c62e4b7f865e0982591c339066e2c8c5bf4b818ec218125bfc37f06720cdc04a805696ef07341c84b75856e06c25b2c1b9030d0dee28d837a96c311ac2104b538cce198259ec1890b9e1c363af870c96770e4459cc35f04c12cde1398390966b43b423d4b2d965a2e4a599c58f166310842794b2586ce18b2591c05f08d6015a58fc3570721235e0db88d703652c5e31c84fa8fc71c4c10387e3030d244e2648dea8557009c155891303692c466ea842f1b992c360ba817301592c2611d80948f23133c1f285588e1f061c3c8870e960b0d9c3474afd8cf618b257bc7130e8a2a3239dc73b0c092bb628e840495d31c443a18a8d830e06e4546907e95c30adc12e4add85ea194256cc2b504b92b5e11d821e957b05e436b8013144d2ab601c86b890c718ac431863089ab00a41f284d507992a0611e821e94c310441ff4a5380522432514ca270f3e1e4a513c039000d28964e08df8943b099452f4a1989a212642424a1785ae083a508c4dd0909282e37080c4940f147401c90be94070fec23e48f984ca23e24fac31504bd27c627289e380520f324f0c9a7080927460df8265030d270620880aa937f00e46e449af86120e422e3c01302f2434436b80ab0ec21c4c30285c70311269633385ce92972a9436b491f8a3643e2488ca230cc60a4433d8634921f0c0428f890491e714ac04448eb8602147c5c448e7a296453428383c891ab02b48a880b4919b1e7c4e2479b8f3611f2166c037059913ee0be84fa8fd700e43f548c782fa4702460c35713e922de01b89f0903b05e4866480182de23ca27ac009135d0d0e1a184f48fcf05f425640ab802602aa09bc015026d19b610b81b283b714fc33641d983b60e140ec47b9802a1ee22fbc5650bed1a1601c868481eb05d407a45b1804e16c23f2c35d124d1f361b08aac8c13142c30447c386d22a023d8c36913c1179628785e48d071414341458b88e2162a34ac35d0d291dfe2a785908ec7009c4e043418aa60d02396c5150e0f12d424446c5861209dc12d4659867e152c339465387ae204230bc377070a0b0a298c30914e114be298857d0a5d17ee26483bc8bb7082487585df13d21c5a2d8c2c1036d16be15c825c89ff151433844fd845217ea27ac31b05a21af2265ce27085e38f224ad0d9034511760b881750012037a029c63900a501060bb8173116e0104473445b885642ca1b6c17702e2247c4638065134908d633e8624823b0a0412f408982e205cc08e8089171605c40b9811d01120db411a8585070216341bc867308ba1a3c22d8a530cb2298222ec58506f2282c347845b8efe194c32a8a06878719042db43b98c8216e21d3c2630c210e263e985da86db16342cb84210712109400c817302ea0db21c4c1730b2e) (q (ReplayFast.packedGroup 6 0x1a32477c00904fe097445ec8bd04bd23ae2428009081d231e83f873d212617ea431c50f0c9101d602c846500ea13ca207c40f0761203e40b860e900300cc20984048f271e4c8a28aec881f0ecc20784868f330ec41d7850112b11e561f18a350b6d1db60f781888eab04bc45a47278036430a390c03721211c6e01b8c1c8dbb00445ff46d1806e1b42118c231100112fe012909688fb009c3b642fb85de0a3a137c0c50f2a41fa076c17d04de130c4a382fb07aa03b423e44b988622f3223ec011097231021eac26f098605f44a3826f098603b417d8013182a1e5c849896f1f290bee25f826f84de2ab4006915704de2ab400682fb08fa002c01283d51972439c3d48cbc87ab1474009801102fa0a5c0eb8c5f1a1212441ea44b999fe1ea48738d0288fb2ab4008817d03ae310a1eac13d001a000423e87970f321e7c37086f30e8a2a7c084907f01ce048c13180ac8733066c478819685f72ab4009817d03ae329a137c17d03ae33a20e2c17d0d71063e0df8b3e821711b451e40ed8eaa004c00880ed0216130c0c781cb0a7a20546098c2e831f130c60a8797212625bc6544105902a008c36e821d039e2dda080c195031e065a076c59d021603b425c8755002204040e281048203004c0be83991ed503b60768100838b439c61b41058b3a03b465e87a9197103b600984c3052e45fc38d87432102068c511907f044a0bec16c81c50e4e1c844bb917704de3014477879707aa03b2081c2f903d10406261829702062414082810112bd040e14b84c302fa1ad4463810313e51e5613180e701651d5608584bf82fa28a2085c10b0eaa00348ab84bf101e33ba3aac10b0f2a1d54262917a8ee7008c4864755897e05f4513878d18424172085c4bf02161d540098011001a1dcc262829b121e218a3b9ccab051a1dca407c4c50536243c6784755897e203c0be913502fa23ac7f7851f060242146ff80250ea923ae0be88eb0602289c3c68c2120f523ae01c89f2901f203c262829b121e25f47e5480f897e3f2401c89f3060241a23b9c19b04023122085c4bf0ee60034009810b0922203c431c17d217e32b2407c51f06022714526879f0e8a288c14b8cbe8217042c3b9c4bf0ee612440be87af2226449c262851f052e3fba3b9c7732236218a25fc4bf097200ac096879580561d560be91548973000c25c410b9a26147401c830102160e6c57687890dea1d0487b810f22d2288a085c10b134e243c20882971fc112e63aa851d0072446c3b99117091643b425c82630f2a0a347b64773807203dc05b9117101e122c7f68fa30f2a006c1318773016602d40cc819b05e60804474d14b0b0e04e23aac51d0072004c3aa8863222e122c87684b904c61e5466048638026344c407c039060227cc65e44bf897e203c001c51d0005203e28e911b19da445c24590ed09720a347c644bf80261d5467680b7097d12e618084b88f2b05f447444bf8c8211d425f848b21da45d419d86730afa2ee443144bfa17612fc82f47558026446a32fc02b002612441328af71b0912fe32083010a3e271447587990f3e098c89987451492288c332829115fa197a25cd0ed22ea098c3328253101e1982085c4bf097205f428f8301138a23ac3aa87990f2a1e7c34d83270de642843a28a23017e300c085512782fa43e489389d68ef30094486410ba2da042c000853f07460e842298778a27700ac86d4b65885e0eea505d13b14152abe3bb877b0e8228e635f8a38825713040954a0ba126420c1dd8aaf034103b60768a0a9407166c50186b88007000c00090f9073642b24ffc26316c9169e2f189ff0b4d040e3728103018d2416261890508fd2cd6245861082572cd423d87970f3e420c3a2812b14bd434e31b85bc8733166c88f84c1077a0e643d749b3852e26ca095c263049a04aa59ac4c1166a434a10ec2bd043a06da060c16902da030235dc51b0d75462620c8d70a30311a48c051858b7a460612385f08d771aec4fb517fa23e1e745dd8399118945ee01c851d118d300e0088c02a2eb190430543a78e82202c1d38252a2d302fc4fc43a7874e1982526c29b1499239626188e4a253147401c90f9225242b28b2c42f04a9458e33e865aa29f13148a7516182f605e47b2515982f605e47715155944e283a435c51d10d5454e1228094a2a315bc33a514f853e39c2507c51d0f3e1e34507886a955f06e455748f184c606e4478514185361314738513b8bc217723e3c7730f8d44e614c90eaa26b14743404e718a3608d4738847ea25f104c6b6469192161fc4348445b8b361e7422d512987361ae2893c1050d71448e0e5819688b71e4c28e803908b52fee5fd817d2239448609e810e955b05f4556511b8922445e0be879a934f14744d38aec9a13342465390e7188542fe85f8cc093e705f44f94a05806e375a3d1c491140913363d184cc88b712d422d83cea227124487c48f386f216341c0831711e52a6e01b8a9aa223104c69f4b3f967e0612593cb270c1d1c36386818493ff27fc2e4510b8ade1a3a5becb7d03d13c0614d8f009fab0a5c14d8fd4a1ff00d409e90ff0d69191e1f286470b6d441688083cea10b00d409e90850d6944068808641078230a6614862a97db098c5f651018c820f0c2de8247136125f6262829b02fa43444eb86e521ee25f4081847ea1ff1b9406350fda1a2) (ReplayFast.packedGroup 6 0x21f4381884922b222a407c8837068226ac7b640cb819620a4116885b03c601a2065c0430462228c117823310b6214c06582010125032e03481e10b8a1b6406581a7042e0fdc12c40cb80d2078402185c503aa1b7c173825880d3219c0348229044e021e4518231105101a643380d30086171436c817902f6021c41480691092019410587350bd21d3c0658309061e0e4416780bf10ea0b9c0e08852817f0b3c2e2817d02f60a8415180bf0172185444d882f05ee229430c88a90ade23c2065c86702f6034c043882900d22124032820b0e661d4c16b816f00861b640be887d029220dc0c98341114e1a6c1908443059e032c1c84193867a07a2065c17d10ce034c034884902f6021c414806504161ccc3a9887d029220dc39b82d702de032c43a887d0682229c34d83210686110c43982d5013620ba065c87d10ce034c043882900d2212403285c50e0605ec1b182af1152371c70080f9032626aa034c86701a6021c414816f0086171436c80690196047c4a3833d04c229b44c240cb82f621a445480cb041a174c2eb88a31126118c85b40cb90d222a434c887d0b8a1b640be87350e660b5c3a7875305c20c0c1b0815d02c60e4406582b90afe0c644178443060a0b8c16d89ab114a106c439430384c21712170c5c502fa05ec1ba82cf02ba02dc153875680d3034c02185c50db205f40bd831506120c3c8a4839102c602dc16782a70aea21d444982a100d21d4439b820a81a717141a9834506a222a443e8849062a21a2043c0d310ce05ec043820c8463010c11840d38086034c433408790ce010c04380d381a6228c118c4710be1034e2e985d51152224c23285730889021e16b87db0e66461c021808701a602520b4c315023d052607c831f0605034e2c4844b08d611c444388a30bce17042c888a6810f171402186d910b6251c0f482f906120c3c1c8809302f2001401d888903e63bbc7d0832b0652450c08640438b8a05e40bd837704420dfc0a48867008620a41248241048a251c42980d302d221240ae895910d205342ba88a911260d4c6fd8f67178a083421880871f8a005c8f341698b8a251c42d886702f205ec0b48351041a1ccc0439187007607cc1958329114e064e1a0883681a7010c41482491146052443383770ba61754454892f1125021e451869f10b605e439982d7230e021441b8329088607cc0fa82d905c201142e18873114a221c45386070cf1021642d8179027215442a988a710ba0cac0fa40438292219c1bf82210b8a05ec0428853047e091c42d89471146021c424806506a2082c39c85610a6e00ec01f8043106e221c2a88138810b05241bb85c501a602140ae81650f62251c45481fd087102160a4886702f221240328c510292219c0bd8221109201941a8820b05ae034c0dc816f03f6216c0808b211b5e021443a80b905a620bc40c8442820307ec080408590b60524433817b04422124032835104160b5c06981b902de02142e28b210326095c439832305b2110a0c9c85b0292219c42483510b8a1c0c43e831d0461034e0dc814910ce08842e2817902f605340c985551bba07ec42d8947010e212459080d28aab0524433806900ca224c424857501b203542228aa101d5064e05b814910ce08840bc817d02f621d41a582d30542158c3a8414d804e0ad40d740d386a202dc06982df103220ba043c14910ce0ddc2e289c710d2058c45485550aea15c42af88931136021c41b40d3816e05bc0bd806506a2082c16f873905ae20bc3828443029a0b4c2ae887501a6226a0a4c3770326052434788a888a33dac7b6867d1ecd08c6414885302de17140bc817b0c3621cc13e91591bba04f4736414986ee064c11b823b105208e4429823d11461a7c228816310920d5442d85c502921b0441780b9046221d4191831d120a21ca360c5c5046e08ec414823910a608f4451869f02de216c108837f02f205ec40c861b10e60a0413e809b0d82257c7b2866f10b1186e110817902fa0b648b9414986aa20a40b7885b044205e40bd82df105e20640a4887305b2186a2b1c5790381052642d822110520d5416f882f10321c7c2b1835502de17140bc803f03e61cac8c38957233e052416980f910ea241612b887c90330c8c19488730e3f026c41b42df8b8a05e40be817b05be08c40e08323063a1c7c439887d0e96095c3abc2a110e9114642d85c5062a1c0c43e81650d1e0c7445482610692032c118882e832717140c987030aea15dc22888a8832708ec4148239046e08442e287570d82157c424890d002a206413e8192903305e40bd91591bba019c09e88931cda00a407547578afa216c1bf85c502f205ec09c8837007e356c13e89748abf0ddc0ae857d06fe241409c4451912608ec4be882888730dfc0bd857d0aaa15d42b888930912226c4be8139106e021c4338211047a08dc451885b0ba200fc6b7408788a208840bc817b00d20d4c2eb820d0e721cdc2b087571032021c21c855f007e130442d81fb1bc925f62e281791522257c43380690bae37a24afc17902f608446ee84351ecd24162b8889b0b8a12242bb88a90aea224c0bc817b12fa257c30e8875056a03540058017079e24147b0497d8b8a25de15c863492bf05ec4af82111bfe10d47f3495f90ce01a42eb8e4a92b30ddc11d824102c6251e18a81e8920b130484548f1861e)))) (q (q (ReplayFast.packedGroup 6 0x178c2028f630f060ee43e489a51ed1013e2e2894704be0cdc536826101a605e40bd8119009e078c3648c9a83c70cdc36c822703c60e4412181c0809f0904027820483c7151c29383370db2089c1c8824303c5089e2e2817902f60d8c15782b31eda3d9c6ee8f6b041719f44378919109d078e0e180eb0152029432b848482db05b402141c38b8a05e40bd88211bd237744d482b70d1907060bc81e282db1714130825f05ca05b40e080d30db205e40f483370722090412181c303e2078e2b3856903c507c60bc852d0d1e26d40f1c821135237a20e1c07b010200942b38bcb0a590706130856b0f9a06be2978b0f090905b61b980d30b8a05e40bd826104be24ec1b182af05663db47b28f671ed619f4459866705023da209fc85d13523f7a069ca790b89021608c806986c20982021c5c500d20214069804303d205b413882e703220662021c5c50086021406981a700d21b6409f8a70834f09dc12f416d81a621f4021808500d2018c2e286d910ce07a40fd81ff03220e441b188a902da05f60c5825e82db0d142e2817d02f6214c52b82250cde082c45389ab0e660c843a9830481a7021403480430b8a1b64184830f034e034c0b68a71072204060e38100834f171412b830f06120c5436c82b9055229c41c881fb032a066c122800902df01ec603807e82db01a42e2830f010a010c06982cb0293008486d40d38292219c0b6835306a2034a0b6c06905ce214c0a48867044a0ba4417816d05d6229434e82cf0b8a095c439804300c605ec105822d05ae229c2218341064a20da0a4c06905ce171412b816f010b02140bc817b1935021603480430b8a1b641578219010a07a440a83f7010f097c2e240858086086401185c500d20ad415282af17921b640bc831506120e440428e791f3e021c3e6807b017f091440a408782f2122444d84c51f21021603485c5055e0a9436c830907220c540218bc9043219dc4548867056a175c2e988931146092460386c880d3010c3d080bf0b8a01a412d830f010e18540bd81791eda3d9c33b8084810f21d40438867069601a443982d10086018c0be817b05461d4439b820b0446079442d408780d217140f3825a810b19f44544069838221d404280bf02f605e40218219171e2e4403485c50db229c42c1833b1ed23d945fc88a680d3010c2e286d90612021c29881e1059e0bbc13a82ed10b620bc429806904561d2c221832b0652229c0a48836810b010c3d08043017e069c176808504420752042c0bf02f6010c0d382ed10ea219c1a5806304161ce43998561230e06bc042837703a9021617685c50db205e41fb885b128e07a40f9830900760e441238245010a20a401f8836835f02fc02180630b8a1b640bc817b06320c0c18788230722216c12382451eca228c41481f10a6d069e43a88670696018c2e2817902fa05ec429822505a6082c39a85e90e9e070c15181a704e6171414086150b3a05e40bd864b1ed218e445241a7804606ba05fc5c504fa02fa069c227109102fe43a804300c6171436c86c501960c3c04381e3105e02fc39a80d310ce29c40f082f30329034e36c817b0416034c1108390817f078c41788750196021c43982d102fa05ec3a782a30c2a069c17b80bf114a212430c82278f8622a20d3c875019605f443982d122be171418786c50db205e41c881fb034d078e43a80cb010e1714187887305a21b1402180630db205ec0b681e314e20e44433822103f6082c42d819505ae0c8c12384430d3e228a0f1c8750196021c43982d10086018c0bc817d00d21d443a6873722ee034c43381e1034f078c42d40d3870a05ec10582250452089c42988a31052074c05ec4712345021e2e2830f069e0d3445488490aee1a3a034c5c5061e0c540be817b017e0a8442480b7017a05842b8889a8087171404380d30d8a021c2e2827d01a6032c02186d90b8a0c3c1c8808700d2078413890f482df07840ca40d3808601a41af86d90b8a021c0698391027f09c417388dc81a70d7c13b91ab11b9032e12d85c4810f17140bc817b010e377406581a711760ad415b8489113636b46f584c51bc9032e0bc817b010e377406980430b8a1b640658dad056a0c0c18482ab0721032e04381790b8a1c0c6e28849163a05ec6ee8b1b01a6032c03480430db204fc0b78391059e0a9443a80b9105e0bdc17782f3114a21cc429822f06360c8c43e81e110b508be0bc817d02f61af48cf84570af245dc3a781c304d218e4151422d82f205f419385f904d905be04381790b8a1c0c6e28849061221f407c88370672097a043c0d300d2081c02185c50db205e40b78087054a0ad415b8391061221f4116833b0cee22a44d58fa11cfe220c09e813b0e063bd2116c5c50086034c36c816f010e0a941c8820d8612097a043c16f01a6032c03480430b8a1b640bc817d10ea069c424834d06060c240f0839110b60b3c05f87510e9a15e48bb808710e6078e1918266810f0b3c1a6817902f60bbc17882ed105e229442980b90d3a070c16f85a1010d069e06980430b8a1b640d38259038209e41c841c184e617120d3c5c501a621d403480430db205e418a83092292266c56788690722009c3b1889b0b0215d445480e32346224c30e82f7114618bc2e88f9e82df034c0348043043d05262a9867081a701a42e2817902f60c3c1b2821706ce) (ReplayFast.packedGroup 6 0x8a409f407980d61714027830f06121b640e3839103f601e20e3c2710552097203cc0430b8a013c184893b009e0be42e28315061e03640b180430a5e028c3f280d3038e01e4035814504fe292405f82470bdd071e2e2806b009e0c3c18486d902020adc3168ae105e20e420a2c0430b8a013c18a80d901a61f94187816305f205ec03c88ed104238046fe8dfb1bf2199c43688b30bae225a05cc5430a5901e60bd89a91bf602e441d8079044620f2069c1e7009d02fe13f819481733bf409e8e8a80f305e4002817b108a034c41d884b1fd23bf4227810f0dee203433085c3065616640a281f480d703642e2804f061e0c54021817902f602fc8ac80b91bba058c0e3852f0fca3d9c0358079014639b409e884501a6175c540883c80d7213c44c89a100d62b5c43741c78b8a013c18a80d9017202fc17c81c70085028e2f584e1057216bc05180e0838f10ac0bc817b1bba45640028b0f0a5e14b42428589080e11043c484df0dea448473640b9809e082c2e283090db229c405c81c38552070a05cc5c502f205ec05f820b1ece010c02787e506121b6453881c71eda0be47b58079109e02e4331825d100a0a4415382e90fde39b441880bb0469082e0e3817b02f2171402780bf1eda0c548ac80d905f2010c0028f67161e14bc24284b514d63d7c01284dd010601e4215892083e31e2c20341c7809e0be40bd81790b8a02fc7b6831522b2001409d810f0dee203433180430d2e0364587852f0bd601e205fc0d90b8a013c1878315008602fc34b8163035f0ad43d040bf838e1714027830f06121b640d786c903e20a9405f839083e3071c3d081ae838f013c3f28042835f013c0f381ae838709cc12e41af81b21714027830f06120c5402186d9038e06bc8b7802b054a14b40d98391136a091c12281c2838f03642e2804f061e0c2418a80430db20ad401380dd029a0bcc0f841af838e06bc06c85c5009e0c3c184831500861b6427682b715c218b40d882f103e30e44123824503e1071e06c85c5009e0c5402181c18b0e14b20d7c0d90b8a013c18a82f902f20fac10d81af08561114231846508c215640e380f9038237ac73e8ef30cd604f442785d31095071e0bc88471142219444e88270ba601946f441c182f203e40e08dad041639fa0e0c17909923b9c7c690c51bc506be2e2821b07d605e449e81ae81b31714027830f06120c5402186d902f215f42b385690ad615940e381c104ba03644a289b707d6086c1528391042206be0d780f9135223b44108de3122636b207cce791f3e13247c340d9809e010c2b385690ad615940e385810b8a0c3c18a82f90db2456411380f90a62036207cc04f0086159c2b4856b0aca071c2e281c104ba05e40bd82a705520ba4736807901f1089e0bc817b044e08a46ee88e3104108a6471808083831714027825704e6013c02185670ad215ac2b281c70b8a0c3c184831505f21b641c881c1045214c410880d922b108a60bc817b0362089c124808110423772113c17902f626a47b341c18ad6159c11c8245048e02040e041c78b8a09f42e2830f06121b640bd825d03ca25d41738391047209141238081104226a40e38dfa82030844080421b856e18d20d7c179108e224445088650bae01ac6f440d982f205ec6ee8f670b8a081c10f823d0476036473680d3035e22644bb8078835f05e40bd8f67086e019c7af882d0a6a01e2069c84f01a6211206cc13d0cd6213c069c5d11095021e44f88a10caa21ea03bc2611576097a027c0870086013c03b80d901a605e40bd81af1cda3d9c6ee82070436087c1bf823d046e257c441813d1dc604642a38f650ce6109c42e85671259086e59c85c4835f013c06c80d302f205ec0438f670b8a06bc59c821e835f17140d7804f01b2034c0bc817b010e3774103826112be0ae446f8f6b040b1e143e98906835f034c0bc817b1eda021e2e2804f042e084436c808707220a941134087810e09e42e2416d9de619f477741298b8a09c415280ca81b3013c03b80d881f3213c41880bb1141036610c85c50db205e40bd808701b23db413082e514e20ce413d833b1eca04647b4866722b2213444080f9107102e610d8927017103662e286d9034e09c453840b9909e08642e286d902f205ec7b6812914e20b941778879106202e4736802101b104a62e2817902f609ec19d8f651ed2199c45940d9854e0bbc06e407982f205ec2284077809e010c2e2856b06ca05b41098077040a2a440b040778b8a1b6403b8a6d14e101de2e2826106fa05e40bd82191ece01dc03c83650ad6171436c80d902c2044c12f916100a209ec19d8f690d1e3db4333882b1166225c6ad85d1125204a4234887e81b315ac0a780d9035d089e1398258840b171436c81a7072209c4153825882db013c1b280430ad605945678205022604ec103817b043e05b41bf81fb047a08ec11c86af032e24ec00f842310ba37e44418fde840b17140f1c2b504c105b6027813b040e05e40bd8f6711063772027c0430b8a1b640bc817b01a605b44a3825f04c229b419b804f0ad60d841c8868f03fa090c0f18165056a0ae47b68f651ece356c7b589a9082e19f4222845f111d078e2e2816d128e29b4021825f066e1b64130804f06c20e4412181fd0ad61a3c1fb81eb01a605e4002817b029e20541658f6d1eca3d9c6ad88c3082e)) (q (ReplayFast.packedGroup 6 0x57609f90570a423c9a09fc51d0a363cca09cc1b3058503e65388219058614c407c4129840207a2084c27f1179041e8be810881fb095c54784868197127424340bf85ca2c7a043c009149501ae05680b30a9a04e2032c5410ad20fc2027c1cd036100fe01f80438a3a148481e403f9e4a146c78c4005808614542e286d902f2013c035808701b21224002825d04c20c24187803f00ca45bc0d882ed0722091c05f910b01d626a2032c5c5000a0984187830904ba021c36c8211166d00fe00287a1010d00160bc8043009e01ac06c85150912121c28080cb010e1b6400282190046020c364856d01a6119421f83f1102a0f0424e82450d0616dc5ea400582f201ac02780051b8a3bd409485c50086036428a84890b2a021c15b80cb017e05b421a884f10de2264032856d088a119441640058086148409485c502f2010c027806b01b214542448595010e0adc15a82af054a0a4425a80cb0db200145d18ba51f4a39fc6f6813d018e213c41e86e30dca1b9c1a986f30eee1fd43c786231f1a00ac0d980fd05f20c2412b8823020e0e4441f883b0652088412282dd233e207c8c3803f03e503f62e280430a2a05e4027806b01b2121c065825f108203f405488328253021c2e282af054a1b641088391061203e613c825e81b3430477a851b1dd1032e043806b0b8a032c06c82af056a057206cc06b010e032c07c857101b2085c108815d004e038c2e286d915b2098417789ae81b301ac04380cb01f2160406c81790086013c05f8869135204a443b815c82530ddc2f840f982c62b3c15d815e81b303ac4578575159e45ba065c08700d6013c02185c502f22f243e180bf019615d43d082af056a0582069c463102a17c40e685ec8197008c10c89a911da01fa05fcfa10a423bba043c06b009e010c0bc817b22b214847b6406b82f605e402780870b8a0c540218515023e01ac06580a9090d021e2e283150086145408f806b0672034c36c8703017e0d841c8804f02f2084415a82b7128e1f0c11f8243102a0d040d988af117600ac4d48fa101f2021a069c5c504e601aa065cf6d0a363d82035c9f50b89013e2e28a91009e1714138806b01960b9c4ba40cb809e1714138825c80d7013c1be806b01a6080409c85c504e20974174801b0159024600f819880d7171413881f10251013e2e286d9009e032c0488309061e0e440808673008614540bd854b00d5024602785c501220362035c48700d503660d3866e81972a442e2404f8b8a2a4402740bf949e1712027c5c5017e013c09f80cb02020c0c15781a72349032e021817b00d604fc05f804f0b02010c28a85c5091209842b6856f01960d7c0f48a3d02f626a406c413f817e013c2e2827d0b8a0c3c36c830907220404021851502f6097403580cb8912136c26c82ca817f010c28a85c50db205ec53f827f0c1a142c0488309061e0e440fd8101017e0744035864f04ba189c24440918b8a09fc12f404f8b8a1b6402781fb03fe0e44187809106be09f406540918b8a0c3c0fd8043032205f42e28091055e06c2048c5150b8a05ec03580d90912121c130800b0a020ac43418595056613b41e383c5135216f42f7404f8b8a013c03cc309034d013e02785c50db204041c8830f10a9013e02185150db205ec027806b0912121c069850107e201e422f846b08d202443578423003e065c2e2817b00861b6406c813f03ce08e459d413f8b8a07a44d4830f0d1d03667f485211df902462e28139002e09f40cd407981a6171403c8139002e09f453c805b04ba02441994079808605ec1c180791fc635d442e841708e204fa069c0430a2a05ec4f5806a80f305ec2908efb1a8a199c069406b80d63f5c2908ef880d7146c28e8f02809f010c0bd8fed0a423bfa021c5c50db205ec021804f062a0c2418780d900d602e40fa8ab1041601e40e3816b072207ec11382291ae23f847dc841910ba092409f4229844e01ac2e2804f01b20c540218b0f14fd089e2e2804f01b20c5402185450a5905ae2e2804f0612010c49d85c500d6010c027831501b2071c1058079061207d455880b903ce05aa0e3c0b9161e1ed20b5c5c504e20b3c0bd81c704ba1a5417382eb054e1a5c0b5860d1fc246247dc416b911a20d44388861111e214444588430d3605ac1aa82250459082e03585c5009e0c3c18486d902020e4413881f1839207940ca40d390722234022885e80f3034c027807903ea10ac17c800502f635d46b681f116a507d602185c5009e0c5406c80b900d6080400b805f028b151c296413f90ae1b0c41a40d38b8a013c18a8309008600ec558806b01b2171413e8b0f21b901e62e2804f061e0c2436c80790722010c18a806b04e2097417382e9032a080455880ad003601aa03cc06b020207ec1c280790b8a010c027830f061207d4069813f0596097413f84ff028904fe06c85c5009e0c54021852d0b8a013c187831501b207d40b1806b020207ec02180790d2a14bc0bd85410a8a150c24284b509be04fc47688211b8e38046fd8a6b1be504fe0bd813e83eb01ac08081fb0086013c03c86950b8a0c5406c852f061205ec1098b0f0a5a24ec24285870a8607d4010807f049204fa0fac69709da0094041407980861714027831501b214bc035830f06121b640bd81c7072207ec08080790a622c3c296893b0fca17ac2c485430d2e) (q (ReplayFast.packedGroup 6 0x36a311c6230c97019c325855d1819192e033851d04e1188e1a18b2e8b8f16142c6852d0a57121c245852a8b43148406d455d8a4209c2295c01104d104363b3805c808b130c2f34041873a01743b38a3115f615745b9803117e216140bb81710b1a14b429080890a56001c16a878d0de6101c202810d0856011404081e10081164e28d84c50bcd1576007855c8b231d2457a455d8e922e5a1cec2f90cd501760b881730aba29042ae817102e6171c566864b00ba00340b38ab480bb15743258acd0b42104402e8a310b222be202ec55d0c46019c1488b0700ba2f6c14b8bbe80bb05dc0b9805d0b2601640f080090739192e2ae8acd0022104c2d0c5a101b5171e3fb811a8ac310ac2b1436d8b0a163423a851b0a4e0db22aec585070216341bc83170a5a0222298c48b1455036e2b0840480cf14c4033855d01b514c603380db081205dc0b9853116ba2b1c20b85c68b8b00241d9453180ce036c204817702e60174578841716b909b600a816782ee05cc32540db80ce036c58a853102ce2d440338b6b04da17122e3c6af15e1059e033816704da2daa0b3c0db0a6210143c287870fa6019c0b3802b16ae2d1a0b3c06716d62c542c2859706f22d7c222868f0b8e10d40b38b668b8f16142c683cf09ba149c04481e706d9059e0bb81710cfa29bc48340db80ce2d740b38b6302ee05c45b5826d01b6009403e807b16be10ac10383ff0f0a1f4c483919d16ce44045ac40db80ce2dac13680db0b8e1fdc13a45c78112019c0b38b6307020de400485e5062e0a04586426d80ce145429085e51681059e033838702ee05cc1c085f502ce171c57880150d5e0164147840904da1d9c3528b4f1682122c2ea89a716a9171e033838106f200cc33585c7062e1d245a2866f801e0c922e3c0670cd600cc0b382630ece13fc5a585d5169e00442e3466b8b0a163404486230a59198e38982d08caf10243da45a18a2a17920b3c5a102ce019c2aecb4f08222d720b3c0670cae2c540b385a1169e15745788011005e09a232bc1670b42195c0338b4f02ee05c4586800900fa10ac209801107461dac3c380330805195e033855d15e1192e13680588c4705c40b981188c3f0f4438a45c785f22fea2d0c01d1619164e0bb81730d5d157600a8b0c8a63019c01b8b148a57019c5b98b2904e22d3a273d083054511f601982a088bb00cc3d340db8b0a05dc0b88597087e01f2033c5310ece05c40ba80670572028c2ae823701c22b540108ad1096a2b04575851f0b424432033c5310ece16142c680db08ba2bac033852b0b8e2c32033c17502e214c406f8021157200a45688ae70ece2b040bb848915aa147c4a784c1124a019c46540db8a62164c2c2847d001200a406d84e704ba171e131853102e605d43a480af0baa0a04562848b0b8e2b3223ec4b515ce2b7c0b8817501ba0a4423e87190fe608d4575447d82e205d406e829108fa05dc8759081040e01ec55c447d8a6211f456445c795c6171c56d45318a622b2a16dd08305b5186e87b82ce8c0f1e1c15445f9a1260a8a2f8c013030d179e2ca847e8b231644511459b89020382298c59b0bce14c40b881750012037422e8481052200343fb81730162098c2f4c2a111c114c62f3859b02e205cc0ba85310522389c58645318a6203822f3c24b07020de404483170bcb05c40b9811a8bab05cc0ba84a30d4d174625185ea8b9b009c39243a98752121a2e2c4310631166e27f859a8b43168455c45af80620a822d0c43715bd166e12585828b330f841d84595800e1e7a2c8c2a10e85160e2c288f28af316140b881730b1a022408c85288abb05c40ba855c8ac7101c2b0c78705a9157e0e581b08abb0ae406e4555922a154e3f982ce8aa30eec003877a86db05dc0b886fb06d914de21883ba8a63120405744ff8b0a05c40b9858d0a4e046a1cec387071627ea002c005073906b600281ac89d7001437e44ad800a3042238c0051405116e00290fc88a300144a5444f800a116a225c005123d110e002912883af00140eb4441800a357221cc0052225109e00286808837001487f43c1800a1c821c1c00515310d5600285cc86a3001460d434f800a2fd21a6c00521310d2e00284ac868700145034339800a1e6a199c005144d0cae0028a28865300145164327800a2752192c0050d710c8600288b6863f001454d431d800a43e2183c005060d0c6600290b2811700140454305800a1eba0cfc005033d0c0e002861e85d7001455942e3800a1aca170c005117d0b7e002893885b7001435642d7800a1aa216ac0050d610b4e00286b485a3001436b42cf800a4342158c0050f6d0aa6002908e854f00142cd42a3800a4492150c0052239001e002800684ff00144a14277800a1eea0a0c005028109d600290ac84e30014842426d872609ae2cb858d084109a6002910884cf01ec0408025087d090e11e841f14d20fc211ec4a9095e0fc211dc005103508de014895284670bd4118c23f03b908be4cf85e507c22e64048422d8cfa1762115c1c904e222b2114c56d09d5089e2858816844312c4307420b882628aa034c35b00d107d613e825c83e7145403941f1856e2dfc57041c78ad212220d3c50b090906460da8239036d05f6337893b019619ca0bdc62d043605e62828b9882db072c04c416b848a025a0b1c18b0c21057e168824d04d5) (ReplayFast.packedGroup 6 0x9c63588d506b60ba407a8cab09920a6c06286e5059d03d60138677090218c2061c013017e1a9c3a3800d025e02b428680e70916455c6508ca3025a009c0118c6b11aa03d426188c5070a0ba43cb88b50dc2030c09d916702311ce6011821c8d2b09f456c46838a4206b233bc48909b21ce22d5c5650a5916961ab83610231167e1eb8682817f004405f859f227630f22cfc0bf0b4a16ac2cf4227844e19222cfc011017e04040069123188631041eb8c4507260ed41f785e30bde108c2cf45ab8022310c0f58c471896104419445a5802202fc006828d0ea223243a9816d0372310c62083d70b56312415e87a10b4a30ba2d5cc43042e0aec61885fb0ee21d644cb8c44817f00343db82010202439c094912305f21a4c29e819b081606e413e80bf062645c41ae82bb0f4224c43dd867718ca343c6828d0b086e16aa33bc393054e0b4488f87450cee31bc66486950bf51eee6788ce919da322c29082768df7104437d47b7801a040410b840a8cef0804006812905f2201a1cdc39b06390d9e09e86d083c307841b3822b0d1e442c33b857f056e2f1c4a68a130ca11dd63ba83be83c30d9c11581e100a2096c15b867684570a941154671886200dc33883b28f5f00dc88f90b10542003416647a7806e236a3cfc0090f3713743ccc4890f1712141e78aa10ace15044de836c8ef70d7434740bf865e02fa3bbd14b002a163c04b476d8a1e19323b5c5bd21aa16e2306c56d09fd0de61f084dd079a0f24004859906f21222137c6e50e8209ba2a5c64121da152c306438186ae066c0cc82e7070116562ca847a8c3f122c30f474b92a225cc1f086c78ada1d2a17bc60f003a0154059825d05ee1b1c8a64767886a104c8e247578a4209d23a9c01b0f0206640cd823f06551d4600d89348e9f0914049474d85e607723a5c01d075e0ec422f823c81e300a44f180df01e20fd204fc09f0d52020a3a4cc8b07ae323a39cc023025e1c2c24087348e6f104488847358236059408f4733802a04bc22490ab02ca046a385c015025e171c3a345ad8e1616b2298c4850a2a14c2395c37f070a0a3a390c411069d169620885a48e3f10bc3414719885e0b7a386c76d19e91c160df85f08dfb0f5c6724075801201d237dc43105c11bde20e87b88deb148c4f546038c061d6c15846eb894628422e3cb95015d01d609780748147171c4e380a28dc70ad48b746df882e0ca236cc32f06ae1baa36bc46f0129035606a88088d8b0bcc0ea46c38012017a31fc59921e6296400482f5125625422f9c5690a4d01060208a128b670bd41954557848e155a1f4c3e907610b7616e863e8aaf16cc2f945138042243207dc4770aae03ea1adc2f70a26452a0b2c35b02c91b062a4846706d91af632881d903ba08fc3ef46b9865e0d6419546b58a3609d2359c00f03de105c2f1870c8d630a940db46ad8bf228da253c4a1094d1aa6232816a8d4f004461a421f86fe0dcc10f81e88d4b2dc4167469f9fca09947d5469b995e32f41328c9a8d2f099463e469599860f5c662468d99422f6464f415f8636057a341c5f907751a06151909308a20fe41dd467987c60db2338c40905c1192e00989f68213007425181088c4724f4550856706d917964b3813d22790de62b38541092e0e741b6837912e11756010814f01bd171e05184e104ce045c24445c580522e822d0c0290dde422426f84d50ace1634550852306d915de16084e50b410da62bb83690d1d168649e8559005606dc3de85a1131a16d485c862e8b4315fc2878b050c5d165e0fe821103d1081621a8205080d0e262f183890545164615b826087cf117c1f383ae8b1b12145d984888b0b0df4176806a8b07146c18c457985be3e3a207c0ad015e098c24587dc8213103c242404180820422295c04111dd103e020840e81f3010407c44ff80821e6211ec0410479090e0208242894f010447540658082019205fc041017d102e02087c687ef010440943f1808243321cec04121350e4602084a6871701044604387808229c21c0c04110450146020805081d3010407443798082102a1b8c04107ed0db602083f0865701041c842b9948e12444f04271806e001a136c51b06e109ae1828325091600341d84267857209820bbc157154d059e1d1810da1420ac205dc51d04e9022626d807d8a4a1222033c43123890106086807d0082019c2c28597011215e417c81e70176059c22281770c962cbc1958b2b000e0d0c19c8a0f0812122c2e2417797162de41b68b1882eb17e45e14173885e1a120b8c51b0809059e01c8037163102262ea804080fb01f40068b93008216142c685d5021a14a40f28088821b01042ea84fe817716140bb81710b2e099a03ec07d0e9201042ea8583001a05d40b980ad015e122c1318749008217540b885e50232145417c8ad517122b2a03ecac5001e2ad202ec4a505021842020c26b00ba0e7402080bb021a09b4033817702e22c4c290816704e22bbc199878d0d0a10ac03e8025161610bc57f416780261642086c0bb008201743b38af3143e059a05dc0330b0a1634086852d008200441ce817702e20de436480bb17162dbc20980db0a362de4243848b216902ee086804102e216142c6852d0022019c0ba84130a561684606851d0bce245c05d88d886f3104c008838707020e2c1bc85c70c462e2c533866b8a36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc3b747d78c9610443eb486186c6122217bc28105ed217e153879d13f1217613c830a84ab10c412a485b803a128c338485980261142200c47708011d5600a875490631dbc54a45078a0e20c242bc02101052156179909d2299214e174914a812f11bc04b48518ec6073c32286310ade16f4427c50309d121161bb8844909b01d4486484b861e070c19546218c72154c31046c780560f2c36383cc909310bc53e48478f86046409085f38a8e17ca045c1b5036e06e4103808a908b09140b74843801e30e2412c0391b8d1ff617987fc8fb307bc40f43078a3a148480b427184e20b42045c3070fb2022a31ed18b0c790696507830103491a8e35188250795125614c8494908306fc73745dd8fa6177241fc00f1a41125624a89028ae30a5c2b8461b8a36186a2dbc5bd230216da41ed1850b6d171e2e380b4907710444fb839f09160f443e0480f95120a640dc86210c6e16fa1b1c64121c218c41b189268d8300ac35c40658a120192294c5670d82121429443118a8226f41884381803609f41c08a788eb300744f2409f8042027a07dc4ef01f502ee01c80ba895712ac407432d865a1d622f2c0350bc91d5e01c87568df700dc37d46bd85ea1af2102c037040905de2c0817681f30d7c07c417b856e05ea121c01504850cb605b8f0080c30cb403046238072437a17bc4b105ed0c460158622810b0c44042440b8036102a323c0150c8d1a9e00986a684430a0411040b98ace02e219ac33512751b0628486c09073004c596440b8202102a41bc6410c160cec876456f8c6215bc3164391875e0e441e186410b0246122b8c29b1f75141631a862d17721eec2b8850506d919ae20b80330cd51cae0ef81d905ce45ba30dc61b08fd156e23184448a67118c2dd44d39dae3d4c82280ed20d90926269836c81f714cc07d40bd849202f229fcceb19d2178c67344cd8ab613320edc72b11a901860ed853f00c1027604e8118906b3a7c14c8edc90673b1414c8e968eb3395c14c8e688e470a7c81644f18eb216a2266c4f1076e11341acc4cd0e4501461ac80509063150c2b2836c8a53150c2b38528905f327c66c81bf19611f068ba87c1078520b626e83c89057268c15348298de6209e292836c8ff31f9431a46b995c20adc35c44ed885e1fe44b741c18aca0704276482380522a82410c523093e120a321c51d063d0d964f884e500520b042d88bcf01ca16d41b28642855b0af4156832a8b8f171c24245e58412179239dc025213d1c76132873b0e39207e20b82ea90370f4404547a3a3a61e743d148198562178c895481788220ae2409c0330649203614690dc87d3142c1f44259862a0962403c3d7132d2016019841305c11fde01581b28feb007c8614647825e015a321c53509ca24bc317463f87c216dc32386430a1618fa3bac775120d0f9e1f083e68fbb146c0a047658d96428402383a302462a1a398c57f0b0e149a29cc69906a6115a27bc3610655033629c84f70e621d9406647db886a0c62128c47b04a217fa3e3c027056a1cf23ddc5810b1e13a23dbc03304e919264318a5d0c911e5e00485670ad6020a0eac641078616f412381d48ee30824183473d84ba1ae635c82608c1f12842434233851a1f7c3a882330c1d1c2e318862d06ba442a35cc191036e282435c453b825e14ea379c489090e135c24d836c8de310445c384048dcb007413e83818702097235bc71508ce1092346c01f0b310e461d883c308d20e42306c2a7086e270a1f3c3cd07960f9c3064229879a08a41e5467780561d2a207c46909fd0ea625083ab07520ec21eac02121c508762a4836c820f153425940f585020972062c4111921030e1408ae0817f02fc009800d07aa002c0118c51004e31ac35380c5025e320c06180a922ae328410e8c9d090a12d433b40c5801a004c05f86a701860f5400580231646009c635821d193a098c1c991571942103c14782f105da0314655829b118e0f442de868c818b004c05f800d01861a9c1ea800b00462c8c10e8027081e0a3c17780af05e232746288c6b020e455c6508631096a03d40628c828cef004c062440f894a171c31d43d5802602fc00691571942328c1ea8c6b22fe0a9a1eac00d23b9041e00691dd01860b941488013017e087400686a70016008c083825796460a3a083c0bf0026003435391571942030c131821d193a31ac12b8ca30016008c6288001094a18ec03984b50e162e5428a8c83015e04f40918107018d095e00986a7001a0f542618c8320fe04bc39e840f0dc22f8a10ec0c3002602fc353827304f2087415782570b2e0caa10ec00d23ba02fc00980c304e609e433b8cab043a314413082f918d600348ab8ca10862293c6418cad0d4304f435b421d804608740c8832a8cef02fc009800d18d6002c0118c5122ae3284286c4c901cf17e43c740c3817e004c00686a70186039c641812f0016097401382a511a9039e05f8013001a455c65080c315c232ac12e800b15b20a440118c6b18a2132409e84310d41030e006800b017e004c0618c83193a0004013802318d631441ea813d1946039c25a84890a2a32b4180810f0de60aa2073c0bf002632740618c83004e31ac0118c51001a455c65080c5995a04f40008301018a148408740c58de2424c3c740c3802602fc64e800d0d4e455c650812f0e8e02b407380c30016) (ReplayFast.packedGroup 6 0x1634587882d156e16041fa497d801e18b24b2c5390545258600989338e42322a451c9431e8921ee427887a8bff18dc2ff487b90763bc2427c491106304344fb482b8cc6213a3ebc411002621ec24587d7107219941318a488a731f4c50540c5818a32121d4c3e1059e112c87b848b12ea00242cc4227896a145445140c5992e031464183a9044e14e41688745192a287464345398a7220c44be451787a20152113c3a908ea14bc64180c50a2e0bdc1138c9905a2146c15186bf0fde07646458c950976323c26081bf12662dea113cc830a2e03141d484750a5e0bdc00e8c9905a2146c38986bf03b2325464789610c7206fc007818712ca098c11345298d6a24fc22545178752031428b8c990a360b3c87b8c8b003a11e6260882b11ee11e228bc2cf21ee0074483859918d2122c54b44d18a522a721d6c985038300742519137090a070426884db0a5a162428b83f30759261654e84a3226e145c24284d70a590ea61d480c491d70074166909d1b9d0ea60848c8c81730f8425384a1075225cc05c83aa8c7f2964879863f13bd16ae774839311d5151625089d30c1e15142d549599706061a478c8f113a503160628c888b8319f421791630bb217041ff40c5818a256477989851e623d6c7a78993854e42c416790f70562428428d841114c220441db8b68930b004c7ad851b054e42c44008d57002a219c8558dd892b303144ac897d92fa1c7c645497d9e6613044bbc2a3212625bc7ab495992b203124bac94f079925866478c33037e2a145298c689267186430e8965126625824b8c413006642524accc990a360a9c85888011866324400a81ad2156254e01b8c4e929f12d45b448578872325238fc4c10c350b7620881ad0f6e00dc6a187791b89031664b8c8505ba323464189530189170e24381c10909031615390b10546420c1488c8b1922031484080671382081c627848b090e121428a87cd03820ffc215885689f73b9c1eb871e85bb0b7464184fb0a73323c0df81f90532321a27dc2d10e2609741318705191d12ee1c78c8e85bb323464189530b3a170c4ac894f05a21d1415187ef21061b848498c8b190e31a425d90810346132447c8a75037a06ec31284fb01822d6c18d853923160b724acc2a70026219c4ac495f921a35424acc94d12ad170e168871304ba098c531826105f20b3c40582a30fa6322c64c8c91192619f421785d90b8619724abcc4f0a2630ca4a9c013054e219c6278025129a2434619494f85320a7c72c471793261c5a4a6c4130f6e2a4c055494b871e3d024a1c49108e10e76012839d0799213e7948f2f1e0e099438247bb85322d6a316c90d1a9115be0df81f881c703744cd80e289ff18b4318856f160a16c40db87bb109e13fa356c4c1003a1ab249cc4c10d5924d6156832b164a45ba497c7f70f7a081c148819f08b624a62158bac924f0ca4333840914ed249614684b121da08ca372c6e514f1248614b81f883ab19040ea85bd06ea247e173856f0d1e18b248cc3e113e1245e25891eb22ea20dc8ae49158372434a095c01f155e04aa30fc01f235104ae00f812b0c3e28da489c02907cd241e014874a920b1c443ea48f38832059a3fcc5eb0582122445986348abf12243fc826080a3157c028894c91e3137426b84cf0942151444f836c85b70b6c875439d873a0f2a3c5c4df00521e2c84443f78056006c1fb475987c21d623f1c19f0fc60b42477c48b0a2a23821dcc1b315a60ee238fc71f1ddd23b621a82de8a63104429848eb82123b92473c31504cd238e3f885e6843b117c10e42cb8656073416548e189be120a46fcc17034523761eb85508997132c21a843120b1236e28d87b691b315a431a48cb885e2012463cc430826336a1cec4cf07392316662829718e515ce2b986749187270c15348c18862376245fc51b0a423c223b2c2630ec922f628d83e1003a0ebc45bc5990812122c20291451311180e2488602916715a458748af8c56307c31a40658c56019424448ad847a1ed2454ccf3037e328a072c4e501c903a625089d301d20eaa02fc01900bd229e18082528a071424281848487bf117c45343a5914a119c1d283df104e120a294c6ef09be278c1d285290905229e23383c8914b150c2a484828eff11ac584433b8efe19cc19d87ac9147128c24143e992a2226c00483e889ff002427f4557848e155c4d883ca8a8b42f42a2860e91431074580449b8936107a44fc3dd07620eac004845f12f1227601587248493138c124489b87c220f205acb8d01690ea61f083a890630f8402a46ad860a23dc35647b18f1a20c2298c4dd0a621a22282c7b10a090c46242831109110d7e550835f0799226634484dd0622121244bc4c30e35224e0088c3090ff004c63540af816a21fc0574891802230ba447c48b04dd2236130832f04b9222e086839e910f30ec0078c9e910732bc440cc6d196a03b4642487f85de239a43ec6a7073d1b6e6b284911abd0d7e1f2836c86af0d7c1ab837706e61b6a43dd0ed17da45d243ccedf09223b1a43bceb909223aca2d9c23f0b6521d65dd88f7118921ce8b781e704c11e3e260878e90e314441fa44d389a6409a437cfbd0a363ec2436c039006e3462434c21106120caa1c4c67d07111f9639b8d38862300ac188421b8fca086a433c0370541154601b84310aa1219625a863a90c7)) (q (ReplayFast.packedGroup 6 0xdc019864b0af6104401b8b11145e2a4c4e0457b8026008c39c810511a6086440a87a108520dfc0b781b905221ddc38782630af630ca325cdd30ee63542322cdcd0ee6352a0f8c2b703e20984191830f0c8a0cac43481cd16e917d63968318811713843fc4067991a019c0fb808b1de63c8c7a385f51e623d3c20886fb0ca637643b488150eba3d540dc88068beb3c8c0fb802b1e9e3d542d48dd90cca1e843e683108b5300dc476434f859e0b443a087131519022e03381f7069e3c7404585f51e2d022e78d8f2505461fbc78e81f700563c7c045867d0522188431288651e410d3e03381f7190616a415391d30d4a0d3c01187490c961044408434f802624cc0098f2b069e1cbe209895e8d4b3ca44d08f408b53019c64185a9054e07dc015878b0d02192c4a990a68d03086433287a111fa0d8416345a983ee00ac64180130e7a0c4414887cd096a19942d4845b054e3d2c6ea8037214d16a67a885a91bb51996364821917d22052330c2650fc5192e6e9862d806e42322acc84517a9019e2ac81f700ce3c8c78b8f1d0beb3c7c15190930bea396c01382a7216210bc22e862c8beb212478f40678ab2325c64582a7223e42c4648841100ce324464985f5109231a22facc93085e11744ab4559990607dc01585f51e7a3c6479f8f3708223ce415391d3212a204401b83d11b9e156425d87a08beb07dc64185f51e46004c7a789970bff00ac019890d1aad17d664481f71906004c01585a10bea17fc7a58997006617b22ffc02b0bfe0c444a684b508b624346ac45ff85461fbc153802b05221e842ff90a7062200dc25a8dc91bb630946d545ff9e1a0a6c73145f58b4200ac439831105220a9415787cd096a17fc22d8f4b132e00dc019800b1baa17d46a945ff862221cc3e682af054a00ac7a88997006e00cc0058ddb1ab217d610c88150d920b2c025830903d117b64868d528b571f1415145a9806e265a263d0a7054d12ee25a83ab8522116a1cec36d07c60e721c6d09d1cae239477e42fd885e160a0fbc0c519090766325838d0c0907561488b5a8387145489b415f8f9220ea062c2fd03aa057c06281c303b207dc0df82cf21ee0a8c3ae908319322da425a81a3052218c431b8c911926178c2d441f788ea3b9c77a80d90b5507667948f491e86146c217831d0b0608ec245800108120eac1e886808387057c06281c305fa11d40ea81d90a5e323c64181bf0546420c3ae81f71932112c28d848b113e17b44b1848f17ca39942f18e62891f3c342f18f0e88c3146c44b442d9e523d247a188e51cc10ea67998e6b04463d5a0e1c0c505fa07540af8c8305ee0a8c8418c990976146c14881c304c226a449842fd85fa323217fc01d094644dc2f584850b8e13640a242fd8212057a133c8f104cd0a4e217896a84cf137434484851166125c45741d583aa057c06282670752245c2308c870bea112c167848b0e8243dc5b484ef192a099440e848f12060bf417f8293191612f4216840907560ecc1e8800d0d0110b615890cf0a361ad411d8001085a061c0dd8ac3157e131a2fac461190e3ccc7ac8265054e2d6c3d782971bb6272c73543a983aa057c23a8ef501b20ea477385ab854e05043ce8dc516d20074261909d1ca90e4600c90aa84cf07540af80c5072211841338c99191631a44728c9284cf0b3c405826705f2325464c8c910a362d4a230c3a919310ebe01283e687230bdc0af42379ea23d2c4728e62844710bc0ba41d582be03142d5822302123c240ea8f3b05460b3c15390930e8242c447c8e5f123223ac79341d5846e3c9c1f081d4844703140af822305ee042479f8f271e760a8c15882a721261d6c8588f370cce3ce421783bb08ba0f446a6801907620ebc24585ff0b6d0c8e3858260846f3cdc15182a7212642c479c842f077611741e88d4d00320e42111c3791919057e062899b10ae19840af8c890cca004c11188a305620b4441590a1154a167c1fc88aa8447004c11b89a482bf057c64441f793e221ec1e88bea82bf03144cd866110ae320c64c851b046e0ac416790cf21ee11840df870512c22d0c5b484b5064606fc15390b110020a8c84185f5139207e4111829103ee18d4397867b22be057c35244619e52264c7a042378a36004c15182a7210642c4400823708c2219c4388be51a8e1de46e448719a661de46d544619a9e005443390ab1ba108de28d853513e210ac2308a6110e208dc148894a8cc3215c4cd8475018a1984772803f1e4a3c6c16790f70546420c1c78b69052212d431a867b0d4a0be41304661933619844d3866493530be433d86a48ccb11d406c84391de1198642b899b0cc20a8c841828104ba0a4425d466188ea3bd406c82a922660a0408e82f90cc2199459a831c90af32244cd88570189269e4d489ab0a36269a4d5c51b00260a9c8588801064a00dc21c8dd70ef2355243dc53509ca30a242bc85710f5269e21c89a690af004c4d589a50a36215a4d5c013056242843e4883b192126a600989a4934f3cbc4c98f4c934b3d444278f5890f711d406c8eed035a0aa415380010ebe474c43d49a391ca39524cdc99b191126860098721191d13ee77583f509f5266e64680c51336320a430c4e110c1266e64889c1091617ac4a6899a933f21944b7499b890a121c26c852d026e30ca4cbc0070f610fd626e8489090a) (ReplayFast.packedGroup 6 0xd3616b86cb000e1f4420b81ef0b9e0d34023826500c117a62fc878e8b6310bc18c45a797ce2a122c5c42f10d515b621a91c4892b318c24a8c648ab336e46e085551b7d155e4868d388a7312d43cc44ff886a1792276c2f910390b3616682a688a707f419543838a3a0e0a066c4530199118621b82090a7110b601c832487671d9c89f8b6c875b1d9c3c38b5681cb039416b43a980220c92160c2650bd108de31b862e83072d6c0c181f8845b00a439241f79bc2004468d41c187a2169a05ac48b08ee02d2072c7650699036e33f82b080bb017403983350239022e03984ed0c75019e0198d4880a707dc0298067011615ec1168c4e812f0adc35c825d0646002430483b10766119c28783f28117008c40a87a104320b042ac4067812e15ec0fb806700a619dc04580db191603944a981c081b720543d081b90522036c48b8c8b01ca0704000870f04ca399c79d88e51ea5070664682fd192503961d48f3e81b73bd477480db1dcd025e045806703ee014c2bd809701ca0adc027c851111a09841878869009e212a072cf151cb23c2478388e51e1d025e015898107ce25cc36084b5003210ac78a8f09119e00cc6a3408b80ce07dc02982c10116039404b8c8309fe17fa04bc1f700a615dc643405383ee014c12580970af6070411b830908c2092c1d6830980461a0211bc1c10af6025c0fb82550d4a08b42ab41c18af6019c4e5865303823cc47ad8f3d1bb2230411b41c19396322c0e0822d993232343e28c9281a71ebc153409780a6019c0fb80d3012e15ec2b68c97075a17fc64581c1006e10c42c541c19bb637548b28dce836b10d40cf409781a6019c0fb8053102a1e840e7857b192e092c4e582c706ae006404b8c8c82b71f340ad88f481a7019c33b81f680a7034c02981b51e2a3c4c7838f0b05461f4c787848f085e08b20dac05301a607dc0e08309036a10b4230c5b11e6110b60da83ad88c239742168f26836b009c15a81b7036a06441d680e28613008c40a87a104320ad42ac41c180a6019c06981c080a7034c64381f700ce0c2412a860d19061a9417b802b0aae00dc486866f00a6323a337cf351e6e3ce43ec8d4c80a70a8c01586c7121a0f443378053098a31a2352cf5b1eaa3cf43e28dd88aaf376c6d585571b9d183601586e304230ad410880e30f7a0eb63fe81de86130eb403342558056205410c8bd506ee0dfc422823f0dc60c5c0f440d383ee019c06983090c1a3c547898f071b92095442d8f088c1b07dc2bd8c8b0d4a11842d8cdd91eaa39a479e84c30c19118615190930b623d5c79c8e6508c237522d8c42f0b6225ba352c0270ec60ad432581b68b6329f42608e5e8adb3bd47798ee71b8a0954774430983ee019c06988150f42073c0e6810906123c547898f071e1e4594784430984320abc114c32b061207a419b825e81a7321c0158973130215b406985b1088a1a9405c899881a700ac4b980d3045202e431f45ff804e17fa166d11f21620b32337c66f1aa9194e0fb889d00cd17fe64a890d04ca30cc007834e8b6300ac31f898112e6118c2b6844489ff190427f45ad8986186a2c5c4b100aa47ac1e88409137113b625a851509d9070e0e183188af704240334577804e1ae2072c5b10582009c29a80e50aea2c0a27dc4c10bcd10b609f842682bf13145b440b9817223c204bc9391915019e0fb806708ea13ec04b803f1e4a057c78b842d1cb6239478f442d9e2e0b043d08f1f1b960b762178237806e160a0afc02b02be3b9401585770d723c1439780371b961ce425f88150f4208640b081b9108a0a44041870f0e5609948808f2082bf25f4772409789f6019c0fb809705ba0ed4216815f0f420b0411b8993193110b615b86b904ba098444680270646098c187863705e221a41958b75037207342f887490b5a10b21e1c4310a36158a0afc01302be15ec1e1415f80260c9401b8dc91ba60a9c5ef82b123a6057c502457b885e0c9401b859f1ba10f0e6ea88dd1e850b7604b83b500ce13ec0fb8ef50ca6036e3d082c113463bba04bc06709f607dc16e80130af63cac09f84110e023cbc04b80231b9a00dc06d4097812e373401b81ac812f1ce440a87a104320b040b7890d108a025c2c583c317a915ee0fb84fb05ba17fc015857a8fc7122c41b45ff805615dc39c84bf102a08640b0816f0106243435442dd80ce11d416e44fb80ce13ec2ff8c968c8b00dc2b145ff89821c7c4bb4215804608544ca45ed898213aa27dc06703ee13ec2f68f17027e3cac79684110b521edc32245ed80ce11d40fb85ed1e4600fc7928777000200dc2ff8dca8e5f158c49485e68bff086440a8f1f03721ac22f6c06703ee17fc01585ed0af71cbc2bd47c58a360f023bbc583054e10ac3ce894f12791da621a85828e5f00cc486886c8bff17fc2bd45ed902a06e410c8013005615ec019872f0a3617b4358c2e305620be48678b7c8aaf146c21342298056086440a87a10d621b8c00581cd0aae0abc1658ae502de0c2411481e90096025a397c7791ab11bee28d831e8d4b1d8c15a86e30c97085c43482608af700ac1539095214e1cba27dc06708ea3b9416ecee71dda036416e4067991a32240fb80670af613ec37d83b505461a944a689a12126192c4f38f4a8df70fd464546539dda3b9c37d8dc48af7019c0fb81f11132022c6418c87211a))) (q (q (ReplayFast.packedGroup 6 0x10ac204882d0f6a08bc1ee80648ab70a9c8e985c50dde0f4421583a111de0c62276c4dd0d12121428a848b0ac6001c215876f0f9620b21fbc01b051a0a1425284ab1699029e05383f709da0c942a7c037104913b60538325006600dc68e82010a7a13460e88754814f1674053441b80560c4439e84b50522106a078c82301e1124e2c38492893b05fc454443d802223ca1f4c58f07d1100e11c8844879b0bcc2c243a7842e21a219dc54f06750e96019886c873b1a9c44340cf819e214a185c51112a9084e1098cc0819718ec0658302842709ec10980530a420e7439d842b06150e761ce83010a4200e4012830b08560f3c181849d074e0b4a1cec3010a420e747b382e31ed50e761808521103a3fac1718fe4861700e42b14213804a084c06587990607133c1ce4213a1561e7c01282131cda3d9c1d28f6a842742ac3cf802506163a2c7478e8d04ca0ac440e90cf05f206240c381eb037207a410987990ed612d431b830286170f3418584cf073a148c09884ed023d0c2e012830a879b42ac3cf80251fd63f941d2c29b08b612d4185c3cf079a2a8421e83e510420db213dc27b113a156a16bc4df13c60e94268427b84f6029c26f82d7100e24f216bc0a71bee3ecc4148fda84f7029c13d855b05ae09c470442d78f7e137433084b50056100c01582d71b723b247668809086a1fec0cf42d780561f6401b882b05aa0b5c185878721422a54134890d1b3d100e20186619f323904316904288071f443fc84031d923b2c3308ecc88071f6401b886705aa2ba43c382650806243482084131b451fe63fc8db9086a3b223fcc7f90fb338fc3ec8e3c8ff310d4433907504ca2ba23e8ce751f2e1f647ca47bf805624f455087f88ab7029c1388df6881f0de4250863f09ae103a250c4a70941103e20780090ab625ca207c3e1081e27b23c8c63f113626c41c2864c814f1d6405346f18072073a053c78b014d076633381d88c8b0f8c1f2854c814f09ec053879100a6314c01c86451f7a42347b646458c8a0c042ae86f08f231e4426e84890f36121428a8525093215341f1882d0856117c03a90f10ac51e461388def1b5e38046ee8dff1bf60a6c22d8b5b096a099431d8dfc8de31f4474546459f4e3eac2d48fa8814f19dc05385f1885a014a0e7c5210ac5029e3c88899014e0c4425a84d70f7e0f8c408897f0c6e073c21580730a2a17c43228ded1bd60c0c6f445f1814e20ec44c80a70f220c4425a84d70f7e0f8c408897f0c6e073c1ad842b08c616ec03981b90a2a120437885f10e2242c45308e431c8a0c0c72346f19c0638846d98e2305361bc2053c02b0016137c8db8823088a46bc0a9811b014e2382425c00b0f7e135c29283cf0aea446424141b59d5e3aac0da8eb0907722643c8831109ae1efc1f1881112fe073c215882b80e6145432245f18be2098c308834101612046015879484f709ec4088df71fb620a40848fb2905314642088fd8902300ac39e8291062222ec44c87c7096a19e402988111012106c71f845b1c792026764845b1d9919e618a89f511a2002a13dc10904f50eae290831e84f709ec1d58ddd1eba3d9c2d48f648a33181c2b643ab84f60eac26e8489090a1454245867900a616344148519079119e624285a10ac3149418a89f5149e02a4284c80902310eae13d83ab00a600e42848e011f7a0d2c3d88fe28a1300e429088290a1206b46fc45098a4214243d3834b0f19142601c867887570eac24284890a12145424588290ac200dc51248299f6e0c7c6f843ab896a09c47008dff075637ea33cc9971fbd0eae1d58a4e84f71684015831111321cf425a829101d219e413d8053007220a4290883b105606b46f3482b883620aa41dce6f08363782415ce6f1cf21bce2d48e768cf309ec02980390cf21bcc71189971c8d1bce015873d05220c4425a88990de21bcc22d89971c891bce4cb8e428de3387422d8e208cf300ac39e8291062212d42d0841b0cf225fc21589b5136e121c24586f10de63ac476a841113ee428c2b646f18c0e1a1233cc311096a00ac39e8291083600e444c85a107a219e475889971da919e601c85210cf21bc4768845b1da519e6755845b1d5d09ee015873d062222ec26b87911132168433c836d07c609ea33cc5230e0509ee4bf844508c609ec49b451987a2218c28c4509890a12241e485090a4a148c33c48299bda106c73f48119d9e106c72046f39db6106c726427b855e0a9413d430b9c3210d481f42cb9052148c379427b8b760b2c13d830a874b137c1d28a9c900f137c41180290ff311142bf898c81d300ac07447bf86da148c3df41cf8c9a1eac0e787bc8fb30a6c22d47d19b5e3a042d48e88892704c424947bf82621cd22a6c36d0a46120c2a687348197148c06544a192a225cc25084d7113e1112074c98112e6135c4da892d088a118c074863e8f1f16045984771807214742b14767886a1dc23b2c43b12f11d8e143914c8e9331d44e58cd68e5731d42898c3e8e031474365c31d127e09d219cc343127e0ce2107c7bf041d1b1e2178964873b135c1ce46a5882635fa072c03308260392134c0070f1a104c4008a9304d11a063bc8c488cff00943a5466f88261c02329c1ef08320392190c4c306411836009800f1b1117fe0df89208aa3081c37f4401886200dc23880070aa20c843c683950801) (ReplayFast.packedGroup 6 0x1d408483c5912631c2057c0af19a20f14057829f0e5233321e3c01118710f1605780e9227632ba1d0cce30022312a057c0af01d2070c03a42d9894a08ca140cc89002230ca137cce1002231220e1c00d218502be08480ae828f0f9c2538280815f02bc03a8147038626ec7de41c3817e33020a3c22719c502be0748075015e338405f8cbe815f01d4000829b045e02bc03a8227227632c2057c0af028e32c2057c075017e0b246428137015e070c31d87e1197a32e407882d8844f004405f8c36828f00ac0a341c3815e0f12074c07501d2070c63741838532060a0e1cc6b190231fc009800f18e200346188c7b068a10d4485805281d301d407481c3044e3dcc7bb8f75086a082438b8966844f070c11381c3108600346688ccd086a0d142f28052838709bc0e1439989ce30b2137c29704dd0d1625182d78e8e2e745ca848484df00342518485096a09bc16741c3838632b40e18cab03860b5c65485a9194d0b5e0e182971efa10d433e85da8387004c14b872919b903a603a80e905ae00040e18ccc85af089c7b783450022246a113c013198503a603a82d707320e847b68fa11f4a03a416d8f991f460f041138b16874301d400683a122ae3daa1d0c00d0536002c01584a71ece3da433e86210eb23d8a1ccc07505ae01d4007800d00020e641d089bb197d0e8614d800b0056129c34d8b5a873331140e1c43503850b5e16b812d068b00ac64d42d7825a0ace0158908845f04f4053c3010a422ff203ac2b3021201d426e8271068a1e2c242848b1b7620c46d94075845e00cc1a2827100ea029c16b80290016005c61742d79b82345c6d882c1802e080414c8398845f09c41a2878b045e0b5c6d9422f858201d416d822e85af09c41a2878b014e0a9c8e98b570f0e2a546dd42c185660b0416d878b07410b0613880a7068a0f1c16b82811b6236f46e08dc31b7e0b046dc43c784e2029c1d0855b1c3a388c7108e031c3e19f414c86210b4238621d0c271014e0d146d88dbd1b7637046e18db3053206b21a2c2b3068a09c403a83a1064a00cc01c8d1f1b92080408484dd078b03c43dc43a1814e01d41a2879f218506b60d682b108b6145485084b51516120a1a2c0a704e201d41a28e11053e0c940fc8033037214f468f4345814e09c403a832500660d121afc01704020e621a2c297059e430c3f98009002e1e646958d31146634ba16cc4110cce276a118c1990462066a159c38100e9043608683a081330a0c04c420f844a0d1403ec31b05b2083a03ac07d06be0acc138835f0d1214543cd84dd06f20f146f082a705a2474c858833307ea20042bd8567125a01d468d43c584e20d7c1bc8c5700fa0d7c34484dd090a028c2b0805300720f12159c4dd090a099c344852505650f16276835f80fa029c0ce82d10666014c3c587d0836b06d41048eaa815f135c00a800b0e6604bc1e385f7015d01f603e831184e23152062c0331a3501f613880c500f90b6e25088f0818b1e2c62682d1014e067414b832506662d6c01980c504c630bc252874685830a6433040df886a082438b913880fb029c03e80df0f160b0474c8e9d1d361d9c6d842c1814e0ac486782711b7236fc4e88dac81bf01f406f85a1058209c46d842c18b42029c1bc827106be36ec2988db281bf029c0ce80df00fa09c462640df89be00a426a88230dde11142ba911501be1eac17482c506ee1b143b54281881e18fc1f482c1226101f6053807d09ba0b6c1408311052218c431b82711c1238347058ddf056206fc2f184f08623029c1388e090ade377a140c2db00fa029c14b8281014e0c440fc4281852e1bac14042db80fa1374053837905b60a5c1388e0b1bbe380c53d89c085b701f41e28c5500fa0de41e280a7006e0b6c80f89971ff10f161bc80b7014e0a04192835f833a00cc01c80c506f21374344848501e2122c2928645105a21346948d2d1a362f746904281806e219c16d87430502265c83c89031f350a0682289031ef901f6053807d050207e4153886706232e7c628407d814e0a0403e42c188c61e42140c297053e334203ec07d014e0a0413d80a7016e06741688333018a212c3cc8795096a18dc2d5407d814e01f4140cc65006e1ca4814907d05823e7a03ec0a7016e06740fc82d103720ccc062807d0c6e16ac25a8489090a148c292850b06da191429983c884f7161c2bf84cf06bd01f62de83e307ca0f1403e854c81e322941ef8420814f03c42c280a711320a04078858500561cf415782a504f601e60808079065509ee2c2802b01e21cf41488311096a1e2c44c80a704f61f64029841b0ab215547708ed90c5714841e045558aaa3b5c22d8ede883709ec2c2802b01e21cf41488311096a226420d862b18c91f662c280f100560c4439e88bb0cf118ae2aa8e4908b63942140c4a50c76133c07a8281164d0fd624290a90791099e13383f48c1310243ab42b393ea293c30482b30d1e18aa3e8c7d9025e2a443e847d9810a0c5403b47d1862a293c1ab80768f97104c15890a105c22e9c1cf476f921a345a078c585113203c239dc5210d0a0c043c4874110162442078c585014e09c40788c548cc319f431040f181e2319c632802b189a0a8c3f78799096a309463045c5921a3482078c6ef09be208c222857505ae03c22c2c27118a508be26e88b9000e1e3426e8563080a)) (q (ReplayFast.packedGroup 6 0xe6e015804b079e243461f803307350f3e0258cf7086a26ec4028c3e8737012c62d8c3f102a104c0dc8cf5212a2412169c0370066347a14dc29b098a0b4c4478594871344e489f856c863700dc0c1c183064909b625a80bc846b146c11a40ad815a02ca083c03300f902b608380ac80fb146c209807d140209b2181c0330f950bae0088470859300dc0198d24858b0cac10b82ba853f0a9c00884130f6509ee28e803904ea0e6c5f742698e8a28e20c7c18f0e7508d61cd86b4845f3f544198e84842700e414d822e831f12d43f440f1802219ba025c78b0095029e01c80a6819717544b682e9058a144c1ab40bd8baa25b41748357058901e600980111ab501a620b87b680cb28fc897404b80ca00943cd804b070201a2033c03900cd01de115807880d302f4034806506061bd403b40bd80ca00943cc407780ca014c012800b001a10b2034c04b00ca0094005800d017a17c418a807700d219e205ec065004a086443988150cca2f543e6823f128d01f600883e88097019401290db009601f47ba82131b06003c40940b985a21afc14f8a85122a16aa03ec065004a1c940258c6f00fa0a7c0ce82c9009601940128269198633346658cd3082219f4078407d809601941098caf009b009403e404b80960194012890d025a0c940198c4880970fd40c7804b009a02e403282a721ca0a645ad8025017a032c34b8c6a84271de403240bd80a602f418080391daa429c73f418f80ca009486d8065004a2434032804d0b3a0094096821300fb08643d088fd06ae0b1a025c04b00ca0b4414d86e901820b3c3f98b5b21ca0c6c01280630f3204b425a807d0649012e1fa804a8297005c883404b853601344eb80b9009a012c2ce80e90425012e17c8065004a08643d088fd03d20b1c1ab89870096002a026c3f5009902f675883011cb5013603280250e4a013405e829900ca275c17c823505a21afc01281f92102081c0f481eb0296063c76785391011063e0c78e7705d639e211ac18318d5052e4208ea681ff00cc6af40bd809a02f414c8065004a018c86190e505a20b3c5ad800d06361ba400387f301821e6425a807d81fe01f205ec27b017903fe3128235018e1a1c07f814a84f7013403282d105321ba406082cf0fe62d6c872831b004a018c48687990d4e12d4199807d0c4a08d40638687029502f6026806505960f3c14c882f03f1013603282cb04f601947458e910cfa3a1c0128e890bc60e2410382a913d21764215808300fe1f0c05e804d21b639b2026c0651d16178c33e8025079e3a041aa800b1a6a10440268a5a879f049c03242cb85960c2213dc27b079e0fd6032802521b50f3e032830900ca00944868cb719360d1e65c8355186d09ee032802521b609ea165c025043220543d088fd058e45c41b0812901061aa403d427b80ca009439282cf0fe61e6418484b51f7a30947db40b980ca009413d83f5059602e2078c9dd08b612d407840b981720194012827b07ea1e444b94269a2a215cc1e74225802209a203ec29721ca16ac0fc82a716b60a8c34e86e72106031c8408347044a01f2105c01104150bae20882ea8197032c032440f874610f43f243f5804a1d921f4c41312f620021f2c4130ead0f7e018832487bb1ff48a54079855e01e20e3d151038e19d21e3c26313e906d63a082ce80eb1db42dc4065821201941c08075036a0e721bcc3dd114106d603a800d036a128c54e9137130a12145ce841d0a0d0d9e09e85210da106d60da838100c906d64dd8075058203a40968029036a1a241f2851500a60de40098c7106ce33721bccc6b06ce32a20dac07500ca26ec160812d005206d43e88052836b03a41bc8013036a338427f8cdc86f331ac65484ff1955099e1e38cc2826f081c057c2f9025102567ae800f1acd019605783790f16137403a83df012a0cb4242813707ca1a24133858d0a5a20b42c080650b6a14f204ac3df015e0de43c584dd00ea003424288990d12127c1fa82670b1a2c3c41685810ad2019431a85b50c2e066404a80a9233602bc26e8689090a0fd458785690c6a0a443c583df06f201d400083c507420fa4661822f05010fd6057889907be0de43c58075001a0f941e282db07d2430c66143e991320b6c3c583c5001a430c1e343df815e0de403a83df05810de61bc826709ba274c1bc878b0d12121429284970a9a22bc1ee882d0d1e30a41ba865087bf01d41ef8ce303860e74057878b09ba000409b88990d1203a41f280530a5a15a431a8291045e1ca475543e589ba121424c86890f1601d4006812f0a4a15341f2884d00b211bc41643e589ba03c21efc07503861e2c009887f017e326c14b872919510f2614c834583f228ec5ad42db844e32c2057c075001a479c05741c39986004c64e40e99212326a057c0af189a042407480af00ea0b6c62981c318a90cb64488c5685b701d405f8c5683ef07dc009883e81d302bc03a800d028e03a416084a3153a0d142cc840900a6151416d8b9f092a315216dc7571bd90b06628801318ad03a603a800d01d2002a0a3cc51001e30ba074c02b18a502be0578c6f015e03a41e48147058231fa0a3c3c9007602bc0748075001a0f7c0a382db065a44ec747432da2760034324849b0c660b247488e891d0e3a34333863913fa2a741a2860906590f7e03a8c6d005602fc2ab43c9815e) (q (ReplayFast.packedGroup 6 0x43c46b813b21de309a157ce9b1d321acc69b42298046086447e916f009a0b1c18984f4835f06bc1b8821900461e8440a88fd055e100c1144579a02e405418386b08ac708640118105042a064c86487970ac6149a2bac2fd1a1d15ce2ee82a280eb01d42dd4569a01a3fcc80786dd1af504e639c802317c206dc84381388ac716245e58a208ab70d2c4664559862a078a1f4c2910cce0fa22abc4ad1f1105862c0816089eb0864864802309ea165c0aa88fd0655095633b82548a9b159c29345458a36120a29cc5470a4d03f64868315149e27d407e88850a4a0352284c5250a11135e84e8315029e135a299c2b7149d0dc610c8a4f13ea251c1578371102914c6527805284af128c12b90c680930124291c14f013d10de21b8ca888cb14b421fc2a70a2a447c383896e886f10bc21b823505460a9c84990b112de329c25a88b914c110de64f823506c710bc16ec4a305ba121204fc0210432027c0d94049829e42744a286c908ca012421f8525237d031601b80c484ff10bc13f42dd896a230a11ac3631f220b747d08437000208d221bc3631f22148c6b1827106a237a42898e788803110c029436385ba0d8c2008de5086e00dc2bc440186c610bc16e853108020004153911f07760e5c17045319bda146c2968de686c70d8c651452d885e14c21b1c22305ba14b42998e7f085e146c221859f087244340298e751cf612d41b1453380420b74005800d085e0a9c23884eb223e42c423b83bb072b0e541ff4531882208ea296c2dd0a5a0a9c85885ed1f3a10bc28d8a608a5b17b47d242dd85ba3e447be852d1cf2130c30d8fa08a5b272c6f480370862160c7d045239f4219ac7cd450b8c0e05ca283c13b0e05139e01c86ca831f10bc0c74369885e13fa16ec2dd194623946564193843204141868193023d0b7664f836909ce39cc73f82dd1b59139e651842f09ce006465684ff8a3608ec49f831c89e3262c245867089cf17342788c9b054611840a384e689e3326c6288ca70ece32921b4c9cb18d50d8e87083630c820da408d83410e1108de11b860089db10bc3b844e79bce37b43358d1a87af0f5c26fc2a321260ef4541810c89bb0be42c844d791a2097a26ac4e1091109fe2b1872d04fd133e32380711109095e5ce82ef04ad1286011872487d309741f48322893710dc104877487d3098c31b860087cf130c42f434f93de07a218dc51b07d102f6015872501790ace40a826d8f422f54148823f0206275a05ec0bd006e09b4015802518a509b605e8033069e02f40198037121a30ec6178c410cca1e846228c430d46108c1b48291082220642f1849b13ae195452d40bd817a0acc19240bd87520c9205cc0b904da02f418d839a872312d4898431b863600dc0198c650722312218dc8bd1a2902e61cd829b06360a6405e826d07c2128401983e7004a00a462684c501710f9e4a883e721c612d46258e7113b109b614d84cf04da00a468285ff18fd133e14d839b05320c6c13680250052060c2b78b9f1c8236e401c80330a36169c52680531a4e04ec17c88848943060c14d439f896a10ac898429b817a0e6c13680090056009462980370a523302136c725017b0e6c13680bd00120094014839f09420e6c009847109160a6414d90e503062d6c18080370066098c0298747185d0a6e640829b18cd0e7e05e826d19c2009426a40bd873e02f2250c0131a2a146c15390b110ce20043408c64873f0e6c009908d0066126c15882a721421e744ba83d1073e104448688c68937243462540bd84da02f426783250066128205ec26d053206741cd824b19c6146c26a8cdd229e39c424d8c71096a014c48680bc89ab0c6c62b44cf80020b2e0c18ce084db0b2c074839b04da009401482a70f3a219c7008dff02be36ba136c26d059603a41cd824b054e113c3ce805310ce243426789711aea146c5b484b5017a35cc2138d34899f43c4700807d1a3909b616580e907363eec1368009004a00a46f88e81053700dc14d426d8596092c074839b00963ef443784831be22434136449b86021a42136cfbb089e0a9c21380530f3a3a041368b68890700dc1f4c8e30ac50d3e4868c3685970b2c24d839b0cbe00ac009824b089e0a9c1a780531afa098c245886713760fa4167880b054e1e740158483006634bc6958d2d1a6219f4497851b12ea196c2da8c2a87d3205410c83e90099131e28d8068894324346c5449b99c2337424d839b19c6146c153892f216206e43d386b10432315a24dc02b075324341ce434780660ea2165c2cb01d232dc65882a7068e009424ac86718a50d1e486834689070a9c01584c7212a104c69442cb890600ac12582cb121a125424bc037006630ba24ac2a70056131c46390948907092c4dd839d05960e6c153879d10ce1efc25a8b691c45118e1328cde883737c42898e808737012c65183998836118c1cc804b0cfe316a1ccc39b08c6106c01b804b19ee060c67d8919073231d2231c4830096316c231804b00661de461f4483806e012c231d08d19ad0e6e20d804b196a00ac3a5839a8837106c025849d19e633dc1ec82a705a2316c35f802517ca1d244b8872a8837106c0258cb485970b2c015881504320aec5ea837f047e09140f486c9029e0c5a222c90d1a49106e44e839b809632d41cd8cd687eb00cc84643e9829e027a1e7c30d03d1) (ReplayFast.packedGroup 6 0x1f43718559042101f603e808b086d0abe21884f084db09b474f88fb1d3109b66078c052035073601a802f1a9102f601a826c811701f40458309001a02f40a382c1039a316c8ee82ae817b0c240068001011601f405e81c3108607348ee8cc708620d9205ec30900260034000808b00fa0e2c188839d23ba04bc67181db017a337c3aa82650406336c07686670862122c302871d0fda0be4858895d08910e2e03e83110612004c0c98cdd0026000417e8ce2862301f4184800d05990c26184831086e30b4c18c436599a631bc26188ce861309c4184807d06ca0dc4153911f133e31821b8cc5b18ae3184633851b0a5a317a1b2c10900fa09c462d8c6718c2146c21785b109fe00cc00c8c2e81cf10c401b85f501cd0d5e275872d0b610d36320860b106e05f2184c27100fa318c630842f04ca0ac48678187037206240f58b5b0522207417c82a321260aa44f481e9040e15cc2ef85e10cf613ac1dd84b50c3a0f442d186350b7638fa0e6c1cd21c50bee01b83c28117022c2f88c87038601f40848c55198e12e42e68c6e84db00bc6a3408b80fa09b42f8808b05820bec0848c5a85f7009c157cc4d04463182045c5f1002601f402982af05f6337400980010116337c17fc81d0602338a17dc109055f01f402985f1002609b401380d318e212e466b429b885e0b820a2c565028909b62f887250751095e218868484933184626884918c9029e6e780311a4901f6053807d194103164868d6080fb029c025807d1ee23ddc28d8ddf006e00ac241800d0d96070a03ec9bb0492029c015839b018a146c392839d0906346c03e8de08493029c65642139f4215146f440ed802a2e7417d8746814f029c0768cc483e7260c2c1415b86b6056c8a54143802a12c402a87470ec62e72076c0a718b2050c053824904da24340138c7301da0c240e682ff00a6084c67740ed806e219c00380ed0f1a33ac13287a703e633b2124c0a719e1076e25285c6839b04bc00a84a704ad069629385890a8613ca0a1c0a719e2339428d82ae81db1d0c38888a70312094c02981eb05f2165c3aa40bd870a076a053c0bd014e315205ec0a70096331c05e80a70f8a333205eccd3014f029c05e81a501da0e6c015829b017210a4320910522021e54124897f0772152c1e881b9039a098c0a187e312690a6e32f802b020e243469640ed873600ac009819d053624341b28d311b86391c01980ec834b02f41cd81a5005619dc160851b0b8a00cc39741a58cee388a053c62d014d03b6076834c814f0d5c66e83570096029c05e802b033a338c14d8037086a146c1b28c231316233c1ee848b096a1cbc882800d073a337c5ce8265034a014a1abc02b0e9602f60ce80bc866f104c817431b8026003c6c3430980263352159c02f18110abe01b87db19d509b60b78270810709b40418023121a30e2136c083094210dc0268ccb0066003c01d8a43102a06e43ea87110e2642c43d8825595463fe210ac00f0ca5020e21b8023025a08643d08815052206e416889d70e260be45be404980920134469800d042a020c2f84229829e04620adc58f10790126026804b00461e8418486650092056a041c0230016086447e87a100960124041838b09e9064e0098cd682df003c61e416b8072179a0a6c00f187d045e2a9862482272b644ff814c821f21dc75140a787363fca04fc0390e010136026810f013e1de402980a7043206bc46987a1102a00341ab81b9022e2f5c1cd85792021029e087809f035e044a04fc10f009a008c02981af121a1e8440a872505220d5c08b809f027605bc0b580a71ffd05ae1548787123a05aa0b7d05720e23674465903c82d705cc808416182e633da087c10f009a100208bc219004605bc354816b02c22512087c1af009a008c08b81930ef2014c087881504aa06e401c82291fee35dc3ea8713141d08a63d08291102a147c180890f17fa12d409d893d0d521b22087c04d0326067408b805311a60954006803f1ffa02e405e8bd7021d064e026802303261c94029803904523fe417e8ff084531e84148830114461d0c469800d0541064e026802311a6014c392800d206e13b48244117809a008c08b877911a609540068139855e3e0208bc023046a1c947bc404d86e20132058c39d1cde3dfc7c080ff0b2501ee75591651d5d013601180b10432243429181170fee01340dc811300f60e6c6bd9011201a1acc807411781620414011890d11a6086440a80830566403c0dc85631af64044359900c82270e6c7b84105846a3e0a058c0230e4a04e43bc90ab0a46205411481b900f602c464e810519a6041c61c41059aee3fe47fb86b31fe902c601181390ef2148c855822904322054136807b897e1de410c807b0a46008c0c981051846149c08b811307ba15040f4833701610abe07f831a82730acc01187250432234c4868523080620542b181b9027210ac66282af1ff2167c80c42af886e05d415744038046243410c80838106053c03d42b380460864469890d0a460acc2a68563036604e2159c2190046100c2a681930565153646980150432020a201c14f0cd2148a0dbc1570a4d06ce5e5854c82ef159c0bb4083804606dc46b836100f7008c041807b0d5206ca163c7390046085421488370655043e01c82190fee06e401187eb141e16d437c8713030a07ac0f482f922e2))))) (q (q (q (ReplayFast.packedGroup 6 0x16a47c3402b805601f402180350d82013a015c02b006a010e022804300963282015c04500fa0adc015804302261b047c14045808610da015c04300fa01146288475046a00ac3608f78805711d411a82b70d72098401580bf01863e2418a84911f1a156c029404588ea00d60218437006a378c01580451bc2243468d81f7060501160218035086e22746f14035808a010c21b807d006a3e0c7c58f871ef202fc3218ee70ab20c54401811d0aad00d60218ca3008632a4021807d008a00d4015890d073a156418a80b1023a01ec37d8fa480f71bcc1928441005e1b6a01ac0450086014c03d8f911ef602fc21a8035039e3e4a03dc04300a600ac022890d073a190c1094045808a010c21b807d113a3e1c2ac8435006e3e2c7c18803119e3e32022c043086e01147c18ee71f0e00d409f87da808b014c022893d0856010c02980d9006a0c62022c4b500fa19dc0158043042201ec14882a5008a18a4110407b805645bc3de819103be079c176825a808b011473a85551cf9011609e8ca3018e1ba4507404380fa010c03d82b704c21ae400480a3023e04b40228481022901ee03e812d0ab201ec03e8043025a05e46de8dc101c6370a0bcc07b016e05e405b82a7223e09220bcc07d008601ec096804b1c5e38ac71880e3949e12ec071412d80a6067c216807b0581045608a85c681c7038c03e407b8086039c03d411f856e098410d84888227157c26c82b704c22b840f8877b018605ea071c4850ac2122203dc0e300f6010c025807d023e04b40898435064104b6025855904e1044e03e804305c6012c4e380530d0a1e0c8678c7300260ad4155864b0225047e071807b002600dc021804b00fa04b4029811f20ca418c26e855c825b004c0258a4f056e265c82e411f806e012c19983ab0f62417a071c07b002601f4021804b023e04b475b82b515b215640718260825b047c03d8013006e01f4021804b025a15645278ebd052206b475a412d823e01f4021804b00a61f1c01b8192823f01ec00980370086012c08f899720b5047e03d801300fa010c08f8a4f063e145424488bb0e05047e021807d0c2a071c02580eb138e014c09e812c80f7010c03e8179023e042403d43219d6e028c83142e3809641a40518ebc84e314cc75d407b809601ea08fc0430096047c0849030823f010c03e82710ab2047a138c0430096014c0cf862b206d067e084804283273af4290819282f3010c03e819f009605e452782b7021240d20bcc04b00a609c4818906315c21ae415b832303e2129c0bc855e84e3012c21a827105c61a8417c8261056e33ba171c04b19e109c602583ab063e40dc834851515c20adc19181f10912183c0bc419f816e010c03e819f023f0c5452789f5052209c4284811e84e3012c0548485021212d4818845b206d067e021807d009603ac4e38053027a18540e3804b19d604b60258435124619f46784045808a121a03dd03501463a8a022cae1120202a439a404380fa010c0228271025a36dc03d8e350aee38dc009842f1c720b440cf8713040e044a096c04504e238d403e8271008a010c71c807b025a38dc15b8013085e1bc45278dce825b13242758e3480f709c40228e250056010c153897108890116021807d04e20114096831100f60b8c2bb8c4c85c7146c6e082b5087203d4727412d808a010c0098350808b09c4022807d025a36d42bb8e2f008638c428d8e2b05c610e417c811d1c59011603e8271025a0114019803900a600ac2ac876e808b09c403e812d0eee0112096c27100fa04b435c802b18b104b61388043025a38bc729802b020e2434697412d898a09c4021807d084e12b428e851b025a3942138c62d0085064e3ed8eb6825b014c04bc315023901ee72985771b8501163e38dc2808704b404b80451c2e0ed403e903901d601ec15b8193149e3c64021831e80f740ec03d850d1d4901ee2188559207240ec81e867d1e3200fc2978a6b14e612d43e183ea808b025c096807d008a01ec7108e1d0aee36cc4728e2280f738748b28e22808b01f403d8577012e04b4022832118e1011603e82b70aee293c029803509da14740228eaa80f7025c138812d00fa0c8403d8559007e10c48878ce0864300042618431119e338a138c12d012e09c403e83210ab201ea138c03f00a60d2c01a84fb0f1a095c825407b80f63ac2018c0311b95025e0968097001a09c41668c5a84e301f41388c610bda31942bb8223189909c603e8271076a013a138c0010bd215d468a4097812e04b41da807d04e238d40278e391c6e0a9c88f90b1109205cc1b28db684e30ed403e804f0be209c42ac8c7484e3143467d40e381c6198c08940e3856a009c1d382ef01c5025e09683b500fa09c4027c2b7009e025a138c12d00fa0ce41388e531c9623942178dc10ee20d9615a853086731ab4096431198c24594633412d825a33940f1cc5919d61f14678412d83c600ac09641e384e20ce470a81e300fa0adc7128a4f062237320f1ce2b1c6238bc712807d0a36109c1718db505f2078a19cc02b04e20d9419c807d1c2e388c710802b0a36113c2138dcb0ab236ca1b2c67704e20c941088c5b189a01f43608c6500fa131415882a3059e1f243e990f708fe2da47268e411c8e14741fd83fd133a46741848dda86731ae403e43118d72002419c4309840e07ac4a342118056) (ReplayFast.packedGroup 6 0xb3c3a082b10eb62d5c899851b18de28744818c7f03be31e2096c51b16ae1e1c3d38c4d11ca0c74245812d0b3207ca096c2a3210604b45f28c54835b00740d68c7b024e0b3c3a090f716d2130c83088f9200906b663d8c61035a1f7467541ad8a360a8c18e9083091616640968be51999057e68882cf05461d0487b90932106078c640822319e219fc0d68be502bd078e64081e3185a334a0f1ce1311f23942037c12500de007485581e303ce146c00e90ab09ce014c18a811f0416239436580331879082e6398c3100660bf20f3c01d2156078c67585ad18f5078e6888c81044633c2037c12501be007403781e3189a318c63088e5229e112c62c8c650562122c3ad8599173e317c1f481f883c7007403d806f98ce00dc688820916ae10d4369878710d60c6403780530a2a141a095c9f500a50496092801d213a037c09581bf19ee074e1ec8c5a825733cc62d8913059a3392092c01d213a037c09581e703a6146c15882cf0eb6202c11681e30ade1f741888c6318aa049462f41e78256037c00e909d03a60a9c858822d03c615bc14887dd18c2162c29841d3837e007484e8d1107b2319a095c01d213a04ac683851b025b340462e81e716ad04ae00e909d025a074c1b4812a83a700740e9412d803a244c84e812d03e733ac28d8b570f0e1e9c62c41e78f0e1e9a0e9c2cd18cd06b680e907711f23b3a0c7c0ef016504f60ef8902825b00744898cf0813f027c029412b859a318208fc01d089222148d081b6822b3b54861902481bf04b402184371f09010e0ce80df027a010c06cc11f01b1010e02181150dca331c1c987f50e91045662d80438dca0454095818f024e007484e80430a36007427390c3063a122c3da871507a2119c1f985870a22109429e80c70372397473082931cc9010e225848b0f6a1c5423383f30896122c3da871508ce00742c38511084a031c28d82a90896139c3af848b1e163c4424787b50cce010a0c7c01d213a42ac0d6415f803a3a8443a90ab201504ae6338c5518c6146c00e82cf05a20d143b0880b04d204960ef8c64822b1b940af8115024a04ac3c08099070e00740c781d303ce16b463e41f18a7a08040e883f083cf146c03482770fea13fc17c842f025235020e9c1d31d3e239481341d38a360a9c0348277223e1e7417c8875025234da0c7c51b198a33b403482770fea0be40948d3a8257057c0928115033a00b43924125803a0f841d7859913da122c254813f024a087489885b7096a18dc095866704a104ae1d78d2d0066028a08ac15f0dca0074489909d022a074c0f38dd71c1e04ac727818f1c91079e28d82a7059e139c3ce87611016372423c834503be37620e9ce2d1c0a30046e64115803a244c84e811503a5077e14882a70f3a199c13b847f0cb6093425a867b046d074e28d81cf0a3601a41b48d2a839f01a4691415f8dca073c0af801d0359067e151819f059d057e00e83af02bd073e00e8913039e427404f8dda839f42747188e4d085e0a9c858845d022a34c20e3c32b061e097a0d6c2a3059e064c0cfd09321ee21d464041939d7a430c8054191a02e430c763415f9c261fd46e1414d882e1d5a09ec12d027a041465684370d56102401a801d213a131c3ab8d610286014a09ec12d020a10dc00e812d006a427409e8f890a3600d400e827700d2112c27382f91ac2122c02988850892107c0db413d9f1a39fc16782a321ee424c43a412d824e00d206fc063006a04b40c980df02be007409e814d006e0b3429483c920a90536166814c82bf067404840df832604b40318035033a024406c801d033e057c01b85290322037c67b4191a0e60644837415f833a0364048801d199e0b3c0c890f7205240440af84c71d3a294c6c0419f8546420c3e9819f1a2a44e4688419fa056407421a90ae81230074548827d0122052c1e6823081b31f7c3a880d9047e1d320c9c063006a064c09e819d124a00740cf8037059a14a4829419f803a00dc0c882cd0a5241420c9c063006a067449286e5025a007401b8193033e01f40d690131b36105c86182e121d23b0a0d6c19d033e1b9400e819120221fd415390b1035a117421585351d8106b61168d3c833f1b9429e837914a6052c1218a150afe138c30b86bd0c61064e3728cd305461fd43e98193086a08248ce8d06832708b476d412d80c604b401a4191859e0f643b081b90332065c13181eb124d04fe29e814b0402074405488b4825b04b4372813e82f30c4c195413f803a04fc166801d00f633920a6c03703e63ffa09fc037003a04fc05187f5003a27b42048907006e0b8421a8ec0827f00744f68409006e028c1708435202104b63728037025a04f600e82cd19e104561008114825b00744f68907081204b44f684090b32122c16790c305c243dc763842b072211ea096c3e1202e09ac1cf82e0823f12c402a87510d560a342da833b0c250456268819680cb0e4c03241138066082a072c24b045d038e0a68ca2812b21fc638407980f2025205cc17f01710366146861e818f00545ce408b82fe022a041c08300550126024802a8133074c04c404d809a00aa061c01101c900d601a8c50816315f43c74035806a328c01b8ca90ed232b2051c51b116e27b203ec01d00f7146c01b86ca809f17e429b4045806e0abc00682fa808710242e440358212012c21b8f791f0a)) (q (ReplayFast.packedGroup 6 0x2b600d802f05620a9c85080ad2186099c4338c54815b224c39b83a2810f099c2384003800609f40a5801b000609f454887810336051c0fd81c68007021c00d8003015a1e040a790e70a7a052c44481b904c60e1c15182d10562427409490830e8a1d6c17c81a304a6067c0ef8491043905560d6806a829f000c04387810292053c00d87df051a435c1ad806a829f000c0438149005e086a0a3c01b05060f340cc40878006021c08ac201003604bc4e7878111120fc2043c01b000600bc0ce810f022a05240a380872186331208ac003021e006c0ce8115028f1f7c3a8828d03a50456001810f0036000c01780ad05460b44153909d2126420c3a291d30f3a0454133826c822b26cc1e48c7e821f1e0404c8154810f043c75a843d1a75000e0178115010e052c00183a50649021e08a80ad04c60a34043815d05a210e43a2906714be401a043c2630f02067415182d103e6420c3a282010a7a2434043820702520be418b825306ee31540f38a14822b006c0a781990372066c3c0811521ae082c2d941158036053c0a580ad005e051c1e4826f0229053e00d87810506098c0ce82d100161d14016814f06560c4c0a8809b110a0a440ad41e38db2078c18b421d860a0c74261815c83c70d7449841df83be3a7a0add07f028d038e282836b024204643458538815b067405681e30036052c0cc819b0f0208fc10e806b01c60f3484e885502b508763c0801b0336066409b837505ea247a0f1c02f003602b40ce81e304c60a0c1448387036642741688745043604a417c86d90e16094c31b86032042075c788421b80060c9410d815d087200e4797421b854e42c41a8894309a6399c0b98ede842707ec19541b38036078c141828902aa0e1c84e813707e2065c0f483770c2e1c2c498919915b904de1c381fb0402079409b832a82ab0e1c04f81f106560fc4189813782aa048408c81b30a8e02042938581155502b60ce813703c6052c10d819d003604dc0f18199005e084c1ba82f505e60b9c05980ad0afe1404347862e8427006c0cc81b90ea6082e189819d0dfe07e41038291001600b40a88121023217cc1b5400380060a0209bc19d026e00b486d4137826e0a24141828d00360674105821306ee077429e821b83e6004408a41f383e60e940274213862e0cac108c1fb231e065a105c2890506098c1688745029e0cac15f809a829f006c0fd81970372091411c864703d20be4129814e826f006c0ce8137228d04b61338867025904de1418289051a027c195801b057e026c09b815d087238b413d8f2e826f098c15182d121061d140f3820b18aa0804129800b026e021a105c1e703e7224462a83a50389079e151846104f6324a04dc1510626048408c85470136149c2b280e08023004461e41e3851a1d443ef801b21b2074a0efcea114ca3a6a0e9c23104660bd432c41d18826236a0e6c51b102d05de019829e804325a40108229026205dc29341ad91d223520d0cd23087a38a20cfc835052e1c8a0b7c03304490586252880c82bf099c192412d825a382a0a7c89505a60b7c705901f076635fa0a3c2d3112a0b8416f86a4825b213c707412783ae332a027c431064a0b841cb804e824b0c9408fc011187d04562388491068e311a018c1cd00623482071c3cd03b9037e24882ea81bb053c01080dc8177385481790352062361c20b8388814f388413780370389028e28a806881230544442405583460684148820706d5011631187a5114d010e6918e291b9a0534718402f821201543728055003a00bc84e817f008601f408a90ab003a4274022900321863ad2022c01d213a011203ecebf2186403a022c5ad18f100be02a817f008600740ce802f008a38cc166904f0122403c861822d1d7d011602a817f0086317c02a817f008601f4686402f805e01540bf804319e900be02a817f00860074017853d027e06e43da868d0e2a10241e880451c520f6482d4045808a19c47234045808a390c28d815e805f01540bf8043003a029c051802f1a19028e6948da91b2200dc05140a780aa05fc02180a6805f317c674802f0145029e686804518bd027e0fd81d1155101be15980a680ab007406f806f05ee1aac204809f19ee02ec02a83d10546424c5b28ce481770e6428c90ab1c0d027e08f80e3013e049428d86ab08122d5c05d88db0f0e014c1ff8143085e30f2092c6ab0812007405d86b511b6014c01b8143215630ba04fc09f023e1aac204801d01760a9c0298143033e05bc23e8d98813f038c08f801d0d5610245ab82a7013e1e1c0a1856d215634c40a3847c81c7047c68880e30d561024153875711b61e745b48ceb098639940a18d4081c71aac204812701c5047e3558409003a427408f8125045a04b20afc42f077642941ff412d8a362d5c35a8787006e0ffc2178c58824b047c00e909d0d56102402a83d1045a2d5c1518787212615b45b28e30823f007484e86ab08123444071c6b5006e3182037c0df024a01bc0718c7519f20b3c3a088f9198d038e06f806f19fa049400e812d21562d5c1588787219e33940b08c8d062a047c12f80e3187e098c386412d833a04b401690e301c60b24192412d803a33dc096849d03a504b65ab878713da10242b68c5a80df01bc06f8125003a057c0d682cf0e8204b485581df11ca331447c8cec83bf077c1b48eb883bf) (q (ReplayFast.packedGroup 6 0x1be1e28d3900de0f7c72d406f87e207ac36f406785a21d143c0800501320e1c033814b14aa04a2033c2d10e8a006c861809f01321e040028003213a012c02a81931d723ad469d8419065207ac0cd83f104c6229c72e40558036430c001909d186231ec008c03306ad00160088c55002200bc661802f00060014008804b00aa0b4429e86bf03722db4073900480ab02f402a8f0720161a0c801405588620b8416f88c6800b0044001804b003600bc0ce80ad001600b4002801b0096002c01680ad0f0201bc44a832b06260544090851506e1004602a80e5005e00440ce80550036021c7118dcb00ce08c413181b5114d019e04380550022027c01780030112019c1968324810f004401780030096021c66a40898036080409f88b5090e0514242408781ce000a02ac0030096006c017819d015a002c0168055000b0e1404c828301de001404983ef01c10156017801100060674025801b001600b4056878100de0cac189815100aa048470d80a31a4101be0568423009603ac04f83ef0111015601780ad0006006c01b819d0096002c0168313010e054405d812102321454292867508621c6c20384b50f0a420c02a81b9033202a42424011802201bc04e80e5002201bc0ce801b0462098c04e800300960b443a280af013a043a057cdcd114e38c204ec02f033a000c02583ef003602b4005832d005a0274002848b03422e14086409d833a000c025801b001600b40568781005e02bc075832b08460222037c09d00de0396444814680df00440ce801b0462098c04e802f01ca077429e83a500dd039604e878100360ddc18b8210813b0674001804b0036002c0168011005e02b41f7811f013a0674001804b0036002c01680ad002200bc1f7878101d6108c044832b010e039204ec19d0006012c00d800b005a004401780ad07de027408fc385050603bc002809301c3066424c849f05ce108c070836d0bde03ac23940e189b6054c070409d833a000c025801b001600b40568011005e0fbc3c0842301d6022404e832a8113006c05681fb032e1d3c12384730dea2864044836c80231e0404c809f06560044057800300963164087c2a72162313c633817318c102be001804b003606740568313001600b40a881210a2a02bc0e78e28815f006c0ce8003010e0c4c025800b005a05440908515055244cc15390b105461f4c6338c6518be1704630401181321e0404f832b002202bc001804b00360d1414c8cee81cb000c025801b033a02b4189800b005a0b440a886bf0242145407291391b2601a482d40e5a0c60eb46cb40af813a0a8c15390b108c2324c12b8d10813b000c025801b033a0c4c005802d02a2048428a81408023000c025819d003602643c0809f0656021c07382d1013a1f9c1a28011118a04fc2f5409d9e5616a4796408780960c4c005802d09c217ac15f8151013a038203ec4a50fbe1d44039816102c60cf449d403189c218d2001c3810005001600d8283031d000e01780030f020014873853d111206e403e81150a260e1c01f812905f2021c018814f1d49021e7fe8ff704ee3fea03ec0050296098c29e81b9000602b403e802f015e021c5298030815f380c1ec8ff88063439c017835f052e00c2043c02f010e0b4437f8745040e02bc12940a7805e335a002c005005e000c0a48cc3005e1c9c63840319d523ab472d8c011d610016017800319ae00bc00180050062057c0178003000a00fc0178031003600bc16882a7064a0d14037831d0df21e741408263049a02d423f406f85a20c943a283a1114e0a02002c02f0006335c001806f21b600a401782a7014e35dc13380051c0501be001806f005e029c1338ff106a23a4a053c2a7003600bc8618db3078a219a04dc431086a40c2037c02f000601bc043cffd1c061f747f8406f854e1e741688745003600bc001878104d20d14148806f033606640dc820b0ea616cc07780b3091611ec25a80e102a61a3c31780a680df1e0400d82630506026c129832b05f20842001c381000601bc3c088890296098c168874500fa0e1c0948a51198d01f616887450296098c29e81b90dfe081c09482f904a6381c1ec901080df000c03e8087003601bc0018149218631d2043d017201e35ec0a68f0880df000c03e806f024901f603e8115015901f6001801b00fa42ac0058029010e430c66340879b6e34f41d68ec080fb000c00d812d021e021c08f819d054e474c03e819904620bcc059848b021a0e8c37e841120d501f61678761055244cc15391d30036043c0c88781005e06741318283051a06cc1c3807d19f204dc333819703d218040dc82f903f2197407286190ad24022096c087003606748a340878292000c08f8087003606640dc800304161d4c04c80ef0166122c08686fd19e5021e3c0801b00060a0c16886bf19ee316c5b690eb03720a440cb809b0425000e1c08003003642ac04380ad0a7a052c0dc826305a21bfc3a2820702520be41298127824e321a056c2010036191c3aa8245032d021e001801b2156002c01480870506066417980b3091602b2043c01b0006002c01490ab005e04b414687df0ea223541a081630916056c8618086825b006c001800b005242ac017812d02b6124443c8ed70f8a36fa096c2a7003600bc861812c82b70ac485082a71126103c4498d3f000a36ea0a7c29711bd) (ReplayFast.packedGroup 6 0x174025802b045602740e5807501ca1ffc281846d07da28f450640e59256069c32640778096316400182a90f0e3184633817306ae014c01980fd185d0176084805d18a600ac0fa805d18a601dc015409d805601dc509405d80ba03d414880f7013a039207bc0f70649027607e809c81ef000c01a80130ade386207acc63033a097407a826301c2000c01a82b1219e03dc3828e1a81ef000c01a908d1c31027600180350562433c0fb809d1c32253469340f584ba000c01a819d000203d463180e10562433c04e8e3a81cb000c01c805281c3098c0658c66819b06f414a8bf28197012c6298003006a199c153805505620b44154911f09161d6c35f9133090e12143008515096a13e413b865b05f20d241308291019638541de81a321020e3c1df844d07b606ec2eb8a170ef9032e02a848b090e145413b82f904c20a4415882d10d7e433c001803514c607ac1a7405184561ae415b8ae116ea14ac13081e100a205ea061c2ef05e6066205dcd990096367205cc02f19a902be00e8f668107020c0d7802a81330a8c84189d716b6083c840408b802601e60178ce2809312941a6401d82fe012400e804d0106012c662817f009a0424045817f010601e40bf804d00960c6c40a81b90f420a4410c80990e1e0994819816f1b290266011804d094a18ec03982c70c4e2f54305837f127501e63b9808a803b32bc00cccbb02fe00641cd801d008b314c3e28cc0803b011400e90ab0031011600c8049008a05fc1cd890900f23ed47de86fb1be20094486866b1acd01e60bf839b1212026403c8fe30df637e203cc09902fe0e6c4848411015e01e48788009042a35d437d8d1c815f02ec1a18052813305fc1cd80250ef202bc03cc17f0736019403c9101220a1f5c1e584b503de0f446ba887d22062da203cc1771aea07346b8404582fe00641cd804502fe3ed47d9882f1f7a146c1e082a7103637c43ce8098808b05fc00c839b0092011405c80bb00f23f8c3e28df880f330dc03c81ef0012030a05dc04b14a6005409780b1034a1cca05cc0250ef201e4057cfe3020e35b203ccc3706aa041c7ee404582fe012c02980450a6a13944f880790a1e30a203cc02909ca2632022c0f71101006665d8045009201e40578fc302123efc7e5851b05a20b3c3a287611016006409e8fc680333f2c225848b05621f24151875d122e3f042638d69003214a427f83b107f20702057c0af1d2210bc0ba82dd1fad02be05d8363196901e60228049196232cc00980791d223f8c1a88fd713822a4c2964079802601e44c983511d1101e60bf82a7216205cc02982b10f92004c4658cb908222704296888b091614541e884871ad601e439087c11f9901e67e989911039011603c8fe91f8a01247ef80451f6e02bc7e887dd098e37ec1ea8d6e815f3f7c7f484e10bd6274c245869f00aa3f92022c0791fbe3fa47e28049002610443908fdb015e3f4428d86bb102e0bec2458fe51bf643b48ba883704c60a1c3398045070e2f2c47f8efc815f3fa42f5886109161a7c0ec8fe480f3012403c80af1f862f045de8fe3085e146c22582fd054608ec019909312de0eec25e80cc815f01e430a80b7054e42c43ce80b9017a2ec45d78fcb0a362da422587a709de37cc05786b50b061054206843306b102f666080bb885e0a8c849851b089608ec2458409135a0eea05cc2d10e8a0a9c3ce90b1016e02e45d88baf1f963ebc28d8b690896004c208848d1116133453040b982fe10bc2c5805301723ef44e0852d08ee13aa05cc51b16d2112c4c987dd047612d425e84b717562ea46f88415081a25b41488903230501e603c8fc31f9e135407385151bf216c401985131ad901e603c85d1196901e605b86150546424c658801308222704445848b0bd63efc5da8bb70a5a0f4c07d896e809301e40bf8049195d01e605c8078815f00cc05d407982fe012465f817f009201e40578cb281770f546b440af854e447c1688745003a02bc1668dfb213a3a2c4c785fb0a2e3f92057c01d054e447c42481090f5e02bc84e8e9122ca3a12057ce0122ca37d203cc17f009232ec0bf8049017601e47d78fbf1f863f2c4a685a9082227043ab8d691be6122c02980150a260b5a03cc2a7223e05fc02480af1f62039c424841b00f102be153911f02fe012400980bd015e144c24a40bd90923a142328e8881770a9c3ce817f009217b47d78fc31f9616a40eb914116d237cc0298e83096a032a03cc0791026359a057c17f0092232c61b40ad805e31c2051c12f002a144c0ed409f80e2023c413811a813b06fc4ac856e813300944ba408188be0202049c42f087e08ea046c42f0b161e143c4909321ee0eec47b88b0811300dc4df4087882e0cda037c315149e29b427b40678d86016c099808d065501563338b81059d000e1c08002800b221429d813b17ed000e02a8005000600bc0338ffd054e42c40258ff100de04547fc81731e0901be7fb82a7216235dc521803304a9019e0018055009633140018055199a11946654055833a000c00d8005213a01541fb82d880ab0b4435f801b2186019c3c08005213a067402a853d1112052c08a81b903ba2a2410881e318fd015600d90c3000a000c84e804b00aa31ca033c781000a026404f800300364274025802f054e430c85880671d463ac47568ea900de045475581731cb5)))) (q (q (ReplayFast.packedGroup 6 0x98c05a40118022012c6594065805a019204fc28b03e10046025801101ca32ec04f80c700a6142c66040c7862a293c4fa8a6d04c60ac407390cf18a6135c01680f902120e7450d409f809603d4008c0c7002204247db4011802210bc06382a7223e42c427583bb06ae12d41e88039091214541ff84091602027c6b340c79976119465c405f8392017a033c04d01e901860048066804300b401040079962001c855801b1962001c85580151ab600940bb4007806a031c1008c5303d6089c03280370192219c00382d50f9e1e343668171197230dc2e7804701be0182064c22700ca0d0a063c035018e30dc06f87df1979031e01a804b002e002c0148381005a220a058c00300a502be2d88fb6815707fc1e740a39eba0c547de8fb5005a04746b38a3f197a00cc0f781710cce44b200ccf5d00323e9a04fc02d1ded025605f83248123008c015408582ee311a038c9cb18d901be2648b1680bf25242dc405992760cd410f4057836a094a016c02d025e015c0388085095e016408d85270b02027c02b8085096201bc0168059110a04bc08d851505f2122c00a8071005e013401a8c53197a00dc02f8409080a1e0c3c487870eb6202c04882650e7e18147e786671fad02467d48b531f59017e09780570122017a02cc057010a02540a9823d0dee107400a812f00b201c40fe86d712b50256038805721c600b409780fd02ca160404a809f8d5e454c29e4095805a015c87180fd061a0214258806f01220254147812b0a7502560388015025e0e1445a409180ae00b487181e501f9021602b90e300de031c3a382ef010a0324185812b02861c5410180ec810b031c3a382ef00ae01c4871802f005a01bc097888502360c341898731065604340fe8409083a191c8a9877f019e28340d880af0a32314a038c05700de0054469802f0ef2045407a4057810a031c097801500ae02442a4854100e20162048c0d7010a031c02b81e50121015e04280c700ae00b40978015173602c4092408580ae00b40978015010a02c439a85270e622e6c22c4091805a11244428541036d0216048820303fa015c016812f002a0214245874708b20bbc398832b06261122042c057012200b40978015010a1cc40688458810b02543bc809f00ae0214037812f002a112408d82f9014610240558167027a0392038c071023502563bc809f00ae021404881fd0d8a080c0f5835b00de0464016812f002a0374224811b0626055c19582ef01e61d1c04a836d0a92028e02c807180e2243204ac15709d2023c02c86ed08d216fc347882f0c5e0b443898095014625040fc886e812b02540c28e6e81bb015c016812f002a0374398845881bb024401680d18a82149c2b581e51109024602b812f002a0242051c5711985027e02b812f002a0804048c7b901a210842c3854908b10216016812f002a01344698101040222d202bc08500ae00b40978015018e14ec04881fd04060cac172828701ba2e6c59984b28123031c3dc80d10a921082042c057025e03bc042830d065604340fe80d10842150c48680c90235021644280c91219015e1898090805b0054097800b0146127c24c802d013e0164025840900ae07ac01184a50946122c0378201025a32f407480e50d360212096c02d025e005400580a3093e126404f8057026e112425184a500b2080417c840903d601bc289848b025a04f60e18b49012904de00a812f0016028c24f8499005a027c02c840900ae07ac03784a50946122c28a8201025a000413a412d85a21c4c0258167025a10dc7bc412d8312118c66140d78f720344210402d8146126424f84a3002a04bc058836d01a208040518499093e0054251812f025a02c41b680d103d6012c005802d094a01bc09b853b04c6456c1728375027a035c17880350d1e18bc3318a630312000448482cb038504f62cd811a826f03bc0648885066207f40bc412d802a00ac0518499093e128c09780b106da0804068411f8096047c04d8c56823f012c20880bf07ae33a2068c64708d61ee2051c015001601bc09680a3023e04bc063863b01a2076a096c12f04021abc3dc81090dea2d82095c0c9025e00543238071116a452c1bb8c18810b20e47da8fbd0cce2cf2037c08500dd04962938734821b04bc00a805904821ee207ec12f002a1124442856b0a4e161c2a080c701921162037c12f062a05a4442856b0a4e15042a187470f7209e40fe806e810b04bc042890d021a03f2051c747018e0bbc48680a301da456c19784ce823f00540768b230e8d046609785a505860ba4172853a821f00e487d410d90ba27d418a827308a6133a07cc0f903d1030e061914a820f09f40a540fb84ca036a07bcc53086210d47e240f5803a039621b8f5e81c300dc02740cb8b1e19343ff409d839228240ca405d8212017203bc01f153a128c24986b680bb012c62c8c570822024c630405180ba01dc028804918c5014602882a90f0e02746e98e43009638a40b98e46813b01440258e290212390c07e8e1b119634a2028c09d00ba01dc0288c5300060424070812a813b042402e8077013a014601581cb00a1027602e859d18a60384001825f04ba00d417c8291013a199c06582b105520a8c0fc87c92266420c0dd81810cba420419485cb06a611542e9836f09f9027600180351c46004c01c899680ef027403b8c52813b) (ReplayFast.packedGroup 6 0x14c01982a316b62d24370826305f20014624404f800e000c022803900a600cc025804f00b600b46cb405b800e0a5c001803900a600cc02582a316b64394370826305f2001461e404f80963312026c04b206a09fc8234047806e01161928043800e00bc01e8013000e012c05c808b0002000c1ce802d00a614842d88cdc808300cc228403d800e000c0258437194100ee00983d68057001c0018436804f00bc00340238096335200fc02d1af10076016805280370824102872d0935006625a84ea802f0f441519083059e1fcc15489e90cfa0a64407845b0bc20edc2ec401180260ac486781ef083210f40c485fd064d003e74e8ea11d2a142c72c40099202136446c40078022006c00381010012003c100802d21ce041c89d912311a622d409a801704c60a0c054832b042e07a400c82bb05f2170c02b801c802f052c008400f8022006c003801f002e234c00740178022006c003822b15221a541068154801f001c008801f02da003c00d80232276005c3ef88c90ea2102c10b83130576435c25590db0c9e06ac0714017800e004408080232276006c00f816d001e0024013840b0d26066410b8313108e17bc15d90db11aa06ac098836b0276056400b8c63064a319c1968c5d0a52381c6db8e3700de389200bc16d0036066c0f580170076163c06180b309160b34153802b0f3a2624678403b884a22b200bc0eb00760a9c17080170daa0a8403680e1007a30ea01dc0950135009e0038011227604043c0840b055a085c15d831301c5008e008801f003645ac008801b003e008c013800702020b12015d0511b1a413c40f904c804f0df4077806a8047001c00886930022007c00d878102a9007e008801b000e234c008827d001e0a0c003810105120cac10b913b0012007c44a801d06320c4c86585150316048433681b102b2035200fc011000e040414182890656085c131801f03d2062c0ea81b0803f0be402b401d912a0c6445f83071e290066003801102020cac10b82bd126206c41ae9178801f0044003840b0046001c008801b11a60404013800906e60dd403e800f02da066c0aa88d503d601dc09185ef003a012c00c80bf003e08946c8401f809603ac20887b100ba1b3c00b8047086a364a00ccd87205e40dc36f9032801f0044011800706ea01f410b80270036234c02581010012006400f80770626062c0d88361057a04840078515063209d408f84ca80330044003801b11a60024084801d0031008e86d8010803b0d5c0738c608033012c00c8043086a026c6c98f2d07ca419200bc53f002d00661548787009611d417080871a961a1405d4017884629140438d910822361a008c00701222434003802b009a024439281af0096020c004801d1ac208947bc4009800e0024026802b0106024402581af003a00cc06240098012001c08080190022005c29e814b04c6234c0058b2303520cac09482f9061e015c0444011800e002400883a48033002400381c9111220541d2400f801e072c03a810b019628f2007c05f1292042c3ff4009800e0404007801921b6002401188b5026600ec444832a8077085c8654023800e003c00c8496803f02ac865832a803304040118219015602741f8400f800e003c008c02321b5003e1008496800f0044003803b0032007a003c041001e001c38c8cb88083003c02080c7000e3edc17e8cc08077003c020803a801f006c019803718a60104007801f018e001c02282851982146c0278d671ada14b46b7404f813e052a022c01f006e314c0198041001e30dc1008889029614f4022828b03ba023c1c38211139e016c0888080808b002c10088890a7a07741bb89cf088e0182020c0d9001d007e6608041008a004600f8011000e0ed40334045801e439c06c82da8083031c00382fb18a60c9401c810f00a6005c1c6401f801e007c00780970082031c2008cb080830bdc007401f80360102007c0c7197a001c1da800f008a0394038804f040201ec032851d0146007c84e8c6d0986088c3c98d6f082e3f7a032c0071dfa3bec05e87191ded013e65e8045000e0ed400780e500e20194629807b002e023402782cd1ded023600383b5001e039465e804500ca01ec00b80f718a601c428e886b0f1243dc60588b1091619c4057407b800e0ed407b8c53197a0114038807b0a3a0234435878921ee22c42458383001a19c203dc007008a01c402780d31ded0196038800700ca01ec77e8d45017a3bdc209829a817b001c00f8223213a395a03dc0070a3a028c00f87ad213a098c636822300f63302051c007011b16c46b780f11f6d0196038800700ca147404685b11f6e1ea47ef408d802e001c28987ad04c63304046807b9fbe3a2c1bd84c30916195c3c94071800e00e4087854f00cb3bf428982231cad01160038045017a32ea022c065006600ee01d82db064900660168d6e801f0064007804500cb00b461b4045803200340bf800700a61474660814107ce314c84e8c6c80330114660851b197a006440b8cb88033146c0bf8007028210b4629805300e2028c00c404586a2001e6598007018e00940228cba800f01ec0038053018e113c6594007818e32cc0328725000d019600e872519620c546608065018e146c15c811d197901ee659807b002205fc0038cb480f701ec063c011196901ee6608cb3003e42ac03d8c52816b)) (q (ReplayFast.packedGroup 6 0x10ac0c480ff0b050046013800f18ae33743e28ce28017001400380030026002c01280290b021624293801100a6009c003800f18ae31c466e836719c5004638180d5149d002e0138013000e003c001819d001610ec1e583e308de20bc2a8807e8017001400385810b12004c2938aa1096a009c00780030016014c01f890d002205aa005c00b0e0605a445d80a504b1004e00b8013000e003c0018015005e327c61d8cdb03de0a9c16885af0e2632241e38188802b00140098007001e00bc0168cd7191213b466e4013800a001c000800f005e01e466b82fd19b90046001802f0739003e00a8011001e001c001801f0041004600280070006003c6518315005a047461f8cf9002233d2007c01d005a001c00782a7000600d40098867003500760038003080100660588006801f092c1c98007000600641ce801d002e003c2218351068e30c44738c32803b001c0018393003200941ce82a7216200740298315023a1e8c042401d8a3a30844008c42803300640034015800a00546698cc703a230e40168126802b00140038003003a00d421b80172156328c00a8c3503a232b2010c00500a61d5c67e401f800a104467a401d803e001c42c80030072007200fc005000e000c00f8c3f19ee0e6c4658016803f0a9c009801f002e0fd423890b1223e3114625842f16ca146c1ca401f80260a9c433879d2162006c01289711896146c5b48c430fe2298200dcc2f03a2319a00bc007005e005c0038003003a33540038abd0006328200bccd5068e30f2007c005001e331c00280a7000a33940028003020a0014001908d0072014c00b84eb0036132467d401b800a0c540108c74802f001467b400f802e003c00d871f005e17b4824401b8172005e00b80198006110c00e4017801e005c61e803308261ad4678401789821c7c2758d10801f018c6778003195600bc6708013068e0d440184009805a0e72002c04f0046039c00b8009001e042400280191c3a01146de40198212008c049841118ad005e007804718bd00260078023000e002400b8e0b203e409400d9022802f0024007802305460b3c15380e721261f4c40590b11c263834708896f0e5a1702004c00f004600240738c5e8013002401180e71c96042404984111c4100260048007033a011c631803704c61294039861102fa0cfc02c400f800e008c01e800f00324274006801f00860124025803b09be25346d28d9f1b52005c6d3404b803e0124011803d082225340498c448093144c00c40438032144c00f80190bd6122c26a85150226010a022c5eb0916270401e404380121294623401f80320024003802f003e17ac2528cde803f00642898007005e30ec0078019000e00bc84e800d0066001c01e8183009900660028c7b003200240028c7c8033008c00c863a801f00240118ccf0c7612d402d4009801e007c00380030086014c004802319a60a9c858850b04ae3832007c045003e010c00480050096003a00fc007000a007c056802301ce0144022c0070006010c0298039213a0034228401f800e008c01e80030086014c01c8005054e039c4a6801f00a231e42898c42808700f40118043008a27d4527831504e6098c07380db00a207ac26b80f8808b00b401e804300120fd461c40438012001c0178043008a330c01184d701ce315a022c007005e00140ce87d11d25010e01180e70089002601180070006002402180e70092011402940498012001c01782ff00790116003802f000a02b462b85eb09c2427405085d4808700f413280370012001c0178ce0806f1eec0034009807a0b3c3a08265000e008c00280fb03d6039c4a6800900620a644e6824f040e040a018cc6518fe144c6244009807a008c003803b0546420c002805705f207a4103908105220024582803118f61b1c63b4023800e00bc00380030046014c01c804b19aa0a9c00f804b19d1008e01e804b005a008c4a68c3c803f42c48e9803d00262a52002c00700aa00f42b7800300860b441998053000a00dc025801f031a0c94019802d1b2a01246c7401f807a0114003805503f206042b7804f0006010c168833300a6001401b804b003e402a02ac04f000e000c02182d10666014c15890cf000a00dc01e804b052e402c02a8185037e007e80080492006401c36f801e80ab012c002804f000e0a5c001804305a20ccc029803d200607bc00f4045809e001c02182b1219e0b3c3b08005006e185401e804b019a061c0c481bf0376011414b829d20162f4c5e890010092400c80381ed0cce015422b860109f218f2022c0430562433c01e818903d6001c02782cf0e820a8c84180050096420410381e905f2093c6624005800a010c003803d00060b441998053009e01144a6802d1871011602780070006010c168833300a600140138ff906ae00cc022404f800e000c02182d10666014c15890cf007a27d452782630522062418489cc808b00b46bb4005806e010c003803d00060a5c2b78451007200cc02982a3212600b4002863b009212d44b78da0800b001c02184510066001c5a482f9000e0a5c01e818d0086000c15182d116b61b84199826300a600146234037800e000c022803900a602dc0ce87d1009e00dc66884c900b713ac6664037809e011401b8007052e016c26482a303f213ac08b86e10d32030404c405b800e0a5c00180450072) (q (ReplayFast.packedGroup 3 0x3c671851f06020b44153831d0df21d143ce8253016a11fa001c00b000e000c0088027038500462168008800b001c017800500210026002800f004e002478c802d000a00240078027000e004c30680411b1100260138019000e00540018009038a00cc0138019005a003c61d40158016009c0078ff7004e002c0078ffd1e0a146c01680691aed004e003802f000e000c0078ee5000a001c001800f1ef600d4016802b002e0094004813880170014013800b0023003c66b400b800e003c03c800b0022004c3bc90ab001a00940138007001e000c168844f0e261afc0298a4f05224204103894703d62aac4fa807f04c6) (ReplayFast.packedGroup 0 0x1210b4003802f001a000400280030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34474 : (runProg 6 (evenMask 217) (s34474,get4 s34474 0) p34474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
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
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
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
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h37 h50 h51 h57 h68 h69 h73 h74 h85 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s34474 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,Z7699,(R u1 Z4 1)⟩,⟨(R u85 Z1127 85),Z5707,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 (R Z1893 u33 33) 37),(R Z6600 u125 125),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7106 u125 125),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z350 u69 69),Z4545,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u74 Z1343 74),Z5845,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2110,(R (R (R Z6778 u4 4) u68 68) u125 125),Z2110,Z2110⟩,⟨Z3224,Z7322,Z3224,Z3224⟩⟩,⟨⟨Z633,Z5188,Z633,Z633⟩,⟨Z1485,Z6074,Z1485,Z1485⟩,⟨(R u112 Z2269 112),(R (R (R Z6870 u4 4) u68 68) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3456,Z7421,Z3456,Z3456⟩⟩,⟨⟨Z894,Z5494,Z894,Z894⟩,⟨(R u96 Z1650 96),(R Z6332 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),(R Z6988 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3660,(R Z7530 u125 125),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3993,(R Z7724 u118 118),(R u65 Z125 65)⟩,⟨Z1201,Z5741,Z1201,Z1201⟩,⟨(R (R Z1971 u101 101) u118 118),(R (R Z6688 u118 118) u125 125),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7135,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z500 74),Z4689,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1381,Z5867,Z1381,Z1381⟩,⟨Z2170,(R (R Z6797 u4 4) u68 68),Z2170,Z2170⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7352 u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5288,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z6119,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u37 Z2315 37),Z6891,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3509,Z7450,Z3509,Z3509⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5558,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6396,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2646,(R Z7023 u119 119),Z2646,Z2646⟩,⟨Z3708,(R (R Z7563 u119 119) u125 125),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z262,Z4209,Z7756,Z262⟩,⟨(R u96 Z1241 96),Z5787,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2025 u101 101),(R (R Z6725 u4 4) u68 68),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3080,(R Z7162 u125 125),Z3080,Z3080⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4854,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1406,(R (R Z5970 u4 4) u68 68),Z1406,Z1406⟩,⟨Z2203,(R (R (R Z6817 u4 4) u68 68) u125 125),Z2203,Z2203⟩,⟨Z3331,(R Z7379 u119 119),Z3331,Z3331⟩⟩,⟨⟨Z738,Z5358,Z738,Z738⟩,⟨(R u96 Z1561 96),Z6234,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),(R Z6928 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3559,(R Z7474 u118 118),Z3559,Z3559⟩⟩,⟨⟨(R Z1010 u4 4),Z5624,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1796,(R Z6431 u118 118),Z1796,Z1796⟩,⟨Z2748,Z7066,Z2748,Z2748⟩,⟨Z3774,Z7599,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z299,Z4385,(R Z7791 u119 119),Z299⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5816,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2061 112),(R (R (R Z6744 u4 4) u68 68) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7301,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z561 u73 73),Z5053,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1431 32),(R (R (R Z6016 u4 4) u68 68) u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,(R (R Z6846 u4 4) u68 68),Z2231,Z2231⟩,⟨Z3424,(R Z7397 u125 125),Z3424,Z3424⟩⟩,⟨⟨Z773,Z5403,Z773,Z773⟩,⟨(R u96 Z1604 96),(R Z6280 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),Z6950,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3618,Z7494,Z3618,Z3618⟩⟩,⟨⟨(R u85 Z1070 85),Z5683,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1847,Z6528,Z1847,Z1847⟩,⟨Z2840,Z7085,Z2840,Z2840⟩,⟨Z3829,(R Z7624 u118 118),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3869,Z7703,(R u65 Z19 65)⟩,⟨Z1167,Z5721,Z1167,Z1167⟩,⟨Z1924,Z6644,Z1924,Z1924⟩,⟨Z2988,Z7122,Z2988,Z2988⟩⟩,⟨⟨(R Z378 u4 4),Z4605,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u74 Z1350 74),Z5854,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6783 u4 4) u68 68),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3236,(R Z7327 u118 118),Z3236,Z3236⟩⟩,⟨⟨(R Z640 u9 9),Z5252,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u85 Z1497 85),(R Z6084 u118 118),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2279 112),(R (R (R Z6875 u4 4) u68 68) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3488,Z7437,Z3488,Z3488⟩⟩,⟨⟨(R Z908 u50 50),Z5503,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1654 96),Z6344,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),Z6994,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3666,Z7536,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4029,(R Z7728 u119 119),(R u65 Z129 65)⟩,⟨(R u32 Z1210 32),Z5745,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1976 u118 118),Z6704,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3044,(R Z7140 u118 118),Z3044,Z3044⟩⟩,⟨⟨(R u74 Z504 74),Z4705,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1390,Z5871,Z1390,Z1390⟩,⟨(R u74 Z2177 74),(R (R (R Z6802 u4 4) u68 68) u119 119),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3317,(R Z7357 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R Z694 u10 10),Z5305,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1533 32),Z6130,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2343 u101 101),(R Z6896 u118 118),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3515,Z7455,Z3515,Z3515⟩⟩,⟨⟨Z968,Z5565,Z968,Z968⟩,⟨Z1756,Z6409,Z1756,Z1756⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7030 u118 118) u125 125),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3758,(R Z7583 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z284,Z4233,(R (R Z7765 u119 119) u125 125),Z284⟩,⟨(R u96 Z1247 96),Z5797,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2029 u101 101) u119 119),(R (R Z6729 u4 4) u68 68),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z3099,(R Z7167 u119 119),Z3099,Z3099⟩⟩,⟨⟨Z543,Z4882,Z543,Z543⟩,⟨Z1410,(R (R Z5978 u4 4) u68 68),Z1410,Z1410⟩,⟨Z2209,(R (R Z6833 u4 4) u68 68),Z2209,Z2209⟩,⟨Z3339,(R Z7384 u119 119),Z3339,Z3339⟩⟩,⟨⟨Z747,Z5363,Z747,Z747⟩,⟨(R u32 Z1576 32),Z6244,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),Z6936,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3566,(R Z7478 u125 125),Z3566,Z3566⟩⟩,⟨⟨Z1017,Z5645,Z1017,Z1017⟩,⟨(R (R Z1812 u97 97) u115 115),Z6440,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7071,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3810,Z7603,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z310,Z4405,(R Z7796 u125 125),Z310⟩,⟨Z1329,Z5826,Z1329,Z1329⟩,⟨(R u112 Z2070 112),(R (R Z6764 u4 4) u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3166,Z7305,Z3166,Z3166⟩⟩,⟨⟨(R Z588 u10 10),Z5137,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1445 96),(R (R Z6024 u4 4) u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2237,(R (R (R Z6851 u4 4) u68 68) u118 118),Z2237,Z2237⟩,⟨Z3430,Z7404,Z3430,Z3430⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5414,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),Z6288,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),Z6962,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3633,Z7498,Z3633,Z3633⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5693,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1858,(R Z6552 u118 118),Z1858,Z1858⟩,⟨Z2865,(R Z7091 u119 119),Z2865,Z2865⟩,⟨Z3842,(R (R Z7629 u119 119) u125 125),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3874,(R Z7714 u119 119),(R u1 Z42 1)⟩,⟨(R u85 Z1175 85),Z5727,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1930 37),(R Z6656 u118 118),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7126,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z395,Z4625,Z395,Z395⟩,⟨Z1360,Z5858,Z1360,Z1360⟩,⟨Z2144,(R (R (R Z6788 u4 4) u68 68) u118 118),Z2144,Z2144⟩,⟨(R Z3260 u125 125),(R Z7331 u125 125),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z647,Z5266,Z647,Z647⟩,⟨Z1504,Z6096,Z1504,Z1504⟩,⟨(R u112 Z2286 112),(R (R (R (R Z6880 u4 4) u68 68) u119 119) u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3495,Z7441,Z3495,Z3495⟩⟩,⟨⟨Z926,Z5526,Z926,Z926⟩,⟨(R u96 Z1658 96),Z6351,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R Z7004 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3677,(R Z7548 u119 119),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4117,(R Z7737 u119 119),(R u1 Z199 1)⟩,⟨(R u32 Z1218 32),Z5757,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u37 Z1990 37),(R (R Z6715 u4 4) u68 68),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7144 u125 125),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4725,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1398,(R Z5934 u118 118),Z1398,Z1398⟩,⟨(R u74 Z2182 74),(R (R Z6808 u4 4) u68 68),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3321,(R Z7361 u125 125),Z3321,Z3321⟩⟩,⟨⟨(R u74 Z704 74),Z5312,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1547 96),Z6144,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2347 u101 101) u125 125),(R Z6900 u125 125),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,⟨Z3536,Z7459,Z3536,Z3536⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5577,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1762 u97 97) u114 114),Z6415,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2672,Z7057,Z2672,Z2672⟩,⟨Z3762,Z7590,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z288,Z4277,(R Z7778 u119 119),Z288⟩,⟨(R (R Z1278 u9 9) u57 57),Z5807,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2039 48),(R (R Z6734 u4 4) u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3104,(R Z7171 u125 125),Z3104,Z3104⟩⟩,⟨⟨Z547,Z4903,Z547,Z547⟩,⟨(R u32 Z1414 32),(R (R Z5994 u4 4) u68 68),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2219,(R (R Z6837 u4 4) u68 68),Z2219,Z2219⟩,⟨Z3384,(R (R Z7388 u118 118) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z762,Z5374,Z762,Z762⟩,⟨(R u32 Z1580 32),Z6258,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),(R Z6941 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3577,(R (R Z7482 u118 118) u125 125),Z3577,Z3577⟩⟩,⟨⟨Z1028,Z5658,Z1028,Z1028⟩,⟨Z1818,Z6497,Z1818,Z1818⟩,⟨Z2795,Z7076,Z2795,Z2795⟩,⟨Z3817,(R Z7614 u119 119),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z331,Z4433,(R (R Z7829 u119 119) u125 125),Z331⟩,⟨Z1335,Z5830,Z1335,Z1335⟩,⟨(R u112 Z2076 112),(R (R Z6769 u4 4) u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3205 u118 118) u125 125),Z7311,(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨(R u74 Z595 74),Z5156,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1452 96),Z6038,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z6855 u4 4) u68 68) u125 125),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3443,Z7408,Z3443,Z3443⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5453,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1642 32),Z6300,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z6968,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3642,Z7515,Z3642,Z3642⟩⟩,⟨⟨Z1115,Z5698,Z1115,Z1115⟩,⟨(R Z1868 u68 68),(R Z6566 u125 125),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2890 u118 118) u119 119),Z7097,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3854,Z7688,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3884,(R Z7719 u119 119),(R u65 Z68 65)⟩,⟨(R u85 Z1186 85),Z5733,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1943,(R Z6672 u125 125),Z1943,Z1943⟩,⟨Z3006,Z7131,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z496 74),Z4645,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1375,Z5863,Z1375,Z1375⟩,⟨(R u74 Z2166 74),(R (R (R Z6792 u4 4) u68 68) u125 125),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7347,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5281,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1519,Z6110,Z1519,Z1519⟩,⟨Z2307,Z6886,Z2307,Z2307⟩,⟨Z3503,Z7446,Z3503,Z3503⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5548,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1727,Z6368,Z1727,Z1727⟩,⟨(R u112 Z2487 112),(R Z7008 u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3701,(R Z7556 u125 125),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4181,(R Z7750 u119 119),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u96 Z1232 96),Z5767,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2002,(R (R Z6720 u4 4) u68 68),Z2002,Z2002⟩,⟨Z3054,(R Z7157 u125 125),Z3054,Z3054⟩⟩,⟨⟨Z518,Z4821,Z518,Z518⟩,⟨Z1402,(R (R Z5958 u4 4) u68 68),Z1402,Z1402⟩,⟨Z2193,(R (R (R Z6813 u4 4) u68 68) u118 118),Z2193,Z2193⟩,⟨Z3325,Z7367,Z3325,Z3325⟩⟩,⟨⟨Z721,Z5337,Z721,Z721⟩,⟨(R u96 Z1557 96),Z6160,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z6922,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3542,(R Z7470 u119 119),Z3542,Z3542⟩⟩,⟨⟨Z989,Z5585,Z989,Z989⟩,⟨(R (R Z1786 u33 33) u51 51),Z6424,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7062,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3767,Z7594,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4337,(R Z7783 u119 119),(R Z295 u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5812,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2047 48),(R (R Z6739 u4 4) u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3121,Z7296,Z3121,Z3121⟩⟩,⟨⟨Z557,Z5024,Z557,Z557⟩,⟨(R u32 Z1424 32),(R (R Z6008 u4 4) u68 68),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2227,(R (R Z6842 u4 4) u68 68),Z2227,Z2227⟩,⟨Z3393,(R Z7393 u119 119),Z3393,Z3393⟩⟩,⟨⟨Z766,Z5391,Z766,Z766⟩,⟨(R u96 Z1600 96),Z6270,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R Z6945 u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3614,(R Z7487 u125 125),Z3614,Z3614⟩⟩,⟨⟨(R Z1038 u68 68),Z5671,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1832,Z6512,Z1832,Z1832⟩,⟨(R (R Z2808 u51 51) u53 53),Z7080,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3824,(R Z7618 u118 118),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z346,Z4509,(R (R Z7843 u118 118) u119 119),Z346⟩,⟨(R u74 Z1339 74),Z5834,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z6774 u4 4) u68 68) u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3210 u118 118),(R Z7316 u119 119),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z621,Z5179,Z621,Z621⟩,⟨Z1466,Z6058,Z1466,Z1466⟩,⟨(R u48 Z2254 48),(R (R Z6866 u4 4) u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3449,Z7416,Z3449,Z3449⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5482,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1646 96),Z6322,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),Z6983,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3649,Z7522,Z3649,Z3649⟩⟩,⟨⟨Z1121,Z5703,Z1121,Z1121⟩,⟨(R u37 Z1875 37),(R Z6584 u118 118),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2959,(R Z7102 u118 118),Z2959,Z2959⟩,⟨Z3860,(R Z7693 u119 119),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R Z7700 u118 118),(R u1 Z6 1)⟩,⟨(R u85 Z1129 85),Z5712,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),Z6632,(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7118,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z352 u69 69),Z4581,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u74 Z1347 74),Z5849,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6779 u4 4) u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3225,Z7323,Z3225,Z3225⟩⟩,⟨⟨Z634,Z5189,Z634,Z634⟩,⟨(R Z1487 u21 21),Z6076,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2273 112),(R (R Z6871 u4 4) u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3460,(R Z7422 u125 125),Z3460,Z3460⟩⟩,⟨⟨Z897,Z5499,Z897,Z897⟩,⟨(R u96 Z1651 96),(R Z6336 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),Z6990,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3661,Z7532,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4013,(R Z7725 u118 118),(R u65 Z126 65)⟩,⟨(R u32 Z1203 32),Z5742,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z1973 u101 101) u118 118),(R Z6692 u119 119),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7136 u125 125),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4693,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1382,Z5868,Z1382,Z1382⟩,⟨(R u74 Z2171 74),(R (R Z6799 u4 4) u68 68),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7353,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z671,Z5291,Z671,Z671⟩,⟨(R u32 Z1530 32),Z6120,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2328,Z6892,Z2328,Z2328⟩,⟨Z3510,Z7451,Z3510,Z3510⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5560,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6397 u125 125),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2647,Z7024,Z2647,Z2647⟩,⟨Z3716,(R Z7565 u125 125),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z263,Z4217,(R Z7758 u125 125),Z263⟩,⟨(R u96 Z1242 96),Z5788,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2026 u101 101) u119 119),(R (R (R Z6726 u4 4) u68 68) u118 118),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z3086,(R (R Z7163 u118 118) u119 119),Z3086,Z3086⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4865,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1407,(R (R Z5971 u4 4) u68 68),Z1407,Z1407⟩,⟨Z2204,(R (R Z6829 u4 4) u68 68),Z2204,Z2204⟩,⟨Z3333,Z7380,Z3333,Z3333⟩⟩,⟨⟨Z739,Z5359,Z739,Z739⟩,⟨(R u32 Z1573 32),Z6236,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),Z6932,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3560,(R Z7475 u119 119),Z3560,Z3560⟩⟩,⟨⟨Z1011,Z5630,Z1011,Z1011⟩,⟨Z1798,(R Z6432 u118 118),Z1798,Z1798⟩,⟨Z2749,(R Z7067 u125 125),Z2749,Z2749⟩,⟨Z3793,(R Z7600 u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z300,Z4389,(R Z7792 u119 119),Z300⟩,⟨Z1307,Z5823,Z1307,Z1307⟩,⟨(R u112 Z2064 112),(R (R Z6745 u4 4) u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7302 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z562 u73 73),Z5056,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1432 32),(R (R Z6018 u4 4) u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2232,(R (R (R Z6847 u4 4) u68 68) u125 125),Z2232,Z2232⟩,⟨Z3425,Z7398,Z3425,Z3425⟩⟩,⟨⟨Z774,Z5408,Z774,Z774⟩,⟨(R u96 Z1605 96),Z6282,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R Z6955 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3619,Z7495,Z3619,Z3619⟩⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),Z5684,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨Z1850,(R Z6532 u125 125),Z1850,Z1850⟩,⟨Z2841,Z7086,Z2841,Z2841⟩,⟨Z3830,(R (R Z7626 u118 118) u125 125),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3870,(R Z7704 u125 125),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R Z1169 u21 21),Z5723,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1925 37),Z6648,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7123 u118 118),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R Z379 u4 4),Z4609,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1351,Z5855,Z1351,Z1351⟩,⟨Z2136,(R (R Z6784 u4 4) u68 68),Z2136,Z2136⟩,⟨Z3256,(R Z7328 u119 119),Z3256,Z3256⟩⟩,⟨⟨(R Z641 u9 9),Z5255,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1498,(R Z6086 u119 119),Z1498,Z1498⟩,⟨(R u112 Z2280 112),(R (R (R Z6876 u4 4) u68 68) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3489,Z7438,Z3489,Z3489⟩⟩,⟨⟨Z920,Z5504,Z920,Z920⟩,⟨(R u96 Z1655 96),(R Z6346 u125 125),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),Z6999,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3668,Z7537,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R (R Z7729 u119 119) u125 125),(R u65 Z130 65)⟩,⟨(R u32 Z1212 32),Z5746,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,(R Z6708 u125 125),Z1977,Z1977⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7141 u119 119),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R u74 Z505 74),Z4713,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1394,Z5872,Z1394,Z1394⟩,⟨(R u74 Z2178 74),(R (R Z6804 u4 4) u68 68),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3318,(R Z7358 u119 119),Z3318,Z3318⟩⟩,⟨⟨Z695,Z5306,Z695,Z695⟩,⟨(R u32 Z1534 32),Z6134,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u125 125),(R Z6897 u119 119),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3527,(R Z7456 u118 118),Z3527,Z3527⟩⟩,⟨⟨Z970,Z5572,Z970,Z970⟩,⟨(R (R Z1759 u97 97) u114 114),Z6411,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7053,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3759,(R Z7584 u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z285,Z4237,(R Z7768 u125 125),Z285⟩,⟨Z1254,Z5801,Z1254,Z1254⟩,⟨Z2030,(R (R (R Z6730 u4 4) u68 68) u125 125),Z2030,Z2030⟩,⟨Z3100,(R Z7168 u119 119),Z3100,Z3100⟩⟩,⟨⟨Z544,Z4889,Z544,Z544⟩,⟨Z1411,(R (R Z5986 u4 4) u68 68),Z1411,Z1411⟩,⟨Z2212,(R (R (R Z6834 u4 4) u68 68) u118 118),Z2212,Z2212⟩,⟨Z3372,Z7385,Z3372,Z3372⟩⟩,⟨⟨Z748,Z5368,Z748,Z748⟩,⟨(R u32 Z1577 32),Z6250,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2386 112),Z6937,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3572,(R (R Z7479 u118 118) u119 119),Z3572,Z3572⟩⟩,⟨⟨Z1019,Z5646,Z1019,Z1019⟩,⟨(R (R Z1814 u97 97) u115 115),Z6444,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7072,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3813,(R Z7604 u125 125),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z320,Z4409,(R Z7818 u118 118),Z320⟩,⟨(R Z1330 u10 10),Z5827,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2071 112),(R (R Z6765 u4 4) u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3167,(R Z7306 u125 125),Z3167,Z3167⟩⟩,⟨⟨(R Z590 u4 4),Z5143,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1446 96),(R (R (R Z6026 u4 4) u68 68) u125 125),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,(R (R (R Z6852 u4 4) u68 68) u119 119),Z2238,Z2238⟩,⟨Z3433,Z7405,Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5415,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1624,(R Z6290 u125 125),Z1624,Z1624⟩,⟨(R u112 Z2431 112),Z6964,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3635,Z7499,Z3635,Z3635⟩⟩,⟨⟨Z1095,Z5694,Z1095,Z1095⟩,⟨Z1865,(R Z6556 u119 119),Z1865,Z1865⟩,⟨Z2866,Z7093,Z2866,Z2866⟩,⟨Z3847,Z7630,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3875,Z7715,(R u1 Z45 1)⟩,⟨(R u85 Z1177 85),Z5728,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1931 37),(R Z6660 u119 119),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R Z2998 u114 114),(R Z7127 u125 125),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z400 u68 68),Z4629,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1362,Z5859,Z1362,Z1362⟩,⟨(R Z2159 u10 10),(R (R (R Z6789 u4 4) u68 68) u119 119),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3261 u119 119) u125 125),Z7343,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z648,Z5267,Z648,Z648⟩,⟨(R u85 Z1506 85),(R Z6098 u125 125),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2287 112),(R (R (R Z6882 u4 4) u68 68) u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3496,Z7442,Z3496,Z3496⟩⟩,⟨⟨(R Z930 u81 81),Z5529,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1712,Z6352,Z1712,Z1712⟩,⟨(R u112 Z2483 112),(R Z7005 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3686,(R Z7551 u125 125),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4121,Z7738,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u32 Z1219 32),Z5760,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u37 Z1991 37),(R (R Z6716 u4 4) u68 68),(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨(R Z3050 u115 115),(R Z7153 u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4729,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1399,Z5942,Z1399,Z1399⟩,⟨Z2183,(R (R Z6809 u4 4) u68 68),Z2183,Z2183⟩,⟨Z3322,Z7363,Z3322,Z3322⟩⟩,⟨⟨Z705,Z5323,Z705,Z705⟩,⟨(R u96 Z1548 96),Z6148,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),Z6917,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3538,(R Z7460 u125 125),Z3538,Z3538⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5580,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6416,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2673,Z7058,Z2673,Z2673⟩,⟨Z3763,Z7591,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z289,Z4293,Z7779,Z289⟩,⟨(R (R Z1279 u9 9) u57 57),Z5809,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2041 48),(R (R Z6735 u4 4) u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3108,(R Z7172 u125 125),Z3108,Z3108⟩⟩,⟨⟨Z548,Z5001,Z548,Z548⟩,⟨(R u32 Z1418 32),(R (R Z5996 u4 4) u68 68),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2223,(R (R (R Z6838 u4 4) u68 68) u125 125),Z2223,Z2223⟩,⟨Z3385,(R Z7390 u118 118),Z3385,Z3385⟩⟩,⟨⟨Z763,Z5377,Z763,Z763⟩,⟨(R u32 Z1581 32),Z6260,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),(R Z6942 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3591,(R Z7483 u119 119),Z3591,Z3591⟩⟩,⟨⟨Z1030,Z5661,Z1030,Z1030⟩,⟨Z1819,Z6499,Z1819,Z1819⟩,⟨Z2796,(R Z7077 u118 118),Z2796,Z2796⟩,⟨Z3820,Z7615,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z332,Z4449,Z7830,Z332⟩,⟨(R u74 Z1336 74),Z5831,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2079,(R (R Z6770 u4 4) u68 68),Z2079,Z2079⟩,⟨(R (R Z3206 u118 118) u125 125),Z7313,(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨(R u74 Z607 74),Z5161,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1456 96),Z6042,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),(R (R Z6863 u4 4) u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3445,Z7409,Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5459,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1643 96),Z6310,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),Z6969,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3644,(R Z7518 u119 119),Z3644,Z3644⟩⟩,⟨⟨(R Z1116 u21 21),Z5699,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1869 u68 68),Z6576,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2892 u118 118),Z7098,(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3855,Z7690,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3885,Z7720,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1188 85),Z5734,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1950,(R (R Z6676 u118 118) u119 119),Z1950,Z1950⟩,⟨Z3009,(R Z7132 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z497 74),Z4673,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1376,Z5864,Z1376,Z1376⟩,⟨Z2167,(R (R Z6793 u4 4) u68 68),Z2167,Z2167⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7348 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5283,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1520 32),Z6113,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u37 Z2312 37),Z6887,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3505,Z7447,Z3505,Z3505⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5551,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1730,(R Z6384 u118 118),Z1730,Z1730⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z7019,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3703,(R (R Z7557 u118 118) u119 119),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z247,Z4193,Z7752,Z247⟩,⟨(R u96 Z1235 96),Z5779,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2010,(R (R Z6721 u4 4) u68 68),Z2010,Z2010⟩,⟨Z3075,(R Z7158 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z519,Z4843,Z519,Z519⟩,⟨Z1403,(R (R Z5960 u4 4) u68 68),Z1403,Z1403⟩,⟨Z2197,(R (R (R Z6814 u4 4) u68 68) u119 119),Z2197,Z2197⟩,⟨Z3326,Z7368,Z3326,Z3326⟩⟩,⟨⟨Z724,Z5353,Z724,Z724⟩,⟨(R u96 Z1558 96),Z6162,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z6923,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3553,Z7471,Z3553,Z3553⟩⟩,⟨⟨Z990,Z5586,Z990,Z990⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6428,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7063 u118 118),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3769,Z7595,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4349,(R (R Z7787 u118 118) u119 119),(R Z296 u69 69)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5813,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2048 48),(R (R Z6741 u4 4) u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7297,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z558,Z5028,Z558,Z558⟩,⟨(R u32 Z1425 32),(R (R (R Z6010 u4 4) u68 68) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2228,(R (R (R Z6843 u4 4) u68 68) u118 118),Z2228,Z2228⟩,⟨Z3394,(R (R Z7394 u119 119) u125 125),Z3394,Z3394⟩⟩,⟨⟨Z768,Z5393,Z768,Z768⟩,⟨(R u96 Z1601 96),Z6272,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2406 48),Z6946,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3615,(R Z7488 u125 125),Z3615,Z3615⟩⟩,⟨⟨(R Z1039 u68 68),Z5678,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1844 u4 4),(R Z6514 u118 118),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7081 u125 125),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3826,(R Z7619 u119 119),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4529,(R (R Z7848 u118 118) u125 125),(R Z347 u69 69)⟩,⟨Z1340,Z5836,Z1340,Z1340⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6775 u4 4) u68 68) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3211,Z7317,Z3211,Z3211⟩⟩,⟨⟨Z622,Z5183,Z622,Z622⟩,⟨Z1472,Z6062,Z1472,Z1472⟩,⟨(R u48 Z2259 48),(R (R Z6867 u4 4) u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3452,(R Z7418 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5484,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1647 96),Z6324,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),Z6985,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3651,Z7524,Z3651,Z3651⟩⟩,⟨⟨(R u85 Z1122 85),Z5704,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1880 37),(R Z6588 u119 119),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2962,(R Z7103 u119 119),Z2962,Z2962⟩,⟨Z3861,Z7694,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3867,(R Z7701 u119 119),(R u1 Z13 1)⟩,⟨(R Z1147 u118 118),Z5713,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),(R Z6636 u118 118),(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7119,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z353,Z4589,Z353,Z353⟩,⟨Z1348,Z5852,Z1348,Z1348⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6780 u4 4) u68 68),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3226,Z7325,Z3226,Z3226⟩⟩,⟨⟨Z638,Z5192,Z638,Z638⟩,⟨(R Z1488 u21 21),Z6080,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2274 112),(R (R Z6872 u4 4) u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3465,Z7434,Z3465,Z3465⟩⟩,⟨⟨(R Z906 u50 50),Z5500,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1652 96),Z6338,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),(R Z6991 u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3663,(R Z7534 u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R (R Z7726 u118 118) u125 125),(R u65 Z127 65)⟩,⟨(R u32 Z1206 32),Z5743,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z6696 u119 119),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7138,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z502 74),Z4697,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1388,Z5869,Z1388,Z1388⟩,⟨(R u74 Z2172 74),(R (R Z6800 u4 4) u68 68),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7355,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z692 u10 10),Z5298,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1531 32),Z6126,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,Z6894,Z2334,Z2334⟩,⟨Z3512,(R Z7452 u125 125),Z3512,Z3512⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5561,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1749,(R Z6399 u125 125),Z1749,Z1749⟩,⟨Z2648,(R (R Z7027 u118 118) u119 119),Z2648,Z2648⟩,⟨Z3719,(R Z7566 u125 125),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z267,Z4221,(R Z7763 u119 119),Z267⟩,⟨(R u96 Z1244 96),Z5792,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2027 u101 101) u119 119),(R (R (R Z6727 u4 4) u68 68) u119 119),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z3087,(R Z7165 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4875,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1408,(R (R Z5974 u4 4) u68 68),Z1408,Z1408⟩,⟨Z2205,(R (R Z6830 u4 4) u68 68),Z2205,Z2205⟩,⟨Z3335,Z7381,Z3335,Z3335⟩⟩,⟨⟨Z741,Z5360,Z741,Z741⟩,⟨(R u32 Z1574 32),Z6238,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),Z6933,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3561,Z7476,Z3561,Z3561⟩⟩,⟨⟨(R Z1015 u4 4),Z5643,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1800,(R Z6433 u119 119),Z1800,Z1800⟩,⟨Z2750,Z7068,Z2750,Z2750⟩,⟨Z3794,(R Z7601 u119 119),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z308,Z4397,(R (R Z7793 u119 119) u125 125),Z308⟩,⟨Z1316,Z5824,Z1316,Z1316⟩,⟨(R u112 Z2065 112),(R (R Z6746 u4 4) u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3158,(R Z7303 u119 119),Z3158,Z3158⟩⟩,⟨⟨(R Z564 u73 73),Z5072,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1440 96),(R (R Z6020 u4 4) u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,(R (R Z6849 u4 4) u68 68),Z2235,Z2235⟩,⟨Z3427,Z7401,Z3427,Z3427⟩⟩,⟨⟨Z775,Z5409,Z775,Z775⟩,⟨(R u96 Z1606 96),Z6284,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),Z6956,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3620,(R Z7496 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),Z5685,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨Z1852,Z6544,Z1852,Z1852⟩,⟨Z2843,Z7088,Z2843,Z2843⟩,⟨Z3831,(R Z7627 u119 119),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3871,Z7712,Z35⟩,⟨(R Z1170 u21 21),Z5724,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1927 37),(R Z6650 u125 125),(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7124 u119 119),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z382,Z4613,Z382,Z382⟩,⟨(R u74 Z1353 74),Z5856,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2141,(R (R Z6786 u4 4) u68 68),Z2141,Z2141⟩,⟨(R (R Z3258 u119 119) u125 125),Z7329,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨(R Z643 u9 9),Z5257,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u85 Z1500 85),(R Z6088 u119 119),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2281 112),(R (R (R (R Z6877 u4 4) u68 68) u118 118) u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3491,(R Z7439 u118 118),Z3491,Z3491⟩⟩,⟨⟨Z921,Z5505,Z921,Z921⟩,⟨(R u96 Z1656 96),(R Z6348 u125 125),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),Z7002,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3670,(R Z7538 u125 125),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4045,Z7730,(R Z139 u68 68)⟩,⟨(R u32 Z1215 32),Z5747,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u37 Z1978 37),(R Z6712 u125 125),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R (R Z3047 u115 115) u121 121),Z7142,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4717,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1395,Z5914,Z1395,Z1395⟩,⟨Z2179,(R (R (R Z6805 u4 4) u68 68) u125 125),Z2179,Z2179⟩,⟨Z3319,Z7359,Z3319,Z3319⟩⟩,⟨⟨(R Z697 u10 10),Z5308,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1535 32),Z6136,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2345 u101 101) u125 125),Z6898,(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,⟨Z3528,(R Z7457 u119 119),Z3528,Z3528⟩⟩,⟨⟨Z979,Z5574,Z979,Z979⟩,⟨(R Z1760 u97 97),Z6412,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7054,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3760,(R Z7587 u125 125),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z286,Z4245,Z7776,Z286⟩,⟨Z1255,Z5805,Z1255,Z1255⟩,⟨(R u48 Z2035 48),(R (R Z6732 u4 4) u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3101,(R (R Z7169 u119 119) u125 125),Z3101,Z3101⟩⟩,⟨⟨Z545,Z4899,Z545,Z545⟩,⟨Z1412,(R (R Z5990 u4 4) u68 68),Z1412,Z1412⟩,⟨Z2214,(R (R (R Z6835 u4 4) u68 68) u119 119),Z2214,Z2214⟩,⟨Z3375,Z7386,Z3375,Z3375⟩⟩,⟨⟨Z749,Z5369,Z749,Z749⟩,⟨(R u32 Z1578 32),Z6252,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),Z6939,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3574,(R Z7480 u118 118),Z3574,Z3574⟩⟩,⟨⟨Z1022,Z5649,Z1022,Z1022⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6448 u125 125),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7073,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3814,Z7612,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4413,(R Z7827 u119 119),(R Z322 u3 3)⟩,⟨(R Z1331 u10 10),Z5828,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u112 Z2073 112),(R (R Z6766 u4 4) u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3181,Z7307,Z3181,Z3181⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5146,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1450 96),(R (R (R Z6028 u4 4) u68 68) u125 125),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2240,(R (R Z6853 u4 4) u68 68),Z2240,Z2240⟩,⟨Z3434,(R Z7406 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5416,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1627 32),(R Z6292 u125 125),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2432 112),(R Z6966 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3639,(R Z7500 u125 125),Z3639,Z3639⟩⟩,⟨⟨Z1113,Z5695,Z1113,Z1113⟩,⟨(R Z1866 u68 68),Z6560,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7094 u125 125),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3848,(R Z7631 u125 125),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3878,Z7716,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1180,Z5730,Z1180,Z1180⟩,⟨(R u37 Z1932 37),Z6664,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z2999,Z7128,Z2999,Z2999⟩⟩,⟨⟨(R Z404 u68 68),Z4633,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1368,Z5860,Z1368,Z1368⟩,⟨(R Z2162 u10 10),(R (R Z6790 u4 4) u68 68),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3262 u119 119),Z7344,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z654,Z5274,Z654,Z654⟩,⟨(R u85 Z1509 85),Z6106,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2295,(R (R (R Z6883 u4 4) u68 68) u125 125),Z2295,Z2295⟩,⟨Z3500,(R Z7443 u125 125),Z3500,Z3500⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5541,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1723,Z6360,Z1723,Z1723⟩,⟨(R u112 Z2484 112),Z7006,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3697,(R Z7553 u119 119),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4153,Z7739,(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z5764,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u37 Z1993 37),(R (R Z6717 u4 4) u68 68),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7154 u119 119),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4779,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1400,(R (R Z5954 u4 4) u68 68),Z1400,Z1400⟩,⟨Z2189,(R (R Z6811 u4 4) u68 68),Z2189,Z2189⟩,⟨Z3323,(R Z7365 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u74 Z714 74),Z5330,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1549 96),(R Z6154 u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),Z6919,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3539,Z7468,Z3539,Z3539⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5581,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1765,Z6421,Z1765,Z1765⟩,⟨Z2674,Z7059,Z2674,Z2674⟩,⟨Z3764,(R Z7592 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z293,Z4305,Z7780,Z293⟩,⟨(R (R Z1280 u9 9) u57 57),Z5810,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2044 48),(R (R Z6737 u4 4) u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3109,Z7293,Z3109,Z3109⟩⟩,⟨⟨Z555,Z5007,Z555,Z555⟩,⟨(R u32 Z1419 32),(R (R Z6002 u4 4) u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2224,(R (R Z6839 u4 4) u68 68),Z2224,Z2224⟩,⟨Z3388,(R (R Z7391 u118 118) u125 125),Z3388,Z3388⟩⟩,⟨⟨Z764,Z5381,Z764,Z764⟩,⟨(R u32 Z1582 32),Z6266,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2401,Z6943,Z2401,Z2401⟩,⟨Z3595,(R Z7484 u119 119),Z3595,Z3595⟩⟩,⟨⟨(R Z1036 u68 68),Z5668,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1820,Z6500,Z1820,Z1820⟩,⟨Z2797,(R Z7078 u119 119),Z2797,Z2797⟩,⟨Z3821,Z7616,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z333,Z4493,(R Z7837 u119 119),Z333⟩,⟨Z1337,Z5832,Z1337,Z1337⟩,⟨Z2083,(R (R Z6772 u4 4) u68 68),Z2083,Z2083⟩,⟨(R Z3207 u125 125),Z7314,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R Z616 u68 68),Z5164,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1457 96),Z6046,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z6864 u4 4) u68 68) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3446,(R Z7410 u125 125),Z3446,Z3446⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5476,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1644 96),Z6312,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),(R Z6970 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3645,Z7520,Z3645,Z3645⟩⟩,⟨⟨(R Z1117 u21 21),Z5700,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z1870 u68 68),Z6580,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2946,Z7100,Z2946,Z2946⟩,⟨Z3856,Z7691,Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3886,(R Z7722 u125 125),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1191,Z5738,Z1191,Z1191⟩,⟨Z1963,(R Z6680 u118 118),Z1963,Z1963⟩,⟨Z3018,(R Z7133 u119 119),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z498 74),Z4677,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1377,Z5865,Z1377,Z1377⟩,⟨Z2168,(R (R Z6795 u4 4) u68 68),Z2168,Z2168⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7349 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z668 u69 69),Z5284,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1521 32),Z6115,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u37 Z2313 37),Z6888,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3506,(R Z7448 u118 118),Z3506,Z3506⟩⟩,⟨⟨Z936,Z5554,Z936,Z936⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6388 u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2628,(R Z7021 u125 125),Z2628,Z2628⟩,⟨Z3704,(R Z7559 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z260,Z4197,(R Z7753 u125 125),Z260⟩,⟨(R u96 Z1236 96),Z5784,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,(R (R Z6722 u4 4) u68 68),Z2021,Z2021⟩,⟨Z3077,(R Z7159 u119 119),Z3077,Z3077⟩⟩,⟨⟨Z522,Z4846,Z522,Z522⟩,⟨Z1404,(R (R Z5968 u4 4) u68 68),Z1404,Z1404⟩,⟨Z2200,(R (R Z6815 u4 4) u68 68),Z2200,Z2200⟩,⟨Z3327,(R Z7369 u125 125),Z3327,Z3327⟩⟩,⟨⟨Z735,Z5355,Z735,Z735⟩,⟨(R u96 Z1559 96),Z6164,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),Z6925,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3555,Z7472,Z3555,Z3555⟩⟩,⟨⟨Z991,Z5597,Z991,Z991⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6429 u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7064 u119 119),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3771,(R Z7596 u125 125),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4353,(R Z7789 u118 118),(R Z297 u69 69)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5814,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2050 48),(R (R Z6742 u4 4) u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7298,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z559 u73 73),Z5047,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1426 32),(R (R (R Z6012 u4 4) u68 68) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,(R (R (R Z6844 u4 4) u68 68) u119 119),Z2229,Z2229⟩,⟨Z3395,Z7395,Z3395,Z3395⟩⟩,⟨⟨Z771,Z5394,Z771,Z771⟩,⟨(R u96 Z1602 96),(R Z6274 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),Z6948,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3616,Z7491,Z3616,Z3616⟩⟩,⟨⟨(R Z1040 u68 68),Z5679,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1845,(R Z6516 u118 118),Z1845,Z1845⟩,⟨(R (R Z2810 u51 51) u53 53),Z7082,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3827,(R Z7622 u125 125),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z348 u69 69),Z4533,(R Z7849 u119 119),(R Z348 u69 69)⟩,⟨(R u74 Z1341 74),Z5837,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6776 u4 4) u68 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3222,Z7318,Z3222,Z3222⟩⟩,⟨⟨Z628,Z5185,Z628,Z628⟩,⟨Z1473,Z6064,Z1473,Z1473⟩,⟨(R u48 Z2260 48),(R (R (R Z6868 u4 4) u68 68) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3454,(R Z7419 u119 119),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5487,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1648 96),Z6328,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),Z6986,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3652,(R Z7527 u119 119),Z3652,Z3652⟩⟩,⟨⟨(R u85 Z1124 85),Z5705,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1886 37),Z6592,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2965,Z7104,Z2965,Z2965⟩,⟨Z3862,(R Z7696 u125 125),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3868,Z7702,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z1148,Z5720,Z1148,Z1148⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),(R Z6640 u119 119),(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨Z2985,Z7121,Z2985,Z2985⟩⟩,⟨⟨Z377,Z4601,Z377,Z377⟩,⟨(R u74 Z1349 74),Z5853,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6782 u4 4) u68 68),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3228,Z7326,Z3228,Z3228⟩⟩,⟨⟨(R Z639 u9 9),Z5230,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R Z1490 u21 21),(R Z6082 u118 118),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2275 112),(R (R (R Z6873 u4 4) u68 68) u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3467,Z7435,Z3467,Z3467⟩⟩,⟨⟨(R Z907 u50 50),Z5501,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1653 96),Z6340,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),Z6992,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3665,(R Z7535 u119 119),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R Z7727 u119 119),(R u65 Z128 65)⟩,⟨(R u32 Z1209 32),Z5744,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1975 u101 101) u118 118),(R (R Z6700 u119 119) u125 125),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z3035,Z7139,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z503 74),Z4701,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1389,Z5870,Z1389,Z1389⟩,⟨Z2176,(R (R (R Z6801 u4 4) u68 68) u118 118),Z2176,Z2176⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7356,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z693 u10 10),Z5303,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1532 32),Z6128,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2342 u101 101) u125 125),Z6895,(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3514,Z7454,Z3514,Z3514⟩⟩,⟨⟨Z967,Z5563,Z967,Z967⟩,⟨Z1753,Z6408,Z1753,Z1753⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7029 u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3756,Z7578,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z272,Z4229,(R Z7764 u119 119),Z272⟩,⟨(R u96 Z1245 96),Z5794,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2028 u119 119),(R (R Z6728 u4 4) u68 68),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3092,(R (R Z7166 u118 118) u125 125),Z3092,Z3092⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4878,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1409,(R (R Z5976 u4 4) u68 68),Z1409,Z1409⟩,⟨Z2206,(R (R Z6832 u4 4) u68 68),Z2206,Z2206⟩,⟨Z3337,(R Z7382 u125 125),Z3337,Z3337⟩⟩,⟨⟨Z743,Z5362,Z743,Z743⟩,⟨(R u32 Z1575 32),Z6242,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),Z6935,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3564,Z7477,Z3564,Z3564⟩⟩,⟨⟨Z1016,Z5644,Z1016,Z1016⟩,⟨Z1809,(R Z6436 u119 119),Z1809,Z1809⟩,⟨Z2754,Z7069,Z2754,Z2754⟩,⟨Z3799,Z7602,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z309,Z4401,Z7794,Z309⟩,⟨(R Z1328 u10 10),Z5825,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2067 112),(R (R (R Z6747 u4 4) u68 68) u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3163,Z7304,Z3163,Z3163⟩⟩,⟨⟨Z565,Z5097,Z565,Z565⟩,⟨(R u96 Z1444 96),(R (R Z6022 u4 4) u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,(R (R Z6850 u4 4) u68 68),Z2236,Z2236⟩,⟨Z3428,Z7402,Z3428,Z3428⟩⟩,⟨⟨Z777,Z5413,Z777,Z777⟩,⟨(R u96 Z1607 96),Z6286,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),Z6961,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3632,(R Z7497 u119 119),Z3632,Z3632⟩⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),Z5692,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨Z1856,Z6548,Z1856,Z1856⟩,⟨Z2864,(R Z7090 u118 118),Z2864,Z2864⟩,⟨Z3832,(R Z7628 u119 119),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3872,(R Z7713 u118 118),(R u1 Z41 1)⟩,⟨(R Z1172 u21 21),Z5726,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u37 Z1929 37),(R Z6652 u125 125),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7125,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z383,Z4617,Z383,Z383⟩,⟨Z1355,Z5857,Z1355,Z1355⟩,⟨Z2142,(R (R Z6787 u4 4) u68 68),Z2142,Z2142⟩,⟨(R (R Z3259 u119 119) u125 125),Z7330,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨(R Z644 u9 9),Z5263,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u85 Z1503 85),Z6092,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2285 112),(R (R (R Z6879 u4 4) u68 68) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3493,(R Z7440 u119 119),Z3493,Z3493⟩⟩,⟨⟨Z923,Z5508,Z923,Z923⟩,⟨(R u96 Z1657 96),Z6349,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),Z7003,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3675,(R Z7547 u118 118),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4101,(R Z7736 u118 118),(R u1 Z195 1)⟩,⟨(R u32 Z1216 32),Z5748,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u37 Z1989 37),(R (R Z6713 u4 4) u68 68),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R Z3048 u121 121),Z7143,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4721,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1397,Z5926,Z1397,Z1397⟩,⟨(R u74 Z2180 74),(R (R Z6807 u4 4) u68 68),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3320,Z7360,Z3320,Z3320⟩⟩,⟨⟨(R u74 Z702 74),Z5309,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1546 96),Z6142,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2346 u101 101) u125 125),Z6899,(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,⟨Z3530,Z7458,Z3530,Z3530⟩⟩,⟨⟨(R Z983 u81 81),Z5576,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6413,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2671,Z7055,Z2671,Z2671⟩,⟨Z3761,Z7588,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z287,Z4249,(R Z7777 u118 118),Z287⟩,⟨(R Z1275 u9 9),Z5806,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2038 48),(R (R Z6733 u4 4) u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3103,Z7170,Z3103,Z3103⟩⟩,⟨⟨Z546,Z4900,Z546,Z546⟩,⟨Z1413,(R (R Z5992 u4 4) u68 68),Z1413,Z1413⟩,⟨Z2217,(R (R Z6836 u4 4) u68 68),Z2217,Z2217⟩,⟨Z3380,(R Z7387 u125 125),Z3380,Z3380⟩⟩,⟨⟨Z761,Z5370,Z761,Z761⟩,⟨(R u32 Z1579 32),Z6254,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2388 112),Z6940,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3575,(R Z7481 u118 118),Z3575,Z3575⟩⟩,⟨⟨Z1024,Z5652,Z1024,Z1024⟩,⟨(R (R Z1817 u97 97) u115 115),Z6496,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7075,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3816,(R Z7613 u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4417,(R Z7828 u119 119),(R Z326 u3 3)⟩,⟨(R Z1333 u10 10),Z5829,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2074 112),(R (R Z6768 u4 4) u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3184,Z7310,Z3184,Z3184⟩⟩,⟨⟨(R u74 Z594 74),Z5147,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1451 96),Z6030,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),(R (R Z6854 u4 4) u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3437,(R Z7407 u119 119),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5417,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1633 32),Z6298,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2433 112),(R Z6967 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3641,Z7512,Z3641,Z3641⟩⟩,⟨⟨Z1114,Z5696,Z1114,Z1114⟩,⟨(R Z1867 u68 68),Z6564,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2888 u118 118) u119 119),Z7096,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3852,(R Z7632 u125 125),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3881,(R Z7717 u125 125),(R u65 Z67 65)⟩,⟨(R u85 Z1185 85),Z5731,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u37 Z1934 37),Z6668,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z3005,Z7130,Z3005,Z3005⟩⟩,⟨⟨(R Z405 u68 68),Z4641,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1374,Z5862,Z1374,Z1374⟩,⟨Z2164,(R (R Z6791 u4 4) u68 68),Z2164,Z2164⟩,⟨Z3264,Z7346,Z3264,Z3264⟩⟩,⟨⟨Z660,Z5280,Z660,Z660⟩,⟨(R Z1515 u125 125),Z6108,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u37 Z2303 37),Z6885,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3501,Z7444,Z3501,Z3501⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5547,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1725,Z6362,Z1725,Z1725⟩,⟨(R u112 Z2485 112),Z7007,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3699,Z7555,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4169,(R Z7740 u125 125),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u96 Z1229 96),Z5765,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1996,(R (R Z6718 u4 4) u68 68),Z1996,Z1996⟩,⟨Z3052,Z7156,Z3052,Z3052⟩⟩,⟨⟨Z512,Z4808,Z512,Z512⟩,⟨Z1401,(R (R Z5956 u4 4) u68 68),Z1401,Z1401⟩,⟨Z2191,(R (R Z6812 u4 4) u68 68),Z2191,Z2191⟩,⟨Z3324,(R Z7366 u119 119),Z3324,Z3324⟩⟩,⟨⟨(R u74 Z715 74),Z5336,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1556 96),(R Z6156 u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),Z6921,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3540,(R Z7469 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5582,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1770,Z6423,Z1770,Z1770⟩,⟨(R (R Z2675 u114 114) u115 115),Z7061,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3765,(R Z7593 u119 119),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4333,(R Z7781 u125 125),(R Z294 u69 69)⟩,⟨Z1281,Z5811,Z1281,Z1281⟩,⟨(R u48 Z2045 48),(R (R Z6738 u4 4) u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3115,Z7294,Z3115,Z3115⟩⟩,⟨⟨Z556,Z5020,Z556,Z556⟩,⟨(R u32 Z1420 32),(R (R Z6004 u4 4) u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2226,(R (R Z6841 u4 4) u68 68),Z2226,Z2226⟩,⟨Z3392,(R Z7392 u119 119),Z3392,Z3392⟩⟩,⟨⟨Z765,Z5389,Z765,Z765⟩,⟨(R u96 Z1599 96),Z6268,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),Z6944,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3613,(R (R Z7485 u119 119) u125 125),Z3613,Z3613⟩⟩,⟨⟨Z1037,Z5669,Z1037,Z1037⟩,⟨Z1821,Z6508,Z1821,Z1821⟩,⟨Z2807,Z7079,Z2807,Z2807⟩,⟨Z3823,(R Z7617 u125 125),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z334,Z4505,(R Z7841 u125 125),Z334⟩,⟨Z1338,Z5833,Z1338,Z1338⟩,⟨Z2084,(R (R Z6773 u4 4) u68 68),Z2084,Z2084⟩,⟨(R (R Z3208 u118 118) u125 125),(R Z7315 u118 118),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z618,Z5171,Z618,Z618⟩,⟨(R u96 Z1458 96),Z6050,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),(R (R (R Z6865 u4 4) u68 68) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3447,Z7413,Z3447,Z3447⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5480,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1645 96),Z6316,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),Z6982,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3647,(R Z7521 u125 125),Z3647,Z3647⟩⟩,⟨⟨(R Z1119 u21 21),Z5702,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u37 Z1873 37),(R Z6582 u118 118),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2958,Z7101,Z2958,Z2958⟩,⟨Z3859,(R Z7692 u118 118),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3981,(R (R Z7723 u118 118) u119 119),(R u65 Z71 65)⟩,⟨(R Z1199 u119 119),Z5739,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1968,(R Z6684 u118 118),Z1968,Z1968⟩,⟨(R (R Z3020 u51 51) u57 57),Z7134,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4685,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1380,Z5866,Z1380,Z1380⟩,⟨(R u74 Z2169 74),(R (R Z6796 u4 4) u68 68),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7350,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5287,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1522 32),Z6118,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2314,Z6890,Z2314,Z2314⟩,⟨Z3508,(R Z7449 u119 119),Z3508,Z3508⟩⟩,⟨⟨(R Z958 u51 51),Z5557,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6392,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2645,(R Z7022 u118 118),Z2645,Z2645⟩,⟨Z3706,(R Z7562 u119 119),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z261,Z4201,(R Z7755 u119 119),Z261⟩,⟨(R u96 Z1238 96),Z5785,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z6724 u4 4) u68 68),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3078,Z7161,Z3078,Z3078⟩⟩,⟨⟨Z531,Z4848,Z531,Z531⟩,⟨Z1405,(R (R Z5969 u4 4) u68 68),Z1405,Z1405⟩,⟨Z2202,(R (R Z6816 u4 4) u68 68),Z2202,Z2202⟩,⟨Z3328,(R Z7378 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z736,Z5357,Z736,Z736⟩,⟨(R u96 Z1560 96),(R Z6168 u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),(R Z6927 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3557,(R Z7473 u125 125),Z3557,Z3557⟩⟩,⟨⟨Z993,Z5603,Z993,Z993⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6430 u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2680 u114 114),Z7065,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3773,Z7598,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4361,(R (R Z7790 u118 118) u125 125),(R Z298 u69 69)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5815,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2058 112),(R (R (R Z6743 u4 4) u68 68) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3128 u57 57),Z7300,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z560 u73 73),Z5052,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1430 32),(R (R (R Z6014 u4 4) u68 68) u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,(R (R Z6845 u4 4) u68 68),Z2230,Z2230⟩,⟨Z3397,(R Z7396 u125 125),Z3397,Z3397⟩⟩,⟨⟨Z772,Z5396,Z772,Z772⟩,⟨(R u96 Z1603 96),(R Z6278 u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),Z6949,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3617,Z7492,Z3617,Z3617⟩⟩,⟨⟨(R Z1041 u68 68),Z5681,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1846,(R Z6520 u119 119),Z1846,Z1846⟩,⟨(R (R Z2813 u51 51) u53 53),Z7084,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3828,(R (R Z7623 u118 118) u119 119),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4537,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1342,Z5843,Z1342,Z1342⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6777 u4 4) u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3223,(R Z7319 u125 125),Z3223,Z3223⟩⟩,⟨⟨Z632,Z5186,Z632,Z632⟩,⟨Z1479,Z6066,Z1479,Z1479⟩,⟨(R u48 Z2261 48),(R (R (R Z6869 u4 4) u68 68) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3455,Z7420,Z3455,Z3455⟩⟩,⟨⟨Z883,Z5489,Z883,Z883⟩,⟨(R u96 Z1649 96),(R Z6330 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R Z6987 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3656,Z7529,Z3656,Z3656⟩⟩,⟨⟨(R u85 Z1126 85),Z5706,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z6596,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7105,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3863,Z7698,Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34474 ok34474)
