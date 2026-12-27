import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s31737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 90673421238059478307602444) (lf 8855419034664868462636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465229) (lf 141303216980072) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 945846087204618276) (lf 2007157) (lf 2007157))) (node (node (lf 42333143932933) (lf 9150296712871999160344) (lf 42333143932933) (lf 42333143932933)) (node (lf 9002857885867424645268) (lf 9298239979323086733370) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415315) (lf 9224110701968642834440) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578857179) (lf 134148204068914) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 86321931657363) (lf 9371729701549977747484) (lf 86321931657363) (lf 86321931657363)) (node (lf 8523341883) (lf 141296371859464) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 909804095509250060) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 1126034055449444460) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 9371765731446508404766) (lf 6375858207) (lf 6375858207)) (node (lf 14027399367) (lf 141297177133076) (lf 14027399367) (lf 14027399367)) (node (lf 16040911047) (lf 8781559984283183562766) (lf 16040911047) (lf 16040911047)) (lf 3522881))) (node (node (node (lf 122887) (lf 6420169578360718196752) (lf 122887) (lf 122887)) (node (lf 16040468655) (lf 8043708253324154880046) (lf 16040468655) (lf 16040468655)) (node (lf 16174948497) (lf 1108019659557224564) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982617780) (lf 909817291662245924) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 918828892453732493) (lf 7600878297068635340824) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639157) (lf 9372026965513663807564) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 9002920909869565952008) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792886373586534460) (lf 9224281872839343685702) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691241497) (lf 9371783744745506291740) (lf 3691241497) (lf 3691241497)) (node (lf 9371806279240076607646) (lf 945844441829752844) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087583) (lf 9002920912068589207564) (lf 6376087583) (lf 6376087583)) (lf 3162391)) (node (node (lf 29140078338053) (lf 9150485867354883948574) (lf 29140078338053) (lf 29140078338053)) (node (lf 120410282221707) (lf 141298250907684) (lf 120410282221707) (lf 120410282221707)) (node (lf 137454927306954) (lf 738671706104954900) (lf 137454927306954) (lf 137454927306954)) (lf 3457357))) (node (node (node (lf 40133852274697) (lf 9371729694952907980816) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702673) (lf 8043618185729653817398) (lf 11879702673) (lf 11879702673)) (node (lf 1089990970819895442) (lf 9224002615577585745928) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 135805189939383) (lf 1125990074984235044) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 113811198697611) (lf 9150666008041444212760) (lf 113811198697611) (lf 113811198697611)) (node (lf 8254873651) (lf 9298276023513268551766) (lf 8254873651) (lf 8254873651)) (node (lf 6241869907) (lf 1125974681821478920) (lf 6241869907) (lf 6241869907)) (node (lf 140204578824383) (lf 111057923014730) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 972878685320454292) (lf 9371927859933582409756) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1515681) (lf 88520215904270) (lf 1515681) (lf 1515681)) (node (lf 778321) (lf 1125976880844734476) (lf 778321) (lf 778321)) (lf 3440925)) (node (node (lf 15503646895) (lf 9150566932148176764958) (lf 15503646895) (lf 15503646895)) (node (lf 14832738507) (lf 141303753916466) (lf 14832738507) (lf 14832738507)) (node (lf 1648379043718479918) (lf 1098959680723894292) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3473761))) (node (node (node (lf 110512261243017) (lf 7600761203478323494936) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987412517) (lf 8043699252721969889338) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368533) (lf 7453151213295266594824) (lf 14564368533) (lf 14564368533)) (node (lf 9445854497302812229816) (lf 1126008766681628722) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7674638256168252850316) (lf 8855148809891132719132) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094009373) (lf 141303753916449) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356811) (lf 666609717912698892) (lf 138003676356811) (lf 138003676356811)) (node (lf 3162371) (lf 1098993765584830546) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 7527046288075924013086) (lf 51131384569877) (lf 51131384569877)) (node (lf 1468220762355195910) (lf 1107974028549603342) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2105561) (lf 7748371179367729233934) (lf 2105561) (lf 2105561)) (lf 3506479)) (node (node (lf 12416524425) (lf 9372026945722454507560) (lf 12416524425) (lf 12416524425)) (node (lf 114912858267791) (lf 141300801011786) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762097385646) (lf 9076743921558627172372) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 103365905588388) (lf 9372026947921477763116) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436448785) (lf 137449758998632) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 1098968476816916516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95117487743115) (lf 8043537104443686584344) (lf 95117487743115) (lf 95117487743115)) (node (lf 7986470967) (lf 9372080998813587701818) (lf 7986470967) (lf 7986470967)) (node (lf 135804116164807) (lf 74773770420232) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372081034555501134010) (lf 134148204101682) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 117108525670547) (lf 6863008536317934354460) (lf 117108525670547) (lf 117108525670547)) (node (lf 8523341871) (lf 1157559253780561928) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 1071933684510507020) (lf 14832853197) (lf 14832853197)) (lf 3326221)) (node (node (lf 999903581619609742) (lf 7822257243650597011486) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14564270217) (lf 1157559254585868308) (lf 14564270217) (lf 14564270217)) (node (lf 1892551) (lf 9076743918260092289038) (lf 1892551) (lf 1892551)) (lf 3293511))) (node (node (node (lf 1122439) (lf 9371648630159615164432) (lf 1122439) (lf 1122439)) (node (lf 1071961176731410574) (lf 9150666020136072118318) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1522266157846528083) (lf 1126035157578367094) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440148023) (lf 9076707901557701165092) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 43433863553039) (lf 7527109335172172431384) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622761) (lf 9298140911126400680014) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 945830695786921992) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345000124) (lf 9224317901636362715206) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5838725127) (lf 9298077833243826683932) (lf 5838725127) (lf 5838725127)) (node (lf 1056829) (lf 88520082161676) (lf 1056829) (lf 1056829)) (node (lf 8523603999) (lf 945832894810177548) (lf 8523603999) (lf 8523603999)) (lf 3293463)) (node (node (lf 99517413531813) (lf 8043699237328807100446) (lf 99517413531813) (lf 99517413531813)) (node (lf 1053962173398221003) (lf 1107975679092113444) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68727060930637) (lf 738671709728833556) (lf 68727060930637) (lf 68727060930637)) (lf 3227987))) (node (node (node (lf 79791760533807327459983364) (lf 7600959357463881646096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16174686381) (lf 9371846809433940754486) (lf 16174686381) (lf 16174686381)) (node (lf 12544200349672429731860) (lf 7305550239107557474312) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9150697582724241866934) (lf 1125990074984267812) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842271574581174410) (lf 6198817663272125448220) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 137451705696443) (lf 9372026973210245202010) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087627) (lf 9224470989938833129480) (lf 6376087627) (lf 6376087627)) (node (lf 9445881521099733975230) (lf 1126010965705162826) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6107160605) (lf 6641584558137745408030) (lf 6107160605) (lf 6107160605)) (node (lf 2105505) (lf 909815644944941070) (lf 2105505) (lf 2105505)) (node (lf 729121) (lf 6051198666989325418510) (lf 729121) (lf 729121)) (lf 3457321)) (node (node (lf 126456052433064) (lf 9372026940224896368670) (lf 126456052433064) (lf 126456052433064)) (node (lf 990906280989769868) (lf 945864784204152902) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203907735727) (lf 7748524305053594992660) (lf 140203907735727) (lf 140203907735727)) (lf 3211631))) (node (node (node (lf 900812294652502150) (lf 6346391613663047041048) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 93089501971846011145191444) (lf 8043708259921224646714) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406036) (lf 9002677715489687502856) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69827377979483) (lf 1071967769371164722) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14094074003) (lf 6862945485923151052828) (lf 14094074003) (lf 14094074003)) (node (lf 12685107373) (lf 1157502079175065608) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967399051474) (lf 9224038646573628030988) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3260675) (lf 9224480037820018114642) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489035404) (lf 7379481342685233922078) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 113812943986823) (lf 738678859507204116) (lf 113812943986823) (lf 113812943986823)) (node (lf 9445732885817342951584) (lf 9002749776382260445198) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3227955)) (node (node (lf 163831125229612) (lf 8855220876281263800364) (lf 163831125229612) (lf 163831125229612)) (node (lf 131406606491851) (lf 1157555959674814538) (lf 131406606491851) (lf 131406606491851)) (node (lf 111225898279995991730552880) (lf 1098959680724336660) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3449251)))) (node (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580074636) (lf 7600896323561772761134) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448525) (lf 135250735710316) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 7748524313849688014884) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 112711552835723) (lf 6862972505321892069400) (lf 112711552835723) (lf 112711552835723)) (node (lf 1515577) (lf 9150548940839411433544) (lf 1515577) (lf 1515577)) (node (lf 1108007568621101266) (lf 1107960283043086344) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9372076526007534436538) (lf 1108016358136594482) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 117110136316053) (lf 7379535384781250838556) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325087) (lf 725160913262510092) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 7453376395475658784780) (lf 14832803997) (lf 14832803997)) (lf 3408145)) (node (node (lf 270365) (lf 9150422816960100646942) (lf 270365) (lf 270365)) (node (lf 1486237360290627659) (lf 1157562553120800788) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8121032745) (lf 1107963581578412046) (lf 8121032745) (lf 8121032745)) (lf 3490121))) (node (node (node (lf 1630343) (lf 7526983229984559317008) (lf 1630343) (lf 1630343)) (node (lf 3288703017) (lf 9372062977818008420398) (lf 3288703017) (lf 3288703017)) (node (lf 120410953392339) (lf 6051162634893771505672) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672215) (lf 8781596025174830497828) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9961593105863934074886) (lf 8043699234030272217112) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 16711622825) (lf 9372026966613175435342) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 9224317867551502254088) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634747998) (lf 1126008766681907270) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1252047979033067526) (lf 8043735265026314502172) (lf 1252047979033067526) (lf 1252047979033067526)) (node (lf 1564849) (lf 1157559254048997388) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 9224317869750525509644) (lf 14967070879) (lf 14967070879)) (lf 3473689)) (node (node (lf 12081004709) (lf 7896134291938117009438) (lf 12081004709) (lf 12081004709)) (node (lf 1053962173398212746) (lf 141300800766002) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8389500973) (lf 9076536755975767752724) (lf 8389500973) (lf 8389500973)) (lf 3391829))) (node (node (node (lf 92918464454791) (lf 9150666003643397701648) (lf 92918464454791) (lf 92918464454791)) (node (lf 32439284441139) (lf 9371900852629469298742) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368595) (lf 639585921125171208) (lf 14564368595) (lf 14564368595)) (node (lf 113643749955258445950943288) (lf 9224480012531250675748) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9346855575561) (lf 6715326497336932417564) (lf 9346855575561) (lf 9346855575561)) (node (lf 16778772667) (lf 9372063014101892137072) (lf 16778772667) (lf 16778772667)) (node (lf 8255135827) (lf 639588120148426764) (lf 8255135827) (lf 8255135827)) (node (lf 1056895) (lf 1126010965705195594) (lf 1056895) (lf 1056895))) (node (node (lf 155037179559964) (lf 7527028273677414498334) (lf 155037179559964) (lf 155037179559964)) (node (lf 1671368) (lf 88520216346638) (lf 1671368) (lf 1671368)) (node (lf 1827025) (lf 7748299121773691174926) (lf 1827025) (lf 1827025)) (lf 3260715)) (node (node (lf 1384489) (lf 7379535391378320605224) (lf 1384489) (lf 1384489)) (node (lf 61028197556239) (lf 141300532609094) (lf 61028197556239) (lf 61028197556239)) (node (lf 131407411798191) (lf 909808495569223700) (lf 131407411798191) (lf 131407411798191)) (lf 3342703))) (node (node (node (lf 111060205011083) (lf 6862900447727854010392) (lf 111060205011083) (lf 111060205011083)) (node (lf 101716973625493) (lf 8043735281518988918842) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470535) (lf 7305649318299359805448) (lf 52232641470535) (lf 52232641470535)) (node (lf 1702429936701104186) (lf 115455700910130) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 29138736029701) (lf 7527046286976412385308) (lf 29138736029701) (lf 29138736029701)) (node (lf 16980091061) (lf 1157506477221642248) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 7748371178268217606156) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 137447141638248) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 6862999530218191224862) (lf 1302559) (lf 1302559)) (node (lf 963883583378350214) (lf 81372517908500) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16242262246) (lf 945833992576712718) (lf 16242262246) (lf 16242262246)) (lf 3391797)) (node (node (lf 1417261) (lf 8043618180232095678508) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 141301337915474) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731607728) (lf 1098959680724369428) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3187075)))) (node (node (node (node (lf 1105927) (lf 5829855753602429288464) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 9371783754641110941742) (lf 7449600047) (lf 7449600047)) (node (lf 16174948557) (lf 1157559260625666158) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982863572) (lf 9002902910864219226148) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 774704907479523466) (lf 9371729699350954491928) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639541) (lf 8855419052257054507084) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 7748542312855034740744) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 909835983359918150) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 954862087250813074) (lf 8043618171436002656284) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 17114325175) (lf 1157515273583230988) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 9224263826554996965388) (lf 1826911) (lf 1826911)) (lf 3522833)) (node (node (lf 1319069) (lf 7600959365160463040542) (lf 1319069) (lf 1319069)) (node (lf 120410416455883) (lf 909817295487451172) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 1107963581578444814) (lf 66527500509225) (lf 66527500509225)) (lf 3260747))) (node (node (node (lf 22541129293829) (lf 7600833256674315042832) (lf 22541129293829) (lf 22541129293829)) (node (lf 7583703081) (lf 8043618184630142189620) (lf 7583703081) (lf 7583703081)) (node (lf 120410953375891) (lf 630578721601978376) (lf 120410953375891) (lf 120410953375891)) (node (lf 135805995245751) (lf 90167202086948) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 113809185431687) (lf 9371873814539030609944) (lf 113809185431687) (lf 113809185431687)) (node (lf 499771) (lf 9372081013107238862932) (lf 499771) (lf 499771)) (node (lf 16711885001) (lf 1125974681821446152) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711701987074490430) (lf 945866979402203210) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 5972893705) (lf 9371909845535072895004) (lf 5972893705) (lf 5972893705)) (node (lf 1548465) (lf 725160913396727822) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 1107962482066784268) (lf 17114587343) (lf 17114587343)) (lf 3277083)) (node (node (lf 12282306695) (lf 8043735266125826129950) (lf 12282306695) (lf 12282306695)) (node (lf 59928551710733) (lf 141303216980018) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574799) (lf 945837291111596052) (lf 69826572574799) (lf 69826572574799)) (lf 3318163))) (node (node (node (lf 110512261111943) (lf 5829873772398985314328) (lf 110512261111943) (lf 110512261111943)) (node (lf 168229171806259) (lf 9372026953419035902006) (lf 168229171806259) (lf 168229171806259)) (node (lf 16443416787) (lf 9224011622776840503304) (lf 16443416787) (lf 16443416787)) (node (lf 136905775554777) (lf 108858899480626) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 82209907429036952849072136) (lf 7600770212876601507868) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107771) (lf 88520619204628) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 7305577262904345001996) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105599) (lf 1071972167417921618) (lf 2105599) (lf 2105599))) (node (node (lf 1946329101) (lf 9150341752166807830558) (lf 1946329101) (lf 1946329101)) (node (lf 47834057990151) (lf 1071945231530573838) (lf 47834057990151) (lf 47834057990151)) (node (lf 1810641) (lf 9002677718788222386190) (lf 1810641) (lf 1810641)) (lf 3440941)) (node (node (lf 11879653541) (lf 9371783751342576058408) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929432590) (lf 1157559257941311558) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762366017742) (lf 9224281845351552991252) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3482023))) (node (node (node (lf 42332338626565) (lf 7822131139562495524888) (lf 42332338626565) (lf 42332338626565)) (node (lf 134702322458773) (lf 9150566947541339553850) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667603) (lf 738665112927502344) (lf 7986667603) (lf 7986667603)) (node (lf 140204713140443) (lf 1108000964973576242) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 46732801187861) (lf 6862972507520915324956) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 909815644542287880) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 9002749775282748817420) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 1126034055449444456) (lf 3482023) (lf 3482023))) (node (node (lf 4228112399) (lf 6863008537417445982238) (lf 4228112399) (lf 4228112399)) (node (lf 1646665) (lf 909815645347594260) (lf 1646665) (lf 1646665)) (node (lf 958573) (lf 891790798524825614) (lf 958573) (lf 958573)) (lf 3408193)) (node (node (lf 7315234853) (lf 9371864818334892130348) (lf 7315234853) (lf 7315234853)) (node (lf 8781587041621250719886) (lf 1157560358258262098) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16443662547) (lf 9224470996535902896148) (lf 16443662547) (lf 16443662547)) (lf 3309947))))) (node (node (node (node (node (lf 17314136068) (lf 3441021) (lf 17314136068) (lf 17314136068)) (node (lf 97318390243469) (lf 9298140892434703007788) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965263) (lf 141303619682408) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 90166933209124) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 42334217805837) (lf 9297870665461944008728) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 9372026955618059157562) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 891787497708077064) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578791643) (lf 135247849914418) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 99516071190675) (lf 6862999529118679597084) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228309023) (lf 1071945231127920648) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 945832893065084940) (lf 6241755165) (lf 6241755165)) (lf 3211529)) (node (node (lf 104464343359630) (lf 7379535385880762466334) (lf 104464343359630) (lf 104464343359630)) (node (lf 14564270279) (lf 88520619032596) (lf 14564270279) (lf 14564270279)) (node (lf 1958119) (lf 945833994053369870) (lf 1958119) (lf 1958119)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 6862891436130552741904) (lf 4764852231) (lf 4764852231)) (node (lf 12819226767) (lf 8855364992568851546158) (lf 12819226767) (lf 12819226767)) (node (lf 1728595) (lf 1157560360539963508) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 909817291930681380) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 7896026202248525037592) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 9298276018015710412876) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 9076707886164538376200) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245789) (lf 945864780378947654) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838725145) (lf 8043681221830785957916) (lf 5838725145) (lf 5838725145)) (node (lf 516153) (lf 1157540562351046668) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 9076707888363561631756) (lf 8523604055) (lf 8523604055)) (lf 3211543)) (node (node (lf 3557138469) (lf 9298059819944828796958) (lf 3557138469) (lf 3557138469)) (node (lf 129206375243915) (lf 1071946882073083940) (lf 129206375243915) (lf 129206375243915)) (node (lf 8389533805) (lf 7305649324896429572116) (lf 8389533805) (lf 8389533805)) (lf 3490125))) (node (node (node (lf 40134926016521) (lf 7896026197850478526480) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686383) (lf 8855274924974350483510) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970954113170) (lf 5460875831733246869512) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9372063017957968363734) (lf 1071946878650515492) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 6420178585566483398790) (lf 9372026936926361485336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8254873651) (lf 9372081014206750490710) (lf 8254873651) (lf 8254873651)) (node (lf 6241869899) (lf 9003083039456151584776) (lf 6241869899) (lf 6241869899)) (node (lf 140204310388927) (lf 1071967769371410506) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 972878685320454280) (lf 9372026939125384740892) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105529) (lf 141296774037518) (lf 2105529) (lf 2105529)) (node (lf 761945) (lf 9003083041655174840332) (lf 761945) (lf 761945)) (lf 3473693)) (node (node (lf 15503581319) (lf 9298140884738121613342) (lf 15503581319) (lf 15503581319)) (node (lf 13758980237) (lf 141304022384690) (lf 13758980237) (lf 13758980237)) (node (lf 1648386740299874350) (lf 1107966880112853012) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3490145))) (node (node (node (lf 756688309946753158) (lf 7895909108658213191704) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 64324987412501) (lf 8855355991966666555450) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443482325) (lf 7748299118475156291592) (lf 16443482325) (lf 16443482325)) (node (lf 1153058410315055288) (lf 945866977925742642) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7674638256168252850312) (lf 9150296715071022415900) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107757) (lf 141304022384673) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 8781316788803793485836) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195139) (lf 9003083080138081812562) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 7895981169550786134046) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468220762757849094) (lf 1157560353694859278) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1777825) (lf 738668411193950222) (lf 1777825) (lf 1777825)) (lf 3522863)) (node (node (lf 101716168319113) (lf 9372080988917983051816) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609439695047) (lf 111061479817290) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372022478413690945710) (lf 9224317874148572020756) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3309943)))) (node (node (node (node (lf 9799024774) (lf 3359103) (lf 9799024774) (lf 9799024774)) (node (lf 96768634421388) (lf 9298276000423524368428) (lf 96768634421388) (lf 96768634421388)) (node (lf 7583965257) (lf 141304022384744) (lf 7583965257) (lf 7583965257)) (node (lf 139104664576213) (lf 1107975676205875236) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 112709673787531) (lf 9297915701458217795608) (lf 112709673787531) (lf 112709673787531)) (node (lf 16577405111) (lf 9371864833728054919240) (lf 16577405111) (lf 16577405111)) (node (lf 135804653068487) (lf 74774038855688) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034555501002938) (lf 135247849947186) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 117110136283283) (lf 7896026204447548293148) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341855) (lf 1107974028146950152) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 1098955282677383180) (lf 14832853149) (lf 14832853149)) (lf 3211535)) (node (node (lf 999903581619609742) (lf 7896044219945569435678) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 972891882211819656) (lf 1107974028952256532) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121098345) (lf 78072574181390) (lf 8121098345) (lf 8121098345)) (lf 3342663))) (node (node (node (lf 13355786375) (lf 6346391609265000529936) (lf 13355786375) (lf 13355786375)) (node (lf 1450033) (lf 9298239972726016966702) (lf 1450033) (lf 1450033)) (node (lf 185823237144659) (lf 1157562559697469558) (lf 185823237144659) (lf 185823237144659)) (node (lf 69826975031351) (lf 9224281854147646013476) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 43433863667727) (lf 7600896311467144855576) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622745) (lf 9371927887421373104206) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 8781596009781667708936) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606779068) (lf 108858899759174) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5838921759) (lf 9371864809538799108124) (lf 5838921759) (lf 5838921759)) (node (lf 96718788214909369626001440) (lf 141296640294924) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 8781596011980690964492) (lf 14967070935) (lf 14967070935)) (lf 3326231)) (node (node (lf 98967590600869) (lf 8855355976573503766558) (lf 98967590600869) (lf 98967590600869)) (node (lf 981897982156300426) (lf 1125990077601628196) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68727060930605) (lf 738671709997269012) (lf 68727060930605) (lf 68727060930605)) (lf 3277139))) (node (node (node (lf 79791760605864921497911300) (lf 7600977371862391160848) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879653521) (lf 9371864823832450269238) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632852) (lf 7453124191697502322696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372063017957162926262) (lf 9224443983734231646244) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7600842271574581174406) (lf 6346391615862070296604) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 137451705696443) (lf 9298276025712291807322) (lf 137451705696443) (lf 137451705696443)) (node (lf 8255168603) (lf 5460875833932270125068) (lf 8255168603) (lf 8255168603)) (node (lf 9445881521099197104318) (lf 1071967769371443274) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6107389981) (lf 6715371534432717832222) (lf 6107389981) (lf 6107389981)) (node (lf 9445588753034933305504) (lf 1157536164438687758) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 666610813532012558) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522857)) (node (node (lf 126455515512966) (lf 9298275992726942973982) (lf 126455515512966) (lf 126455515512966)) (node (lf 1695823) (lf 108862456528966) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 891794097059708948) (lf 132507191861423) (lf 132507191861423)) (lf 3244399))) (node (node (node (lf 9597722763) (lf 6420178589958019465240) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 8855364999165921312826) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 9076464691784659927048) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 1098989367538040882) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1220629) (lf 7600815248872875294748) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 725157614459142152) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967399051466) (lf 738667308058443788) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3285391) (lf 130849266565224) (lf 3285391) (lf 3285391))) (node (node (lf 990895282853224596) (lf 7600842271570151194654) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 127008023060679) (lf 738671711406555156) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925351) (lf 9224110705267177717774) (lf 1925351) (lf 1925351)) (lf 3277107)) (node (node (lf 19998818348) (lf 9371729710346070769708) (lf 19998818348) (lf 19998818348)) (node (lf 122609439694991) (lf 1098989370558283850) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279994892218925104) (lf 1107966880113295380) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3473785)))) (node (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 8043618181331607306286) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 141303753916524) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 891802893152731172) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 95118293082253) (lf 7379481339386699038744) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655861) (lf 9372026963314640552008) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270019068102) (lf 1125974681821003784) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2072701) (lf 1126030756914511922) (lf 2072701) (lf 2072701))) (node (node (lf 117110136348821) (lf 7600896313666168111132) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325179) (lf 666609719321985036) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 7748524300655548481548) (lf 16980353229) (lf 16980353229)) (lf 3440913)) (node (node (lf 270361) (lf 9297996769550045495326) (lf 270361) (lf 270361)) (node (lf 181424653697099) (lf 90170758414372) (lf 181424653697099) (lf 181424653697099)) (node (lf 66528037642313) (lf 1125977980356329486) (lf 66528037642313) (lf 66528037642313)) (lf 3539273))) (node (node (node (lf 1122313) (lf 7895918111459421437968) (lf 1122313) (lf 1122313)) (node (lf 3288702993) (lf 9372080992216517935150) (lf 3288702993) (lf 3288702993)) (node (lf 118211795902611) (lf 630578717978099720) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204444672183) (lf 9002956954059747770404) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9961593105864873598982) (lf 9371864807339775852568) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16711622809) (lf 9372062995410194464846) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 74774039298056) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634747966) (lf 1071965570348187718) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1252047979033116678) (lf 8043744272225569259548) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 1564833) (lf 1107974028415385612) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 76973062553612) (lf 14967038159) (lf 14967038159)) (lf 3490073)) (node (node (lf 12282355881) (lf 8043708244528061857822) (lf 12282355881) (lf 12282355881)) (node (lf 1679437) (lf 10805379122) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 9224110708565712601108) (lf 7315497005) (lf 7315497005)) (lf 3424597))) (node (node (node (lf 110510650499207) (lf 9372026932528314974224) (lf 110510650499207) (lf 110510650499207)) (node (lf 1378133375436881971) (lf 9150548930943806783542) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134704738771155) (lf 8781289765007005958152) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950812216) (lf 909835981346619442) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 26939175854089) (lf 6862900449926877265948) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124085) (lf 9372081028500401651824) (lf 4094124085) (lf 4094124085)) (node (lf 8255135819) (lf 9224011624975863758860) (lf 8255135819) (lf 8255135819)) (node (lf 1056893) (lf 9224444004624952574026) (lf 1056893) (lf 1056893))) (node (node (lf 155037179789340) (lf 7600815249972386922526) (lf 155037179789340) (lf 155037179789340)) (node (lf 1736904) (lf 141296774479886) (lf 1736904) (lf 1736904)) (node (lf 2105567) (lf 666610817155891214) (lf 2105567) (lf 2105567)) (lf 3309867)) (node (node (lf 57727112224777) (lf 7600896320263237877800) (lf 57727112224777) (lf 57727112224777)) (node (lf 61029271330887) (lf 1071965573770756166) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203773452495) (lf 909808495837659156) (lf 140203773452495) (lf 140203773452495)) (lf 3408241))) (node (node (node (lf 1155085) (lf 7379409281792660979736) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 8043744288718243676218) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376054867) (lf 7453223270889304653832) (lf 6376054867) (lf 6376054867)) (node (lf 1702428837122097210) (lf 115455969345586) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 46730922074117) (lf 8043555121041219354652) (lf 46730922074117) (lf 46730922074117)) (node (lf 12684992669) (lf 738678858701897736) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 738667311682322444) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 1099009158747635816) (lf 3350935) (lf 3350935))) (node (node (lf 253967) (lf 7379508364282998194206) (lf 253967) (lf 253967)) (node (lf 1035941177416278150) (lf 141297176690708) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 893033) (lf 78072305303566) (lf 893033) (lf 893033)) (lf 3424565)) (node (node (lf 3288703013) (lf 8855274919476792344620) (lf 3288703013) (lf 3288703013)) (node (lf 131405532684431) (lf 1157555960211685458) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663295664) (lf 1125981278891245588) (lf 140753663295664) (lf 140753663295664)) (lf 3219847)))) (node (node (node (node (lf 1006706695) (lf 6715299469142098378768) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 7600959373956556062766) (lf 7449468943) (lf 7449468943)) (node (lf 14027432081) (lf 1157560360137310318) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982863540) (lf 9076689887159191650340) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 918820095555379338) (lf 6715425574329711493144) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825541145) (lf 9298140910026889052236) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 909801898499457032) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419772) (lf 909835983628353606) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 954862087519248530) (lf 8855274910680699322396) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226783) (lf 88520081686540) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 7748542315054057996300) (lf 6376087639) (lf 6376087639)) (lf 3178773)) (node (node (lf 1319065) (lf 7822320294045380313118) (lf 1319065) (lf 1319065)) (node (lf 129206509478091) (lf 90170758856740) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846282987) (lf 1125977980356362254) (lf 16846282987) (lf 16846282987)) (lf 3293515))) (node (node (node (lf 40133315338245) (lf 9371720687753653223440) (lf 40133315338245) (lf 40133315338245)) (node (lf 7583703057) (lf 9371864822732938641460) (lf 7583703057) (lf 7583703057)) (node (lf 1089990970954121427) (lf 8781280757807751200776) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204310323415) (lf 1071946878650482724) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 96217938927759) (lf 8043744270026546003992) (lf 96217938927759) (lf 96217938927759)) (node (lf 8254890043) (lf 9150566962934502342742) (lf 8254890043) (lf 8254890043)) (node (lf 14564270233) (lf 1071931485487726600) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889967) (lf 945866979670638666) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 84628054252200188107194376) (lf 8855419025868775440412) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548449) (lf 1157506477624295438) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 1125976880844701708) (lf 14966972575) (lf 14966972575)) (lf 3293467)) (node (node (lf 15503646889) (lf 8043744273325080887326) (lf 15503646889) (lf 15503646889)) (node (lf 12249052440094493458444) (lf 134151224066098) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574767) (lf 81370840186900) (lf 69826572574767) (lf 69826572574767)) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 6420169582758764707864) (lf 92919001391241) (lf 92919001391241)) (node (lf 1482805) (lf 9298276005921082507318) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 6051198663690790535176) (lf 14295916693) (lf 14295916693)) (node (lf 136905641107641) (lf 1071965570347876402) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 82209907429036952849055752) (lf 7822131141761518780444) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074925) (lf 17247830049) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139083) (lf 7453151215494289850380) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105597) (lf 1098993765584797778) (lf 2105597) (lf 2105597))) (node (node (lf 4093878293) (lf 9297915704756752678942) (lf 4093878293) (lf 4093878293)) (node (lf 1468220762757857351) (lf 1157555955648282638) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105565) (lf 738668407570071566) (lf 2105565) (lf 2105565)) (lf 3457325)) (node (node (lf 12416524453) (lf 9298059825442386935848) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300615) (lf 1107994370789785670) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762366017710) (lf 945837292588253204) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3506545))) (node (node (node (lf 24740957921293) (lf 7895918115857467949080) (lf 24740957921293) (lf 24740957921293)) (node (lf 846777897163456660) (lf 9298140900131284402234) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 7986733143) (lf 8781388844198808289288) (lf 7986733143) (lf 7986733143)) (node (lf 139105067229371) (lf 1126015363751493682) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 46732801122309) (lf 7527055294175667142684) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228341815) (lf 945844441561317384) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 9076536751577721241612) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 1126035154961088616) (lf 3514795) (lf 3514795))) (node (node (lf 6375596047) (lf 7600878300367170224158) (lf 6375596047) (lf 6375596047)) (node (lf 57729259986953) (lf 909808497246945300) (lf 57729259986953) (lf 57729259986953)) (node (lf 892965) (lf 891790798793261070) (lf 892965) (lf 892965)) (lf 3440961)) (node (node (lf 7315365933) (lf 8855364991469339918380) (lf 7315365933) (lf 7315365933)) (node (lf 8781650092566125297806) (lf 1157562557281550418) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846348531) (lf 9224480003735157653524) (lf 16846348531) (lf 16846348531)) (lf 3342715))))) (node (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 9371927868729675431980) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465169) (lf 135250735710312) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 90167201644580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887797121270329483268) (lf 9371657641756916432920) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7986421815) (lf 9298276008120105762874) (lf 7986421815) (lf 7986421815)) (node (lf 122609976631495) (lf 909801896485994504) (lf 122609976631495) (lf 122609976631495)) (node (lf 138004481663163) (lf 137447141605426) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 117108257235091) (lf 8043591149838238384156) (lf 117108257235091) (lf 117108257235091)) (node (lf 8523341879) (lf 1157555955245629448) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 76972793675788) (lf 8389369885) (lf 8389369885)) (lf 3326217)) (node (node (lf 122056529404046) (lf 7527109338470707314718) (lf 122056529404046) (lf 122056529404046)) (node (lf 13490512009) (lf 141297177165844) (lf 13490512009) (lf 13490512009)) (node (lf 16577781959) (lf 945833994321805326) (lf 16577781959) (lf 16577781959)) (lf 3211591))) (node (node (node (lf 581639) (lf 7600761199080276983824) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 9150512897748741242926) (lf 16040583343) (lf 16040583343)) (node (lf 50033618231379) (lf 1126034058066739316) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511255) (lf 8781559996377811468324) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 25840603766799) (lf 9371765728147973521432) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639129) (lf 9372062994310682837068) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 9224281838754483224584) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245757) (lf 945864780647383110) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838921753) (lf 8043699236229295472668) (lf 5838921753) (lf 5838921753)) (node (lf 516145) (lf 88520082128908) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 9224281840953506480140) (lf 6376054815) (lf 6376054815)) (lf 3227927)) (node (node (lf 3020201989) (lf 7600977379558972555294) (lf 3020201989) (lf 3020201989)) (node (lf 129207314800843) (lf 1098968479837356068) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194637) (lf 7453223277486374420500) (lf 7584194637) (lf 7584194637)) (lf 3359055))) (node (node (node (lf 40134926082057) (lf 9371765723749927010320) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686313) (lf 9297996782744185028662) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 6051171642093026263048) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363702) (lf 1098968476817391652) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7600770206283894702214) (lf 9298275989428408090648) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1007675) (lf 9150666044325327929434) (lf 1007675) (lf 1007675)) (node (lf 8255152219) (lf 9076870015751124008968) (lf 8255152219) (lf 8255152219)) (node (lf 140204310257855) (lf 1098989367538286666) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7969822190145161560200) (lf 9372080982320913285148) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1450145) (lf 891801246435426318) (lf 1450145) (lf 1450145)) (node (lf 1056861) (lf 9224470992137856385036) (lf 1056861) (lf 1056861)) (lf 3490077)) (node (node (lf 15503646855) (lf 9371927861033094037534) (lf 15503646855) (lf 15503646855)) (node (lf 14027432077) (lf 909835987185123398) (lf 14027432077) (lf 14027432077)) (node (lf 140203907735783) (lf 1125981278890770452) (lf 140203907735783) (lf 140203907735783)) (lf 3514795))) (node (node (node (lf 900803498022609030) (lf 8043483061248158040088) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 64325524299813) (lf 9298077849736501100602) (lf 64325524299813) (lf 64325524299813)) (node (lf 14832803989) (lf 666607518621007880) (lf 14832803989) (lf 14832803989)) (node (lf 1153058410180837560) (lf 111057654333490) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7674638256168252833928) (lf 9297870667660967264284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107741) (lf 137449759055994) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 9002677717688710758412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 9076870056433054236754) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 8043555122140730982430) (lf 121506572181645) (lf 121506572181645)) (node (lf 118211393167559) (lf 1157562552718147598) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 738668411462385678) (lf 2105553) (lf 2105553)) (lf 3162419)) (node (node (lf 828759099802157192) (lf 7527055302971760164908) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 131405532717255) (lf 141300801044554) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 81371109064724) (lf 62129856946281) (lf 62129856946281)) (lf 3408249)))) (node (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 103365905588364) (lf 9372080991117006307372) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436416017) (lf 141303216980076) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576181) (lf 1125990074983792676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95118293049483) (lf 6641611576436974796824) (lf 95118293049483) (lf 95118293049483)) (node (lf 16577454263) (lf 8855365006862502707272) (lf 16577454263) (lf 16577454263)) (node (lf 9076798002144061571270) (lf 1071931485487251464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372081034554964132026) (lf 137447141638194) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 99516339658901) (lf 8043600157037493141532) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819325111) (lf 725157614727577612) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 1107962482066341900) (lf 14832804045) (lf 14832804045)) (lf 3244303)) (node (node (lf 1318945) (lf 8043618172535514284062) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 1157560354097512468) (lf 1663051) (lf 1663051)) (node (lf 7584161865) (lf 1071934784022577166) (lf 7584161865) (lf 7584161865)) (lf 3424585))) (node (node (node (lf 1171591) (lf 6862900443329807499280) (lf 1171591) (lf 1171591)) (node (lf 3288719405) (lf 9372026949020989390894) (lf 3288719405) (lf 3288719405)) (node (lf 185823505580115) (lf 5239505895649074839560) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684412239320891446) (lf 945846088681275428) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 9961448981879765196806) (lf 8043618169236979400728) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16711622837) (lf 9150666037728258162766) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 9002956938666584981512) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609204125884) (lf 1071965570348154950) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1252030385236410374) (lf 8043708243428550230044) (lf 1252030385236410374) (lf 1252030385236410374)) (node (lf 1564861) (lf 1071945231396356108) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 9002956940865608237068) (lf 14967070927) (lf 14967070927)) (lf 3408153)) (node (node (lf 11544101029) (lf 9298077834343338311710) (lf 11544101029) (lf 11544101029)) (node (lf 1053955576194228362) (lf 108862456250418) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 62129722466349) (lf 8781388850795878055956) (lf 62129722466349) (lf 62129722466349)) (lf 3293523))) (node (node (node (lf 79791760605869319544422404) (lf 9371864802941729341456) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16174686377) (lf 7896134305132256542774) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262509879316) (lf 7748272096877392019464) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9372058511608756486326) (lf 9076897052742051069988) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7600842271574514024582) (lf 6420178592157042720796) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 137451705696443) (lf 9372081016405773746266) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072694859) (lf 6051171644292049518604) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881518900173848766) (lf 1098989367538319434) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6107389983) (lf 6862945487022662680606) (lf 6107389983) (lf 6107389983)) (node (lf 14295867593) (lf 945844441963970574) (lf 14295867593) (lf 14295867593)) (node (lf 1827037) (lf 7305577264003856629774) (lf 1827037) (lf 1827037)) (lf 3195179)) (node (node (lf 126456052383878) (lf 9372080983420424912926) (lf 126456052383878) (lf 126456052383878)) (node (lf 61028197556295) (lf 141300532576326) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773485263) (lf 891794097328144404) (lf 140203773485263) (lf 140203773485263)) (lf 3285391))) (node (node (node (lf 13624254603) (lf 6641539518842936737816) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025196665124454420) (lf 9298086856935755857978) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973401683) (lf 9224038644374604775432) (lf 5973401683) (lf 5973401683)) (node (lf 68727731871803) (lf 1107996566926999602) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 29139004497941) (lf 8043537106642709839900) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058221) (lf 1157503178686709768) (lf 12685058221) (lf 12685058221)) (node (lf 1126020867820241098) (lf 7305649320498383061004) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293443) (lf 134148204101736) (lf 3293443) (lf 3293443))) (node (node (lf 990895282853224588) (lf 8043564129339985739806) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 118210990497927) (lf 1157515274120101908) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 891790796242960398) (lf 1990887) (lf 1990887)) (lf 3309875)) (node (node (lf 19998916652) (lf 9371765739143089799212) (lf 19998916652) (lf 19998916652)) (node (lf 131405532717199) (lf 1107996569813041226) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541456) (lf 1125981278891212820) (lf 140753663541456) (lf 140753663541456)) (lf 3506553)))) (node (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 3288719375) (lf 8855274920576303972398) (lf 3288719375) (lf 3288719375)) (node (lf 16174948559) (lf 137449758998636) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 891802893421166628) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112711552868493) (lf 7600842268271616311320) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655833) (lf 9372081006510169096264) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568621101254) (lf 7453376393276635529224) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732084845) (lf 1126035154961088562) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 810733705035423890) (lf 7822257242551085383708) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819292335) (lf 1157506477490077708) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 891789699013197836) (lf 14832738461) (lf 14832738461)) (lf 3457297)) (node (node (lf 270353) (lf 9371783745845017919518) (lf 270353) (lf 270353)) (node (lf 181425459003467) (lf 891802890870751265) (lf 181425459003467) (lf 181425459003467)) (node (lf 66528037642281) (lf 1071934784022609934) (lf 66528037642281) (lf 66528037642281)) (lf 3195211))) (node (node (node (lf 13745036271623) (lf 8043492064049366286352) (lf 13745036271623) (lf 13745036271623)) (node (lf 7583703085) (lf 7896026217641687826484) (lf 7583703085) (lf 7583703085)) (node (lf 133605361361107) (lf 7305541231908302716936) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775308983) (lf 9076743930354720194596) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 96216999387275) (lf 7896134288639582126104) (lf 96216999387275) (lf 96216999387275)) (node (lf 1531963) (lf 9372081009808703979598) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 1098953083654569992) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 1098987168515063878) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1253401) (lf 8855401011470265925660) (lf 1253401) (lf 1253401)) (node (lf 2105535) (lf 1157560353560641548) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 1071933684510949388) (lf 17114587351) (lf 17114587351)) (lf 3195163)) (node (node (lf 11745435783) (lf 8855364983772758523934) (lf 11745435783) (lf 11745435783)) (node (lf 59928820162635) (lf 17247830066) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792233005) (lf 891794094777843732) (lf 68726792233005) (lf 68726792233005)) (lf 3539285))) (node (node (node (lf 92919001325703) (lf 9298275985030361579536) (lf 92919001325703) (lf 92919001325703)) (node (lf 168228903354419) (lf 9371909859828724056118) (lf 168228903354419) (lf 168228903354419)) (node (lf 14832804051) (lf 9002650693891923230728) (lf 14832804051) (lf 14832804051)) (node (lf 113643749955258445145505848) (lf 945864778902454322) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 44531361898505) (lf 7379409283991684235292) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094124077) (lf 9372081032898448162936) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961290) (lf 6051198665889813790732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056889) (lf 9076897073632771997770) (lf 1056889) (lf 1056889))) (node (node (lf 155037179789342) (lf 7822176178857304195102) (lf 155037179789342) (lf 155037179789342)) (node (lf 1736908) (lf 88520216379406) (lf 1736908) (lf 1736908)) (node (lf 1826977) (lf 666610817424326670) (lf 1826977) (lf 1826977)) (lf 3326251)) (node (node (lf 10920724719606218129416) (lf 8043618178033072422952) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 61028197523471) (lf 1157555959406379078) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773452463) (lf 8781559987581718446100) (lf 140203773452463) (lf 140203773452463)) (lf 3441009))) (node (node (node (lf 15944059559941) (lf 7526983234382605828120) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915996881045) (lf 9298122885732774887482) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003847) (lf 7748371176069194350600) (lf 65426781003847) (lf 65426781003847)) (node (lf 1702429936633724986) (lf 1071972167417741362) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 46732801155093) (lf 9297933718055750565916) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091053) (lf 88519813251080) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 738667311950757900) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 1108016358136594536) (lf 3416479) (lf 3416479))) (node (node (lf 516127) (lf 7896017198347805163550) (lf 516127) (lf 516127)) (node (lf 1035945575462789254) (lf 891801246838079508) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 958569) (lf 78072573739022) (lf 958569) (lf 958569)) (lf 3350935)) (node (node (lf 4094009381) (lf 7600977387255553949740) (lf 4094009381) (lf 4094009381)) (node (lf 8781650092566125297862) (lf 1157559258746617938) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 9003083046053221351444) (lf 16577896691) (lf 16577896691)) (lf 3244411)))) (node (node (node (node (lf 73735) (lf 7895891089861657165840) (lf 73735) (lf 73735)) (node (lf 11142328850567662002190) (lf 8855355985369596788782) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16174948553) (lf 1126030759531855982) (lf 16174948553) (lf 16174948553)) (node (lf 1117027414004367540) (lf 9224263839749136498724) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 918828891648401546) (lf 7600869289869380583448) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639529) (lf 9371927886321861476428) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 909801898767892488) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 9002920943954426413126) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 954862087519273109) (lf 9150422815860589019164) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 17114325167) (lf 141296639819788) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 909804097522712588) (lf 6376087631) (lf 6376087631)) (lf 3195157)) (node (node (lf 1319057) (lf 7896107270340352737310) (lf 1319057) (lf 1319057)) (node (lf 113813212455051) (lf 141298250874916) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943819) (lf 9003083042754686468110) (lf 16040943819) (lf 16040943819)) (lf 3342667))) (node (node (node (lf 40133852209157) (lf 7379481334988652527632) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879702701) (lf 9372026952319524274228) (lf 11879702701) (lf 11879702701)) (node (lf 981902380739747986) (lf 9002641686692668473352) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204310323383) (lf 1098968476817358884) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 113810124972175) (lf 9150548914451132366872) (lf 113810124972175) (lf 113810124972175)) (node (lf 8254906427) (lf 9150666042126304673878) (lf 8254906427) (lf 8254906427)) (node (lf 16711884953) (lf 1098953083654602760) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889919) (lf 8781596046065551425610) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 828750302635262088) (lf 9150566931048665137180) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2105533) (lf 738678859104550926) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 1071933684510982156) (lf 17114587295) (lf 17114587295)) (lf 3326235)) (node (node (lf 15503532167) (lf 9150548917749667250206) (lf 15503532167) (lf 15503532167)) (node (lf 12249124504285802504204) (lf 141303619682354) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 62129856700463) (lf 81371108622356) (lf 62129856700463) (lf 62129856700463)) (lf 3408225))) (node (node (node (lf 110511187435657) (lf 6715317487938654404632) (lf 110511187435657) (lf 110511187435657)) (node (lf 64325255864371) (lf 9372062982216054931510) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319253) (lf 666607514997129224) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153058410315284696) (lf 1098987168514752562) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 79724190736521) (lf 7895918118056491204636) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074909) (lf 17247862817) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066955) (lf 7748299120674179547148) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105593) (lf 1126015363751673938) (lf 2105593) (lf 2105593))) (node (node (lf 4093878285) (lf 6862963501421172195358) (lf 4093878285) (lf 4093878285)) (node (lf 12027664488512367419398) (lf 1098966829294845966) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1810593) (lf 7305649321597894688782) (lf 1810593) (lf 1810593)) (lf 3506477)) (node (node (lf 11342749833) (lf 9371846801737359360040) (lf 11342749833) (lf 11342749833)) (node (lf 114912858300559) (lf 945866983227408458) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855513644349823500462) (lf 945837292856688660) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539313))) (node (node (node (lf 42333143965709) (lf 8043492068447412797464) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675520925860) (lf 9371927876426256826426) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7986667591) (lf 9002749773083725561864) (lf 7986667591) (lf 7986667591)) (node (lf 139105067163867) (lf 7248609330) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 10182981059645284720644) (lf 7600842270470639566876) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4228341807) (lf 88519813693448) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 9224110704167666089996) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 1099009158747635820) (lf 3547567) (lf 3547567))) (node (node (lf 4228112399) (lf 7896026205547059920926) (lf 4228112399) (lf 4228112399)) (node (lf 99135754527527676485877768) (lf 1157536164841340948) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 958501) (lf 909805197034340366) (lf 958501) (lf 958501)) (lf 3473729)) (node (node (lf 7315234829) (lf 9298086849239174463532) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092566125265038) (lf 17247862888) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880275) (lf 891802890870865956) (lf 16577880275) (lf 16577880275)) (lf 3375485))))) (node (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 846773498580074636) (lf 9150666019036560490540) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965261) (lf 141303753916520) (lf 7583965261) (lf 7583965261)) (node (lf 66528305913909) (lf 1071946878650040356) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9887797121271134789636) (lf 6862945483724127797272) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 7986405427) (lf 9372062984415078187066) (lf 7986405427) (lf 7986405427)) (node (lf 135804653068499) (lf 945830694041829384) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034555501134042) (lf 130849266565170) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 99516339626131) (lf 8855247889082935050268) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243487) (lf 1098966828892192776) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 76973062111244) (lf 14832853205) (lf 14832853205)) (lf 3244301)) (node (node (lf 122058542678175) (lf 7600896314765679738910) (lf 122058542678175) (lf 122058542678175)) (node (lf 14027399305) (lf 1098966829697499156) (lf 14027399305) (lf 14027399305)) (node (lf 2023655) (lf 8781596013080202592270) (lf 2023655) (lf 2023655)) (lf 3227975))) (node (node (node (lf 9597689991) (lf 8043483056850111528976) (lf 9597689991) (lf 9597689991)) (node (lf 16040452239) (lf 9298086850338686091310) (lf 16040452239) (lf 16040452239)) (node (lf 1522266157846528083) (lf 1157562559563251828) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511223) (lf 9002920925262728740900) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 43432789811215) (lf 7379535382582227583000) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622839) (lf 9372081008709192351820) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 945830695518486536) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606975708) (lf 9002956972751445442630) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3691241479) (lf 8855355975473992138780) (lf 3691241479) (lf 3691241479)) (node (lf 1056831) (lf 141296640262156) (lf 1056831) (lf 1056831)) (node (lf 6375989279) (lf 945832894541742092) (lf 6375989279) (lf 6375989279)) (lf 3277079)) (node (node (lf 3557072901) (lf 7896125284738862252062) (lf 3557072901) (lf 3557072901)) (node (lf 129206509461643) (lf 1157559255659610148) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584194605) (lf 7748371182666264117268) (lf 7584194605) (lf 7584194605)) (lf 3195219))) (node (node (node (lf 79790579942186610048679940) (lf 8043618164838932889616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879686289) (lf 7896107283534492270646) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158293) (lf 639585917232857096) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372063017957968232630) (lf 1107975676206350372) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 7600842263877932630150) (lf 9372080980121890029592) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12752224443) (lf 9298239996915272777818) (lf 12752224443) (lf 12752224443)) (node (lf 6376087635) (lf 9224443968341068857352) (lf 6376087635) (lf 6376087635)) (node (lf 9445881521099734106334) (lf 1107996566927245386) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3959676957) (lf 6346436652957855711262) (lf 3959676957) (lf 3959676957)) (node (lf 2105521) (lf 1157533965415399438) (lf 2105521) (lf 2105521)) (node (lf 1056857) (lf 9224479999337111142412) (lf 1056857) (lf 1056857)) (lf 3424553)) (node (node (lf 100067236446342) (lf 9150666011339979096094) (lf 100067236446342) (lf 100067236446342)) (node (lf 14832738445) (lf 1157536168196784198) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735759) (lf 7453376399873705295892) (lf 140203907735759) (lf 140203907735759)) (lf 3539297))) (node (node (node (lf 900812294115631238) (lf 6198817661073102192664) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 64324987297813) (lf 9371864826031473524794) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443416725) (lf 8781316786604770230280) (lf 16443416725) (lf 16443416725)) (node (lf 2056315) (lf 111057922768946) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 9371657643955939688476) (lf 14161191059) (lf 14161191059)) (node (lf 12685107381) (lf 725156514947497992) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867210) (lf 9076464693983683182604) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227907) (lf 9224444009022999085138) (lf 3227907) (lf 3227907))) (node (node (lf 846764701413179532) (lf 9371720695450234617886) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 127007486189767) (lf 738671705165406228) (lf 127007486189767) (lf 127007486189767)) (node (lf 1712289) (lf 8781388847497343172622) (lf 1712289) (lf 1712289)) (lf 3195187)) (node (node (lf 3959808045) (lf 7600842279266732589100) (lf 3959808045) (lf 3959808045)) (node (lf 113813078204559) (lf 1071967772794011722) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991998988336) (lf 1071938082557460500) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3424633)))) (node (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 103365704188044) (lf 7600878309163263246382) (lf 103365704188044) (lf 103365704188044)) (node (lf 7583965201) (lf 141303619682412) (lf 7583965201) (lf 7583965201)) (node (lf 134706483601589) (lf 7453376408669798318116) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 112710479093899) (lf 6715398552731947221016) (lf 112710479093899) (lf 112710479093899)) (node (lf 135252682408119) (lf 8855401035659521736776) (lf 135252682408119) (lf 135252682408119)) (node (lf 999917878962176198) (lf 1098953083654127624) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9298289549712696230074) (lf 1099009158747635762) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 117108525703317) (lf 9371765730346996776988) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819325103) (lf 1157503178955145228) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 1125976880844259340) (lf 16980353237) (lf 16980353237)) (lf 3293455)) (node (node (lf 270367) (lf 8855274911780210950174) (lf 270367) (lf 270367)) (node (lf 50033081294923) (lf 1125988427461771284) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032777) (lf 1098956382189453326) (lf 8121032777) (lf 8121032777)) (lf 3457353))) (node (node (node (lf 13355835527) (lf 7379409277394614468624) (lf 13355835527) (lf 13355835527)) (node (lf 3288719377) (lf 9298276001523035996206) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 5460866824533992112136) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684415537855774774) (lf 945846088949710884) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 9961593097067841052678) (lf 7600959361861928157208) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12416524441) (lf 9298239990318203011150) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 9076743914961557405704) (lf 16711885015) (lf 16711885015)) (node (lf 69827243729007) (lf 1098987168515031110) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1252047977422454790) (lf 9371873816738053865500) (lf 1252047977422454790) (lf 1252047977422454790)) (node (lf 1564857) (lf 1098966829160628236) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 9076743917160580661260) (lf 17114587355) (lf 17114587355)) (lf 3424537)) (node (node (lf 12080971941) (lf 9371864810638310735902) (lf 12080971941) (lf 12080971941)) (node (lf 1053962173263995018) (lf 111061479538738) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 8389501005) (lf 9002749779680795328532) (lf 8389501005) (lf 8389501005)) (lf 3342675))) (node (node (node (lf 84122371432583) (lf 8043744265628499492880) (lf 84122371432583) (lf 84122371432583)) (node (lf 16174686353) (lf 9371873831031705026614) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262711230484) (lf 639585920856735752) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 66528440393833) (lf 9224471005331995918372) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1187857) (lf 6641539521041959993372) (lf 1187857) (lf 1187857)) (node (lf 16778756283) (lf 9298276037806919712880) (lf 16778756283) (lf 16778756283)) (node (lf 6107586635) (lf 639588119879991308) (lf 6107586635) (lf 6107586635)) (node (lf 2105473) (lf 1107996566927278154) (lf 2105473) (lf 2105473))) (node (node (lf 155035032076316) (lf 7379454321087469649950) (lf 155035032076316) (lf 155035032076316)) (node (lf 14228750536) (lf 1157540562485264398) (lf 14228750536) (lf 14228750536)) (node (lf 1827033) (lf 7453151216593801478158) (lf 1827033) (lf 1827033)) (lf 3244331)) (node (node (lf 126456052433030) (lf 9371765736944066543656) (lf 126456052433030) (lf 126456052433030)) (node (lf 43435743043599) (lf 108862456561734) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773485231) (lf 7748542319452104507412) (lf 140203773485231) (lf 140203773485231)) (lf 3309935))) (node (node (node (lf 13624270987) (lf 6715326495137909162008) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593222676) (lf 9371873833230728282170) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401671) (lf 738665109035188232) (lf 5973401671) (lf 5973401671)) (node (lf 69827243499579) (lf 1126010965704917042) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 46731190542357) (lf 6862963500321660567580) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058205) (lf 725160912994074632) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967331868874) (lf 7453223273088327909388) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3318163) (lf 135247849947240) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615890572) (lf 6715425577628246376478) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035945575865450695) (lf 88520618557460) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1990891) (lf 909805195020877838) (lf 1990891) (lf 1990891)) (lf 3326259)) (node (node (lf 19998916654) (lf 7527109346167288709164) (lf 19998916654) (lf 19998916654)) (node (lf 131406606491847) (lf 141301337882706) (lf 131406606491847) (lf 131406606491847)) (node (lf 140753663541424) (lf 1071938082557493268) (lf 140753663541424) (lf 140753663541424)) (lf 3539321)))) (node (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 4228243471) (lf 9297996778346138517550) (lf 4228243471) (lf 4228243471)) (node (lf 14027432137) (lf 141304022384748) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 8781541981979301953572) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 112711552966797) (lf 8043564126041450856472) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639449) (lf 9371900864724097204300) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553951430) (lf 7748524298456525225992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732084797) (lf 7748542346939895201862) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 954848893111279762) (lf 7896044218846057807900) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819292319) (lf 738678858970333196) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 891789699281633292) (lf 16980353181) (lf 16980353181)) (lf 3490065)) (node (node (lf 1319071) (lf 7527172388865490616350) (lf 1319071) (lf 1319071)) (node (lf 181425459019851) (lf 891802896977936420) (lf 181425459019851) (lf 181425459019851)) (node (lf 62129453998121) (lf 1098956382189486094) (lf 62129453998121) (lf 62129453998121)) (lf 3244363))) (node (node (node (lf 13745036271621) (lf 6420241635954756255760) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288670225) (lf 9371765743541136310324) (lf 3288670225) (lf 3288670225)) (node (lf 120410819158163) (lf 7748263089678137262088) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204310421719) (lf 9224317882944665042980) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 113809185431691) (lf 8043708241229526974488) (lf 113809185431691) (lf 113809185431691)) (node (lf 4094124083) (lf 9372026969911710318676) (lf 4094124083) (lf 4094124083)) (node (lf 14564368537) (lf 1107960283043528712) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186097745982) (lf 9076870049835984470086) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1677893641) (lf 9298122869240100470812) (lf 1677893641) (lf 1677893641)) (node (lf 1548473) (lf 1157562552583929868) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 1098955282677825548) (lf 14967038111) (lf 14967038111)) (lf 3244315)) (node (node (lf 15503581353) (lf 9371873817837565493278) (lf 15503581353) (lf 15503581353)) (node (lf 59929625469003) (lf 17247862834) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 909808493555761172) (lf 1957999) (lf 1957999)) (lf 3359067))) (node (node (node (lf 110511187370119) (lf 9372080975723843518480) (lf 110511187370119) (lf 110511187370119)) (node (lf 168229171789875) (lf 9150666024534118629430) (lf 168229171789875) (lf 168229171789875)) (node (lf 121510330785941) (lf 9076437670186895654920) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955257345633878072) (lf 108858631045170) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 82209907429036952849072140) (lf 7526983236581629083676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124061) (lf 88520216551438) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 666609714020384780) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 115455969525842) (lf 1056881) (lf 1056881))) (node (node (lf 1286173) (lf 8043537107742221467678) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 141296774512654) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 8781316789903305113614) (lf 1810649) (lf 1810649)) (lf 3391789)) (node (node (lf 89464347826477860678565896) (lf 8855274917277769089064) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100948774286038799349235726) (lf 1098987171535028294) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773255855) (lf 9076707892761608142868) (lf 140203773255855) (lf 140203773255855)) (lf 3457393))) (node (node (node (lf 24740152582149) (lf 7600770210677578252312) (lf 24740152582149) (lf 24740152582149)) (node (lf 134702859460773) (lf 8855419042361449857082) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839151175) (lf 738665112659066888) (lf 5839151175) (lf 5839151175)) (node (lf 140204713140459) (lf 1098993765584617522) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 29139004465157) (lf 9371720694350722990108) (lf 29139004465157) (lf 29139004465157)) (node (lf 16980091037) (lf 891801246032773128) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 8781388846397831544844) (lf 8389369947) (lf 8389369947)) (node (lf 3449251) (lf 1108019656671527016) (lf 3449251) (lf 3449251))) (node (node (lf 778271) (lf 8043591150937750011934) (lf 778271) (lf 778271)) (node (lf 1035945575865442438) (lf 1157533965818052628) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 860197) (lf 1071934784022134798) (lf 860197) (lf 860197)) (lf 3375425)) (node (node (lf 3020201997) (lf 8043699245025388494892) (lf 3020201997) (lf 3020201997)) (node (lf 8191291231262545068174) (lf 1108000967859552338) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 9224443974938138624020) (lf 16846332147) (lf 16846332147)) (lf 3277179)))) (node (node (node (node (lf 4764803079) (lf 5829873768000938803216) (lf 4764803079) (lf 4764803079)) (node (lf 11879702671) (lf 7896134300734210031662) (lf 11879702671) (lf 11879702671)) (node (lf 14027399313) (lf 1157562559160598638) (lf 14027399313) (lf 14027399313)) (node (lf 1135041812513849524) (lf 7748542328248197529636) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 918828892453707914) (lf 7896017195049270280216) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639513) (lf 9150666036628746534988) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 8781559980984648679432) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672121417788) (lf 9076707920249398837318) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2080579591) (lf 9297996768450533867548) (lf 2080579591) (lf 2080579591)) (node (lf 17114325151) (lf 891801246301208588) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 909804097791148044) (lf 8523604059) (lf 8523604059)) (lf 3277077)) (node (node (lf 1351717) (lf 8043681222930297585694) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 90170758889508) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 9076870019049658892302) (lf 16846250187) (lf 16846250187)) (lf 3391821))) (node (node (node (lf 22541666230281) (lf 7527055287578597376016) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702697) (lf 9372080995515052818484) (lf 11879702697) (lf 11879702697)) (node (lf 1089988771796639890) (lf 9076428662987640897544) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204310192311) (lf 1107975676206317604) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 113811198713999) (lf 9150566928849641881624) (lf 113811198713999) (lf 113811198713999)) (node (lf 483379) (lf 9372026971011221946454) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 1107960283043561480) (lf 1794139) (lf 1794139)) (node (lf 140204578824415) (lf 9224317903835385970762) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 972865490711117960) (lf 9298140883638609985564) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1515697) (lf 1157515273717448718) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 1098955282677858316) (lf 778329) (lf 778329)) (lf 3391773)) (node (node (lf 12282355847) (lf 8855419026968287068190) (lf 12282355847) (lf 12282355847)) (node (lf 14027432139) (lf 135250735710258) (lf 14027432139) (lf 14027432139)) (node (lf 69826438094895) (lf 1071938082557018132) (lf 69826438094895) (lf 69826438094895)) (lf 3440993))) (node (node (node (lf 110512261177481) (lf 6862891440528599253016) (lf 110512261177481) (lf 110512261177481)) (node (lf 29140480991253) (lf 9372080996614564446262) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443449557) (lf 7305577260705321746440) (lf 16443449557) (lf 16443449557)) (node (lf 1153058410315284664) (lf 1107994367903711282) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 97316511015053) (lf 8043492070646436053020) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107765) (lf 141303619682337) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 666609717644263436) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105585) (lf 1071972167417954386) (lf 2105585) (lf 2105585))) (node (node (lf 6241361933) (lf 7379472335485979164702) (lf 6241361933) (lf 6241361933)) (node (lf 1468216364308684806) (lf 1157559254183215118) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1777873) (lf 7453223274187839537166) (lf 1777873) (lf 1777873)) (lf 3457327)) (node (node (lf 11879653513) (lf 9371864816135868874792) (lf 11879653513) (lf 11879653513)) (node (lf 131405666967751) (lf 111061479784522) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762365821102) (lf 8781596016378737475604) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3211639))) (node (node (node (lf 42334217707533) (lf 8855148807692109463576) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098981675520925844) (lf 9150666026733141884986) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 119311441748167) (lf 9076536749378697986056) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067032763) (lf 130849266532402) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10182981059645553156100) (lf 8043564128240474112028) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4228341791) (lf 141296371826696) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 891789696731332620) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 1108019656671527020) (lf 3383707) (lf 3383707))) (node (node (lf 6375596047) (lf 8043600158137004769310) (lf 6375596047) (lf 6375596047)) (node (lf 12101532535098593320968) (lf 1157540562887917588) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16577847527) (lf 909805197302775822) (lf 16577847527) (lf 16577847527)) (lf 3506497)) (node (node (lf 59926403915789) (lf 9371873825534146887724) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092016033906830) (lf 130852689133672) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 909817289648783396) (lf 16846315731) (lf 16846315731)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p31737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2224458cfc3114e22ae08b834d10e5229e08888919f7a222e25d835291130ccc051818506220c6c2a7853b1f7a22ac0548890910f0b1c7dd81830ddf21c47df898284db05cc01d80370072028c019888b04da0cbc1a0818303b6219c4a784bb027d11be4a682af10e109b64458203040a05cc01b8039014600cc13681a916f62ec409e8867030a0c44298888702962222136c1af001e11bc4458203040a055c0b9803b006e034c0ca80cf014600340088033114e0ad416b814b11520be41998335027a1bbc04d80051162140c0b1873f0e821bd437b87790ee60afc6e28b7106aa0d4419584b313a221b4149826d053221bc3008881051a19824e8c333030a0c5c18d831f0a62073c2b58690916321d44e888b08ddf07c41d98091072a3f7c3cd86ef0ea61e54372878500020afc0f58db501520d7a454c2bf16de2dcc1a548a7840a00dc06981950146003c00680331fb20be4199813d114e22a4438887510da0c34189850305ba21bc442816305261b443a2832b0df61dfa454c333030a0c44298853b115222b41c788aa914f00cc0518037040a3f64199813d03e202441d9803b006e028c01983c5001600c40da88a710d602a479648a786660614188854f0716229a7ecc2c71f76060c09e88709f77065c0cd8870911711bc1c6820502ae05cc01d80370072028c019888b01223f640ab8fbb02963f0c0d4835508ca044422d888910ce14c4273488b82ae222c7ecc271022a3e5615781ae9117033c0ab809b0066028c01c8037007605cc1028fbb05ae080c0ca800f001a3f0c13c81a917620cd44ed888b0da614140b187450df6201c34f85790d39276e28986ac9117222c7df89da97632dec0c1834b10ce15847de4b7b832e066c43346c18d82176a4e8c531030911be0f8815702e6033c007846f13a23e5c6db82bf02aa3f3c0f649d1840608140ab8173007600dc01c80a300663eec7ca800500da3f745bd8fc3176206a40e3831b13a13e567ca8fd896f72dec7e18bb103520c5c4e84f95819e055c7ca4fd99fba00cc0518039006e00ec0b98157040a3eec7e18279057e3f1673385791cd52ec615f8bb1175e0d2a237c203040a07c40ab8173007600dc01c80a3001e00cc000814b08de00140368fbb1bb236dc0f6874d0dca1c8c097812d08d60a1c6eb82830b0e19340e7831d0d7608a27ddcfe1058e3eec1978fc3035227464a78fbf10cd11be27c814b040a055c01d80370072033c019809b08de3f6438589d116f709c415281148e170c34163446f82e60f0c00781f1006e03540ca800116f63f140f6800b0e9a00c43728dc70e161c8c059812f0a3a11ba7ecc157029608140b9803b006e00e405180331fb20b3c7f0c9d103b60cbc1a0818312993f6606781570136052c25f803b006e00e40198fd89fbf00c40054fd9840a0f1c7ec8fdd13a33f0c0d488871f7e27427eec2711fb7076c0d74fd9858e0cbc19a830f06263f0c13c81a90d5a07242b586869f8704547e1811a9faf25a47df886a9c9f393c2bc8e489fab00046fd8de308f204bc7e9c42f1ecf3d9c3914fd182aa07a47e7c7391f9b1f343a84fcb9c4e3f262bc8e229f8f055439c86eb0ea207ba7e2c3c31bb2086c7e08dd49f8712dc7de4f2d87263cb40f64fc18b36160c2b84fbf833612ec0a14fbd8336050a7ddc1970622060a7dcc7f30f293ede3cb87a89f6b0554339873b1f671ee43fc4fb18af2341a7d7cfab0f0d3eb62c085709f571f843864fa98b3e0ec2239c47308da152a7d3c57f0ae13e963c286e50f2a0e4a7d1c48908853e760738f9c8d731b4435c4fa18da6141419581630ef2200439f4f9f8dae17a419587d70fb21df27cec45b08811fd60aa87390dd61e641cb47b78f5213563f087f488df11dc23784d50a961edc40687ba9f3720343d24f999e5a0e527cbc06d1f2b0f0c04d4f9384f206c27c8c5850c9115163b887730dea1bdc3bc8741065615140b147278f9a1c9a557c6df0db61b6455a85bb155d3e3e2a98349066a061a7c6c56506920d1c04a80e08f131ee43c44f8b87160d4a7c4c0131f0f3d7c0018f350e6d3e160b881548de71bcc3aa4f838ea61bb600186ef0dd93e061cb8f2d03dd3c86790835e9eff1bcc3c54f7d8fe61c2a7bdc573180d3de622283549eef0d7c7bac37906a13dce7b483629ee311f41b14f6f88ea3db61b18f6b885e3da63c28f678fe61e9a3cbc7e10f2d3d960c389809ec7193c6004f6187860d5238dc7f10e353d7e0ac81529ebb11d47a54f5b8c0a180c7acc2571e9210b23d6c7b90f593d5e3e687aa9ea717dc7a98c0f1eab15cc6014f538aea15e45fe4f51870a0dca7a7c57918253d3636d86d91e8d3d2e21782591e931eb43dc876c9e8f3c643444f458fe61d9a7a1c437001503fe0ac801301fd3d062b98b529e7b039c79e4f3f84c2095a79ec45b02353cee3e6876a9e730e5479bc0030f2e3cd63f086e69e67014c0714f3181ba009c03580c69e5301ac7944f2f8aea303a796c7531e571ee43cd4f29805e002a793c3cd1e4b0e5c791c3631e433c443ca4f1f8dba1b6424486429e3b0afc12c4f1b88b2186278cc335067a0b1a785cf0b18313c5e035802700153c56035800a9e271d4c0f74f118fe61e12787c7e10e9d3c3624786429e1715e46064f098b5a16d45634f07879a0d8a782c36106f20d4a781c5870c89) (ReplayFast.packedGroup 6 0x6ae0ab8173007600dc01c80d5032a028c007800d002200cc1368435065e0cdc19f834316e2256c0d5886710e60aa443682dd03b63fd466a41ab800e0cfc19b82ab055e0a944a58207035633ac3a081cc92b7055c4ad8867055204540ed8cd492b70d0c1a0833f066e055c15582af0566253c4ac8949097604fc08d8207035611942338cf90c0a1ab44ad4207835e081a3a0c2870b0e33ea21ac26d02e600ec01b803901a603540ca800f001a0044019867b086a0cb4198833516263f6443388731fc221a47f982e11ff6338443c835509fe058c3a087430dee1be43d9875b04023fe4300844d1ffb108c0744ce1865a338413f4ffb85c2042c43c84ff02c61d0c37c875b0402079413c83551ff3105c4ed85f310fe3fde2d588829feb04747f8c465069a119c43a850302c61d0c37c87a1077a1ab444185a91fdf21fc7ddc41d0be52c4e0198011001a003c0ca80d501a600e401b803b04da19ec21a8335065a055c0b9888b10e63fc44348fef05c23fd4589827f0c02338443c84ff1f753386434834d0c2e21d444185b519c13fd60ab8fef022e3f9c434827905c211941a688750a06058c3a186f90eb608042da86ad11053fc601980370cf60044006800f032a035401c803b04da3f8421a4fb99f721c8a7f0c331065a083221ac173014610d47ec88671fc22c7419c8ff305ce21c415f8ff119ad3fce0d881e49fc33f6443981571fda21b416e8fe11fe60bd444186d30a0a058c3a286fb100e1a7430086090c0a21e444084b30cc93fce7f68fe110da09141a5855d0ac62c4408e84670d5a2cbc33288830c0a22027f0c86d0db61b7458a888311020474302846716613f660cd8fd8886b055c21a88671fc23fbc7f88b1519aa335c58881d906960b9c15f88709fe32c7417382751fe621c258ec887163a3fc41a581d91fe70afc6754ff1857e2c6a58ec2bf16393fbe08a81b119a93fb612282ed03522c6658c8b1706953f86454811519ae0afc37748a9848a0bb444bc1a9040d10d60ab8fbd112e126425b84bb097a12c44af899d1336268417084ff0daa058c39f87410dea1bdc3de87b308e61122136c173007600dc01c80d3032a028c007800d002200cc13684351151151616e85449153033c0ab8009013602640ca80a30cf622a41998fd910ce21cc19a832d1fc203a42118fed03523fac4364fed86620cb41044feb85ba0d3443c84ff02c61d0437b87b3089a180430489db11053f8619881571fc13f6609e8fbd1fb2040c25d82dd12e53fa60cd8fbd0ac20d2a454c1570dde0b5c7ec886710e622a41228fe19fc23f960d481e49fc30d3408e4fd9833604f47de8103020a12ec25e89731336268414c84ff0c0e3f560b1826f0e821dce3f48772916317ec2b84897833622c409e467b8146065c44b818284db05cc01b803901a60654051800f001a0044136843585220cbc19b8b71058e11bc16b88ab10ce0aa4151886d0a8a21ba136c26d02ae05cc01d80370072034c0ca80cf0146003c006801100663f84196888b112e219c4398fd90cf610d4050809903620014036827f176217d42fb85f902963f5233dc32d1b4209ec15f886d0cf621c221ac157035221b433d8871029621f47f2809b00da0d5425984350a0e13b42fb84689fcb024420b8509001600c40dc81b507160c841a68f610a9e1a04275467b85ba0cb417c82cf061a19ec437888305263e8244bc8890296225a7f0c15716e2222c43388731fb222a405089d11b4236cc2fd828f1b620a1c43748a98dde09144548205057e36827ecc117022a183c45388b7869a0282453c1a905da09f2445cfbd096e222a136c15702e600dc01c80d3032a028c007800d002209b4453832f066e2dc4163846f1156219c15482a3022a21b443782511b4122ae16b829105560abc15289491296151612882fb0a8a09a2453c26d02ae05cc01d80370072033c051800f002200cc4538da116f60afc45580a101320f0c0028bb116e23f644398871069a0b9c175887910da187c44186091b5d22ae05186ef06623f92453c26d02ae05cc01d80370072033c05180331fc2028404c806d11560cb47f481571f7a12dc453811a9157055c5b888b711553f8e2c48570916f2dc40ab8fbd096e12ec08d88b70296221c17389829fc3028c7f0832d06620ccc7f18fe9822e04547f3c46704f93f9644481e510cd3f8e7de854f097606140f2894e9fc32dc44588867048a0792458c19b1f7a158425b84bb0236253c176824506951bbe5b8888705d21bba136c173007600dc01c80d30146003c0068011006609b4458832f16e2076c0d582ab10cd22c60ab80cf013201b400280a102e6065405188b116f627441968331066a2ec416b814b112e21cc0d8827f0c02105c1a685f310f221fc27f86d71f77058c3a087450dee1bec3d98807089e1a7425088830c2622025d8cb7b02e6028c444887310e2105c186830f1fae02a443b81cf0b12160c1fc49d196f62dc44e882d710d2219c43981d9082e22a419e81b105e2220c28281630e861be43ad82010b5617cc43f4b7b833604f24e8cb711fb20cec09e887105ce06c2458c15702e6028c7e189d1029622c444b88ab116f04447de84b1087e153c2ab84bb09ce267a44bc3330146061418d854f0a6214ec7de8897015222da458c8b116e3065c0c149d19f8609d40b980a3110e)) (q (ReplayFast.packedGroup 6 0x21cc13687591fae02a443b8413066a21640cc800102ca025c43a84fb0eb60a4c15a82f9110a0c843688283025a1c8c372873502a2147c3d1887b095a14cc2b447a3893610942a584490f7a1dde40087b085f3104c19a82f9063214e4437856904a212e436a888085270be40008871029e0c34189873510de221437282930da21c8c195812f0efe126c291875d8df61f0c2a54759861e1d64438475b89f609b417c818300660044006800f032a03540698039006e00ec0b981ab027a000419482d310e2053c1868313061e1cd443788851fae1b940548723025e126c291862b0a961eec3de86ff0dea202c3cf86b50776134c3fa46a984da0cd41968173006e00cc008800f032a03540698039007606ac09e818310b2066443988670a2212cc084816d011a002c35482b50eb23f5c0548877082615a40dc853906411d6617c8315063a21bc44286d104a11aa60198011001e065406a80d3007200dc01d8173035604f40c18873096609b4438830f1fae19ee054887708260da41c5431f9c3611dc71a426d82e600dc0198011001a003c0ca80d501a600e401d81ab027a060c42c819910ce09b417786a902d6144428a8517063e21d4441886905c619ea354c173006e00cc008800d001e065406a80d3007200ec0d5813d0306216413682ef033221cc43380a3020e044c43c831f10d21aa41a5824d047e21fc7eb80a910ee1d6428c88750a2a1d6c0b6451989f616b428c475b8826023c005836907160f0c2a783f68eb300cc01b803b0072219c42c82ef00220034089831f10d20b5444346a98db61b7436f8883110221fc27e82e30c0612842d5844f04021ecc3f48758863f3fb404b835484db00cc008800d001e065406a80d3007200dc01d8173035604f40c1886710b221b4136831f0d5206640b5834b0a2a145c1228875110621a416f867a863f05cc01b80330022003c0ca80d501a600e401d81ab027a060c4338859063e1aa619c82f31fe519ee28085b50a3308041de875d0f8a1e8a18fc19501a600dc0b981ab00660044006800f01aa00e401d813d030621b41368859033221cc43380cf06960914126823f10d221fc7eb82db0dae02a443b8519063e05b427885110a2a145c43c8875110618242da82010d421d6c3ec8804863f06640b2831e8a331b5c16d80010a3214e4299888510f60c242dd8545025a1c8c372873503ce053a2a2c2930c560cac35c84998eee10d6406880a863f104c4368569093212b425c84b310f6220408c8879053200240738607042e0274279887d0732139a136c00f0022000436786d90db61b74442888311020b7c302829904de1dc437a877906560c04182814f025a1cd4103c7f30e45060e0198011001e065406a80d3007200dc01d8173035604f405181970306061418b831b063e222417c832d0a9a153c2a8853b040e05ac0b685450cf61b44128843504da224c05488ae897b38dc2678e2a84db044c0838033097a09a6047835484a30b4c1498251065609b4134467b913202a445c4545911e02a445044bd801611be018838a886b2234054889c840f216c0548860827b028c0cd813d1f7a12642a785570ac212dc25d84bd096206144a7899d1336268446a86d5021a25cc3038299040e085c27d84fd132e268c17b834b02da0be404b895f05b609bc195826d8ee220043bc42178daa113c3d886f50f7a1f942a5847b0ca5081e122823f12be3f5c16d826f0ee21bd43bc8217065506ae0b980370072034c0ca80a3001e003400881ab0cce081c148832f066e2dc4136886705520a8c436886f0a8a0b2c237426d866e0cbc15788ab05962532103c1ab0cce05cc01d80370072034c06a81950146003c0068011006619ec445886704da10d466a8207058a0b3c43842e98972198a103c207162606c2103c2e9040d10d6439800f001a00440198435066207944ad833506620cb43338157035221a47fd86a9022d256e33381570d52047221ac00d002200cc21a8b1d05ce09d443882c319d510d60ab800d002200cc08a811d01ce111421a8ceb19e20b0c268842d0e83055439bc7a90ddf1f8439b443583620b14377426d806600dc33d81730076003400780d5007206ac445886704da0cc43a081e5019e06540b9867b1116219c439843502ae06a40508099000a01b41628bb08e8300cc01b803910ce0cc40f2803710da0cd419681b103e200dc16e803b10e6199c0ca800f001a1d041aa8f611fd60f1c21184d109da21f23a0c0cf02ae00dc01d88730cce03540ca800f001a0d3404d887500da140c0b187430df21e841dd84d310fa141c275852f0d5614b4442888310ee19ac0548fd0886b0cd4198832d086a1d040f246a9866a0cc4196846508ce3fc435482e511051d060ab81a9013221a400482e11fe2045a21ac157086909b601980370cf600ec439803910ce199c0ab80d3032a033c051800f001a0044136895b13a22c4c3a049d193a22c4e173820693a3199c0ab8b13022e3d841aa80e7078e2742589c157069a116c232809b00da274616684ed10e2052c43e495b90e6219c0ab81a90142026400489d1069a045a136c037007621cc01c88670cce033c0078011006609b421a8741067207923a0cb6916da0d2c122824d014221a443f83c71b561aac7fb4435822a0474004834d013509b633381b1040a0b34103c2c510e1) (ReplayFast.packedGroup 6 0x21140c9840f10fe292c28085a9110201cc06d87110dea1e7c1de48818db21b7c52c86db14be16a42ad8349067a2cac03e888090ff1b6436f8a590dba29744578595139e017c4228061114a23d445c855b06920cf44a5834d112e21fc4f6807b110121fe36c86df14b21b7452e8595139e1b6c1a3833d042221fc0d48620912f1b6c36c8a5f0dba297452886030dbe29641a3833d16562cc42d58621112e27b24a5c6d90dbe296420786dd14ba12a40c9855b06920cf403980db0e261c5437b86f90e5e1df43e0813b01d606044a3c16b121d060636d86d914be1b3c2a98349066a1414172854b065606047b248af929622bc4a3494b8db21b7452e856106860a7c47a8fbd11492526048800a928f2bfc36c86dd14ba294425086db14be180c36786570fd61be43a487e70dee1c4c36f8a5917fa16a452585ab13da0d1c19e88b9115208440cf8c0303ae18840d489ce915301cc04a8845032a22a247ac29d053e273c03088a4917308e411d89cf00be2112457c6d90dbe296436d8a5f069a22ae52585a917f922a620780da914308ec20785ea913b0b7c350489985ca141432b86a10fca224e40087fe911f15941a48347012a0392446c5f91e35221e2f380a30b6e08a243fc6db0db2297c36e8a5d14a2180c36f8a590b2629242ca89cf00c20e1443f88a90232221a445cb8d0c9e2e02444ca4f0a4e26022f0cc2705822ef22efc5e10ad6177a443c6d9067a156c1a4816f121e2cc40ac8b88910b15841a48343028121fe59886d91106243c0ac8b8901ce21fa441c55b06920cf40b6488182da243a43fcbf50db215842a98bd9091e11dc52a487996be1b642b28349068e2c2407180d1108921d61608f4a90df10bc3d5c0030f561f34374486b8afe17623f8c58106ed1c063f8870090d33dfc1b04867899a10b2430c6d90a7215a242dc50b02d920361228fe49017202c16c82d511e9202e47782e3123d201636a849d0a36152a06ac0d502c509b62a986d904d9062619a855303111f0e25583528f47152c35a84350f751e86089816a8eb71dc41374759833205aa39ac32909cd1c8e05480a710d51b962fb85708d5308f4106467b8f0a0d82148c4130a5a14641488569073212cc1aa464b965215e459746478dbe3eea304cb830af22e1a2f9c6df0be51466283850906a913ee5b68b69069513c643b80a5112912663bc832a889b17942e0429188260a442b44329887a10fc2ff84ea86430c8405480a712d10c864cc80a514350ace24c832a852709442c386450bfa002c1b6848e830b065c0c2429187060fda144c369001509b61fb83fd0b3a176a128c6470ada192a10bc5fb0c8506ae160825883071bf43e3413f9e8a1c8a09ec6f70fcd03562a5873f10021ef2069c8010ead00e601d80370072034c06a81950146003c008800102e606ac09e832f066e0d045b8813f10b2219c15482a3056221b443788810daa09440a787350dca1c8c097818302d613c4285851110fa21e428d87a28307065406a80d3007200dc01d8173035604f4051832f16e204fc43382b111020004008800f055221b4151886f0daa09440a787350dca1c8c097849d10b20d0c19b8291042e060c30086070c0a21e444185110d59094617d8250842f065406a80d3007200dc01d8173035604f4051832f16e204fc43382b111020aa4436887310b20d0419b8291001e00cc00082db05be0b4c4348883029e0be428b873510ea05b4372808d0e4604bc24e826d10f2181c27d821684db12cc084800b036a19ec435413f86820cdc148800f002200cc00082ab055e0a9415988c9129e252c4a48959097604fc08789550c0e12840c182db05a6251c0a782f90e6a254437284fb0e46085c09741838daa09bc3b886f50ef21f9419582890ca504f60d58173007600dc01c80d301aa06540078011006604f40c18859033209b4196829302d6144428a835485270a4c136833506620cb40b9803700660044006800f032a03540698039007606ac09e818310b206644398867022621e47f28869064221d422682e30652220c28b816c889b14647f74329819e0c840198011006e00ec007819501aa034c01c8173035604f40c1885910ce09b419882931fca02740368165022621e443a84fb10d2000419482d505c621c40a7888306260c3c39a88851fae1b94054872310ee04bc29187a310fa14b433f84ea864305cc01b80330022003c0ca80d501a600e401d81ab027a060c42c886704da0cb419882931fca21a40898879020e066443980a30a2a05b4047800b089a21dc1b481b51fae079c1968859033214540b6800f000221c40a783130e6a221437286d10e460c84097444d815206d47eb43218a460c84296887d09e61e8a190c41707860fda17cc1990a2a025c0b6429384da0cb40b9803700660044006800f032a03540698039007606ac09e818310b2066443682f902d613c428585110a2a145c43e829310f10be60198011001e065406a80d3007200dc01d8173035604f40c1826d10da0cc44338ff304da0cb40b9803700660044006800f032a03540698039007606ac09e818310b20664354887905f205b4278850b0a2a145c43e829390ea220c3ad86d30c120a4c336869d1006201437b86f90f661e8422684cf07750be60b98037030600cc008800f032a03540698039007606ac09e86a910f2))) (q (q (ReplayFast.packedGroup 6 0xef437a87ff0d3505e636e86d9154a1b7c550817913be16543e94757868e0d0c19e8335045200b4035800b021609fa0bcc3510faa01cc0cf86d90db62a9c36f8aa102f200cc02f884d032a08ec20780db0e221bd43ab875b147606a44fc85ab05c608023adc6d902f20184459805f109a1b7455286db154e18143ad41798faa1b6436e8aa50db62a9c2ad8349067a05e4302860314762a5c0d487a1108b15941a483470142027c03580e282f31f54039819f0dba1b6455286db154e15942b08349068e0d0c0bc884d01c601ac43c892b013e141417281a914760a6443f80eb01da211243fc1911fa921e61a487d50db21b6c55386df1542156c19e809313f216ac6078879036105e63ea86d90db62a9c36f8aa10ab60d2419e80cf02f206a44fc80a10b56303c43cc27902d505e636f86d91542103c11d81950faa01cc0cf86dd154a1b6c55386cf0ac20d241a18a3b05be0a643ad88b3028a03ac13787710dea1c443bc80d70656028c36c8349031205e44d7475b8db2156c1a4833d10f203ac076875a90f31b7436c8aa505321b6c55382df0dbe2a84207823b032a1f54039819f0d9e154c1a4833504de1dc437a87110ef2035c19580a302fa062c4d747d5868e0cf410687d488df15942b0805908dd1f5643f86d90dba2a9436f8aa10faa164c545859513be21e442686db154e156c1a4833d13f216ac5958c0f00f624ac7c9816e90ff1b6436e8aa50dbe2a843ea8593151616544ef8879109a1b6c553855b06920cf4302860314762a5c0d489f9030224ac089816e90f315941a4834700be0392422c14511651f5636c86df15421f4e36d8aa70f63168c5fe475b82d624aa396c6dd0db22a9436d8aa706860cf430086050c0628ec54b828101d6044c088892b1166064428282e502c612a414f813b0e7e2004396474b8df21f5a1dec6670db21b6c553855b0aa60cf419a82cd09d6299c3368a9c86db0d1c19e82088303055c0f885ab00f60284595417b8cae03561bf87eb0fb21e3a05dc02d0015025e36f86dd0db61b643678a5f14b2297405d8a49081612942c9809713da08d42d585eb0faa1bdc3c6837f02f601cc36c80d5114a02ec524856506920d1c019804101ca21120bdc6d90dbe296405d8a4908161b7452e85930db6297c04b89ed0b561b3c11a85eb0fae1be43e0877d0fa61bd43ab83bd181e181451b82e301aa229414f819306da12941a1833d0402067c14081130302243a04bc6d90dbe296436e8a5d017629242c986db14be22ac36c86dd14ba0354452829f032602ec52484a50dbe2964205817b0e96025c04a890f108a08ec45487150df21df43e081808e9705ec36c86dd14ba1b6c52f875b0c0a28dc06a88a5053e1b7c52c80bb1492164c252840b068e0cf4108819f03520dfc4e787930472075c37e874a8eb71b6436e8a5d01aa229414f83bd0dbe296405d8a490b26129420586db14be1b3c60786570b521fac52586f90f1e0dfc0bdc6d901aa229405d8a4900660104447884481ab0db436c86df14b21b7452e80bb1492164c25286db14be1b3c1a3833d01aa1ec444280eb0222043c51b890f05be0a6432b817b0fca084437a819f0eb51ec61b686d90dba297436d8a5f0c0a28dc088888481ab1b6436f8a590dba297405d8a490b261b6c06a8a5e82f701cc36c86df14b21b7452e80bb1492164c25286db14be1b3c44c817b0b52211404a8a4a877b1b6436f8a590db6297c36e8a5d017629242c98bfd0b52292c2d589ed0c020db4252856106920d0c23383bd00e6025404b8845121e05ec14f814111490ef636c86df14b21b7452e80bb1492164c5c0855b06920cf4593816f02b2243a1b6c0bb06a503564f685ab17f902ee06a835510fe00cc2b2856107161b6436f8a590db6297c06a8a4b0b522b74203850110fe00cc3678347066a0db42c481cf110201cc3d883bd10f21e7c37a87110f7a1f4c2a580bb108a08ec44380d681771b642b28349068e038c05f80bb1111220636c80d5149621fc019856506920d1c072888110891ec636c86df14b21b6c52f80d5149616a41a4806b03122d5c0b9898086db1b6443f80330aa60d241a38343067a0cd4017836d03163fa452a89810246229206ac34d0db21b7c52c86dd14ba03544e78595053a21fc01986db14be1b3c2b083490686294430184a109fa195c3f286f50f62225c2d589ed111e211401f88a5028a03ac22748978db21b7452e86df14b203544e7859517f9035643f80330db21b7436d85610ab60d241a38343067a035444b8c0f03ca0d34528862104f22e140a288a501de251a44bc6d90dba297436d8a5f0c060d34528487990fe00cc36c86dd14ba15841a48343093a12a452a88a506da0514082800a82f71b6c36c8a5f0a0a1b7c52c840f0476065436e8a5d0d9e0d2432b87e70dee1c4c3df80d70a9605ec05181891301035636d86d914be0d3452884fd0dba297425086030dbe296443f80330b5627b44478845081e065436785650ac20d241a38343067a0e2c0f28031035216240e78a370c420b7c60185e51832089c1068b5f10f2025c48780f9031203540bd898090ff1b6436e8a5d0dbe296436d8a5f068e0d0c4578595139e21fc58081e50b5616a44f68a4b03520d3451b86210c0a2c2243fc6d90dbe296436e8a5d115e16544e786db14be22e4030805f114a) (ReplayFast.packedGroup 6 0xcd42a98349030e27240bb817301261ff43ff86ff0dea1e943de802d0db61b6436f8ad30a0a064402886dd15a21b3c2b28349068e03845878b3f10a6005420280030a960f5c378849d094a21a2049c6d90dbe014436d8ad30dba2b441a3833d01260844504810f00a628f43028ba703fe2cc2087c2e50a0a1b3c2ad85530c021cbc08740938db61b6436f8ad305ca141436e8ad10d9e0d0c19e88870d4228f4300827c80b703ac07781411185014636d86d90dbe2b4c36e8ad1012628f43028f8f1392016c461829f095201cc3678343066a048404b828f0c46194c3f286f50e7e09ac028894284d7064c28280ed128d014636c86dd0dbe2b4402d88c3053e12a436786db15a6024c51e86051f1e2724090809706860cd414786230ca61f9437a87ff0ee20b7c028855b06920cf40b580eb04d60a240058109156e13f434e866705860f4a144c6db0db21b7c56986dd15a2024c51e8605011a023c50481790e5a10220f3c88b1711024e36c86df03ce3e3c4e4805b11860d0c19e809304fe09f40d685d10511024e02886df0db2079c2b287570ac2024c1c58589039a3e3c4e486dd15a2016c461829f0952064c36d8ad30d9e0d0c19a8601051e188c2fa86430ca618641b287e7069a2ac437b81790a4e10043df850083ab1f643a4409383ce1d5c028805b00660e1403181d501ba1bf439781e70db21b7c7c789c90aca156c2a981ad0112024c7c6894306aa183c37c856b0b060ff41d684e704611be636c86df1f1e2724028855b0aa60d1c19a81cb0ae208a42ce859b09ca08c60a48ac883ab1b6436f81e713c23e3c4e486dd15a2016c461829f0952064c1a1833d04fe09f4075819f02760a2439885d10df228243a4823103a91d5e028805b00d21e822e8c0510dbe1b642c381cd0c4603ac4f08f8f13921b74568805b118612a40c986db15a61b3c0918abf0c7215c42e88ab70c06255401f8853012a0d522e8c0510dbe1b640e580eb13c21b74568805b11860a7c254807302161d5c00585d101120244558885302f2100401f82370df5079e36c86df06861de44538a091f1e272402d81e711850a261a1833505111de63bc82790dfb1b6436f8f8f1392016c46186dd0db60d0c19a86fd0c3217d4144c28f05111de636c86df1f1e272402d88c306860cf413d81a91412079e0f382888e5f1b7436d888c83cf1b6436f833d066a06cc51681e7058e2a0a388c7e90e5d1c2e3bd832a8b330d2447a43d385962a0a144c121012d014e1a1833d04f90146144802d0db21b7436f8ad10aca154c1a48347066a038c029805103161662136c6df0db2159413685de85130a2436c86df10a61594018870b1526103401681b5037a09b41e9470b88de0a221e9c2890db21b7c42986dd15a2016c46184a9032601cc36d8ad30d9e2ac40da8a2d0bbe02a41178b5b168e035c1e983cd0e2a2d2c37c83c30f8205e4280c5010a950a2636c86df10a6016c46189e100521e8401f85650ac20e2c00380050dbe1b642a98349066a0a240178ab115da062c05389c88df7064c09d80db0e5e1fa438941018db61b6436f8ad30dba2b443018605156e044451e405b868e0d0c19e83351fd201cc36f86d90dba2b4402d81010016015402b8f8f004e16662cc8181139104061a483430ac2050407586db0db21b7c56986dd15a21b3c2ad8553066a039c08281030202061c55b8a3d0c42250c4e484fd0c060b7c56f89470e8a052437d8ac9100e043e27486670d39016e1a483430ac2050407586db0db21b7c56986dd15a2154c19a806b0316272402d8943021e2204047808d156e05e45048603081316d4607405b831e01cc36d86d90dbe2b4c36e8ad10d9e0cf428282e5128e1cfc37a87790812282402d89e1053a08c4195830305fe025c3858a8280b71b6436f806100b62a4c429823312b1102636d86d90dbe2b4c282818f00e6251c39f86f50e2200cc1a3833d0112024442981790812036c11b89e103ba08224acc6df0db210340c887110ac20d0c06d803300823ef44614955853e194c09d87ed12a31f14399487f80de02ea2cbc59710fd253e36f86d90b06089c2ed494d8216002a4a5cbcd17c20f34600494785ca058a44ec0e7087d221e302889c8b331b7c36c88870b261662443c6df0db2221c549492b868e0d0c7f243bd8b2a0ef2487c54b01ae22e43e040b98aca0d241a380b901c123d6035818891731be438a48b38ac2154c073848e915f18bc455c7670fbf1fcc3ef48a983ba06ba452c6dd0db61b642fa86430c8a186c235828304b622662158f4904a9225e5db8343066a0a3c6098287012d21365e88bf108ea304a3adc6df0db61b643ad884d15a522262b786188b3316644f048878b2a2772440c6dd0db6043c086862090ff010c57f487980822bfa426c5ad14191f560038279022a01540d7475b8dbe1b643ad47d3868e0d0c19e833500523fa23d0c6df0dba1b6456888c313c22a4c2cc804515fd1d6e2d485b514111cb623383548dfb0d0c19e8fe704f51a6e37e8718877b00fc57f418182e62d4a0bcc17906da0602171c0eb02d506060bc86d90dba2a9436d8aa70dbe2a842ad8349068e0d0c19e89f90b562ff42c985951516277c0f2803300be21340c0892b02da1b7c36c8aa1109a103c36d8aa713f216ac56e82e3046a05e43678073013a1cb406d806d0e22)) (q (ReplayFast.packedGroup 6 0x25141a485650ac20d1c0bd8a95071611ec01780e3013505ee36c86db012e221446386dd15aa0a7c30080510d9e164c0bd813717010db636d86d90b3201ac02dc1811399011636c86db06da28fc04b86010dba2b5402886cf069215841a1872f00b62a54022803302f60a7c0a088c6808b014436d86d90dba2b542c98bef069215942b0855b0aa60d1c1a1814515fe231c022804113c6215c49580e5108a0f0c5f084e7099e2b3202dc72f0db21b6c1b68a3f128a064404b86010dba2b5402886cf069215942b0855b0aa60d0c23981450716231c02d829f095201cc23d8aa7108a101c281892b13c616545f786570fca1f9c40087e90f3e1efc1dd854b071a131c2738acc88f71cbc04b86dd0db61b642ad8553069a0f0c55c861901de17dc5bf8b9116fa13942668acc88e71b6c36c86dd15aa11cc14e829f13c601844634473870a00cc39780970c021b6c36c86dd15aa014436785610aa6190446384a908e616544f1805f10ae08ec20786510ca6188c2468ac308f62a9c1a68ab901de2dfc2e88b7688f70644281807d01b61c643c187c708f6152a328c051081e08ec36d86d90dba2b5425481910fce1fb43f487c50e261ccc06d813b00fa03bc553834d157111ce36d86d90dba2b5432088c709520e143978191012e180402886cf0ac2154c5c08bef0cae03bc3f38ab90fd20d343df8aa7080e140c239848f158519061c280330e5e064430086db0db21b7456a80510d9e0174030885713c608ec207859517de2f342e88c070ca217d43f386190fd20d343898aa700fa036a2e8c6db0db215842a9862308ea1234561436d8db61b644a280970c021b7456a80510d9e0d242b0834304b60a642e888c7028a00cc0bd836d152905ee2058593094a05ea1b6c09706920d0c2b081450db61b7431086d9128a0d3402e8061154e215c0d7807d06da028404945d18dba1b6c04b86d915aa0144076858b1701165e5f7852788ee2b0a280c3d314bd025e23386dd0db618642a985f90bea1b6c36c8349066a025c0c389cc893b278c2cb8a94881307e45ce40978db61b642b0855306860cd4248828f158604ac04b4093812605e2200c0510db61b642d5807b12890f5e1c2835087a71b6c36c812515850e8e3e28744874317d42b8439d870a01a202dcf1900b509f613e894112420534473427d84fa26540a48a7c84d72c9c0ac8b8080b7156c02d86dd0db6154c135839d09d217e47a18618873b09ac2ad805b0dba1b6c36c85530bee1a242cf86191e86139a135c26b0db61b642fb868a84d702e42ad833d069205b413586d914fa154c1a483350292061c4ca40b9858a02e2135c6db0db225144a089210cda02e615f8bc280b70d1c19e820d0172156c19e834902da016c2b581ff80de15942ad8349068e0f2408080e5016e3d4202dc06f00b6156c19e834902da1b642b283c902f204043ad83d3016e02d448080510db207fc60685bd125d02e62ad833d069205b42b28347066a038413580b902020e841ce83a303fe08a41eb855b067a0d240b680510db61b6420089450b5623da200c349031215941a380e100a21b6c36c84010b56215c5198ab500f602a458744018db2259c0a48a0487af0d1c19a82290aca0d2407086d916562d5c606821b1082240403d89ea820305e43ad8100817315941a3834901c2156c19e816d0db20f240bc872d0eb60f4c59580b910510f4e595815917090a2602886dd0db22a1c2ca89d884fb052c0a389c484d70d1c19e820c84630b140f641ff8dbe1b64087c5810bb1040636c8347067a2cac10680b91052020c41d40b980fa01fc47b405b8aca156c1e4872c80a31b7c36c855b06920cf4028805b02da250a049c75b1655016e36c86df00b62adc04986df0db215842ad855306920d0c19a81871392051c0a48a83159213ac2738685021e230c22d814080b7024c36d86d90dbe2b4c17285050dba2b4436785610ab6154c1a48343066a180c25081871392052456484eb09ce199c211869d10061bdc3d9805b0895024e36f86d90aa60d2419a8187139208c436c86df066a154c1a4818713920cf40a38a8301262adc08088c301de02e2080c6df0db2024c55b83350aa60d240c389c9028e2a0c2b08343067a050407580b983fe199c16640938db21b7c19a85530692061c4e48147150602e42b08343021e230c0a086d90dbe0cd42a98349030e27240a38a830172043c46181730202024c03783a10e5a2d7a049c26b0db21b7c19a85530692061c4e48147150602e4049800a821f1b6436f83350aa60d240c389c90ac2048c0908abf012e10c42488641021d09ae36c86df066a154c1a481871392051c54186db15a60b9428286dd15a21b3c2b0833d0596199c27180e901d607fc55b810b020a28f44618605053212a4091869d157e1ffc24886f50c461f9432941ff8db61b6436f8ad305ca141436e8ad10d9e180c250869d10061bdc3d9844e81730cf419a859f0599024e36c86df066a154c1a48187139205cc02881ff012605e41d680b910a601f40168b0e81270e3436f86d90732024c55841ff82e6055c0288561068600b45878159167607fc7de81010faa2d7a0ffc0190dbe1b642b2834706920144070885302e62c3c03a80030dd21bac3b581591676001c0a3815711860454090825b04a62d0a087c6390ae1024e00c86d90dbe) (ReplayFast.packedGroup 6 0x156c1a3833d070a014c2ca89e30b12022c78a800b02da08340ff408b80120d0c36d86d9069215842a98335030e022c0a188c681171b6c36c89cd008600bc090813514be0d940d980cc80b704dc463405584fe2ed41318a3e80a71b6c36c833d066a2ed416382bf1511013e2c282928087022c0218b3f008a15f45af40438086022c02986db0db21b7456a80510692154c1a38343066a01542ca89e303ca017c0308857118e062c4e680a5014e28cc55a81b306ca1402021c08b00a60d5c36d86d90dba2b540288a950816164c252804306fa1e3c3ec873115b6016c075804f118e0a7c09d404f8db21b6c0278a3f0116014436e8ad5152a164c021805b15b6102c252805306ae0df43c687e90f7e1b3c1a48553066a0444086818b157225144e6817f09fe152a027c04300a21b6c36c86dd15aa2a542c9808b00b603ac56d804518062e7420584a500a60d5c1be878f0fb21cc43c887c50efe013c36783490aca154c1a383350532181c132813b1572231c082800b03160db44e6817d01c20cac11d885680b701146018b9d0db61b641a1833d00b5010e36d86d9152a022c1a48565068e0d0c01980e310ae010c0f289e281272d7c5a9864f16c5022e04986d90db615941a383490116038c42b80530ac2154c1a183350286062c46389cd008200fc54a89e3026a0d9404b81210366297a09ac6db0db2048c561409381161b6c36c86dd15aa0d242b083430286231c254829f00a21b6436d8565068e0d2404580e310ae103c11d809301d61b7456a81350df605842c98595152a278c11c85e51601058657f808b82c2022a0b7c29d03ad022e027808b03ba019a045c093009e0d242b2834701c20d4c1a8808b012a25340d8409380a6011436d86d9069215941a38343067a024c42b80e301c20e141a8809504fe06c2049c05301260e1436d86d9067a156c1a4809303ce05bc4a280510dba2b5454a859304d5079e0198051081e08ec0ca805306ae1b6c36c86dd15aa01cc06d87190f061e4c0b08a950b2612941be4161870a014a049c053012605840228b890db61b6436e8ad50ac2156c1a1833d03ce161413f8a3f0c0e2ae423482938bfa3c7a0b0c6db0db201cc1718a9506920d0c2b08145118e033c36e8ad500a2058414983bc85c71b6436d8349068615840a288c70dba2b54171805081271b6436d8349068615840a288c7033e01442ad833d02de0da44a280ef01da2ae451f809300f601f45068aa703520d3424e40938db61b6436e8ad500a20d0c19a8ae905c600fc54a89e3069a3fb40494369962a2bc40688b3a85c712a4207823b032a164c02080db06fe1c643c1879280a7014c02886db0db21b7456a8a950b260152029c0530ac215941c541618692156c19e82e280a71b6c36c86dd15aa01441a4855b067a00cc02a85930b2a2a544f1805700c2017c463885703260a7c254840f00a6036c37d87170e3203ac3e287830efe1f1c0b0816b052703ac02286db0db20d0c19e894501de03b455c8a3f069a0a040d480a082c31b6c36c8553066a0d240c589cd01d61b3c2ad833d161e05bc0be817f128a0cac0b0854a80a71b6436d80510dba2b5402a859513c60774029423980e6014420786db0db21b7456a88c709520a7c0c980450d9e04ec39987c50fb6179c4418945080201f45068aa703520d3451f83691572181c5c4405380e6014436c86db0dba2b5402a8593152a16544f1805f10ae0184463804501aa08e4149805306d3220c08e429380e61b6c36c83490ab60cf41a68aa700fa05b44a24239808a1b6c36c8343067a2e241408b6d147e09845b940d5808a1b6c36c83490ab60d0c19e80eb02de0a044a280ed147d016e5c0828104ce28fa02bc0510db61b6411c823b13c6017c42b40558db61b642a983350692062c02d404f8db61b6436e8ad500a21b3c1a485650ac2154c19a8057152a102c2c984a5052600cc015818b139a2d4c5e680d5118e013c02a885713c608ec053829d156a0ff42db85e90fae1f643f583690ca9035636d86d90dba2b5425280510b26102c36785610aa60a7c0918ac3092a188c06a865486d3188c23e83ba8527014436d86d90dba2b5402b8a950b260d242b28561068e0d0c0718857028621e446340978db61b6455a8051146616f420140578aca158404b83690716025c23d85b706d2014436c86db0526215c207823b0dba2b5436783490ac2154c19a805900ae062c4f188c7139a165414e84a90bd21f5c3ec87eb0caa188c1e944038db61b6455a86df1466177c0548b5a812f1b6c36c8ab5012e0a4c42b83490ac2154c1a183350286062c46389cd014e2bb401f846f13c5025e04b805108061b6436d829310ae08ec0ca86dd15aa1b3c1a48553066a00cc02c818b13c627342ca80a70bd203643ed85998f8a1c5a149c3490aca0d1c7994097800e001436d86d900a21b742b085530b7a28cc3e981bf0062231c52f8293012d11ee2b2855306d20ff2239c23b081e035a1e9c1230777125456141818bea190a04bc49507a5011604b83490ab60cf40b5804482f72f3423b8bee808b025c36d86d90dba2b5402883490aca0d1c0228885118e06040bd83bb152a03942378857077b0ef44f141818db61b6436e8ad5008a251402883490aa60cd4013818b139a11cc54a859303010eee36c86db012e011444288c7000a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1e3f087068e071fcc381454b8f8e152a3dec7c10a951eee3df854a8eff1ef42a5477d8f76152a195c77f06551b863be832a80071b8400146f18de2000a371c6e3000503660ca80d885d31b74174417d833a05f2086c19d021911ce0ca8472910b1b5c450426d836e09b242dc19910b5220e36d89da91030aa445347e987762aba072c19d01c9038e0ce80e281c306740704169833205a20b3c19902cd05b60cc816c830f065c0c345f18dbe17c22f7c6df0bdd17b636f85ec828b066c0a2414183360502356c6db0d59199636e86648d9b1b6436646638dba198a330c6dd0cc1197e36e865e8cbb1b7432e46cb8db21b2a364c6d90d911b1e36c86c68d571b6c35546a78db61a9a022c19b00890be617982f88e8f1fa43a3478184b21dac0f641838656152c0c1878090f315ec75d48698aee15ec76047fd8ffa388242bc8571cfa15dc70248578af615cc701485386561e0c3c0484b84b207bc3b5cfcd0ed521262ba8e44908b16041f98841805e0dda41fc06b01ba027241dc2bf03d920a61ca842d100b0ecc7bc480381ba0312400c5731c5d1ffe06e80c28ffb15dc2b98e2287ff0e5c7db842e87f30ffc2a883f88fef17e42b847eb878608423f3c5f51e151f962ff85708faf008c792479b8cea3ecc3cd46ff8dfe1d22374c58d15591296374800288bb117428084a48fab1a5460144a58db61b6425247d38d5e01423e5c0d101611f2678887668f8b1344216470f8f721c3a3d9c4d1085d1ec64be80a710851b9e37380028f4b0f0c1d647a18052002a3cfc72f180518b6327862c8f2711ac14182508f231f343fb478f983611e45f94771979a301c23a8bee8eb71dc43ad8bd48f1b1b7c36d8a230b56289a3c2c335067a0b323bdc3630ef33c443a6477187a20f545e3475b879e2fa23abc55b0aa613aa3aac6af0e9f134453e47498dbe1b6c0288ac70cd629da3a2c7e10f951cfe79b83968e671abc38cc0430e2f168c0284715880e2f82386c57917e91bfe2c58a788deb1bd45a946fd956628942dd8aac8def1b6436e85610aa61bda37cc1f703d91bde24782508deb15cc5ab46eb88ee009432041b7836e1b642b6856b0db63d1a33dc6750f6e10ba2c8c4d1051311dc21741b78b22161c33d833d066a0b342c186d901721bac37a86f70d5e28640db82888def15b436e86db178207bc3a787e10ed2095c12d8f4f0c36308a37ac56d0dba1b6c5dc81ef0e9e1f843b482570aea096c30d8c188dd7161c2c880b90cf60cf419a82cd0dd61b7c36d855b0aa61bd435785bb150219a453b84e90846304c34a85028deb1b7436c80510b162a1a375c67b0b0615cc60645918cf6160c2c88c1e8d43009423e86408b23161c615833d066a0b3405c86eb0d421b7c36e8a7f0c4e290c0dd859113ad1bae02886a18bca305a342c3bb0dbe1b6453585bb14dd19ee2c185871816301c60086af00a21ec402146518eaa19d43ba87fa8c830d8c305c0030f0a1fcc37146078fe619ea2f4c2c11eb9174635785c28b2f11f41438a4c8a4f1fcc3e4450398461cbc5fc45018cde19b402144f58aea15cc3978c0e894b1174555866b1551127660683cd17a111ee605846f8ae6305a22ec6db0db229a4537866914d910ce2c58bfc880f134c1cb437f981a0df62b98c00869327a42dc89e683130d1c051833504520e342ad8553067a0b34275837d03122844534821b06fd06261c6855b0aa613ac1a480a303120f441bf898d0156284a1bec38d0ab6154c2758349014606241be821b07a209940a68a2088070f241a84401877207f41de43fd83ba06b21e9cb370772305a1decf9903d90eee2df85bd00a10dfe2698c1e86fb0b1460f436d80d608321b4c38b06a10b8e41f884b015620c214ecbe1052715cc5f2426b814e02a44b642658dbe1b644db89b50b7625aa11cca9b153216ac4fb4233864221220ffc173004202cc0018f350e19079e36f86d90b0617620ebc19101de0a6c09d418b808208cc03d86fa82ff182c2b8417d848e03820b5c5c10726058679587ce8287105c2848568826b1b5c2f4410d883e0382080c24704190356172869e808b0a9402240978a9a15441e4408b895a14cc209856880b7065403e850302c5015e0c882e100f6058a02ac5f901ce1174220405380da0eaa022c4b10281010e02180a30db61b6436e8ad500a20d242b285610ab60cf404580451572128402985930b2a2a544f1838b00be0184019805710ae231c0ca840f01b20a7c38a87d90e6204ec07580ef02d62512022c0970116010c36d86d901aa011402a8b810016009c442805b15fd015604580d5179a1b6c36c85610aa6116c5f7848f0a4d01165e686db0db201145c080e71166165a022c04518061b6c36c8343067a03ac02a40d5812e022c02180a3008a1b6c36c86dd15aa01442b285610ab6164c2ca8a9513c60e2c1a6805900be00cc02b8061154e002c42b88c7080e065414f84a901b21c6438a87830fb21f1c398813b01d611a4219843715862b3427a8804812f022c02180a30db61b6436e8ad500a20d242b285610ab60cf4035816d128a064402985930b2a2a544f1838b00be00cc02b806110ae231c207829f0952036438a87d90e6204ec07780ed01aa2ae451f834d03520402045c08b00a21b6c36c86dd15aa2a542c980528117010c01786db0db21b7456a80510692) (ReplayFast.packedGroup 6 0x15ac2ff838d157e15e47798459156209cc13b8a4906a60d5412d8e7f1d5a19e417483b3082e186412b86a30ece1db43b483c91e223cac78787cd07260e540f78d8d079612fc109806b019a1a4418882c6957f0afc73f47d98ae61f624aac01d12a91f6655b8bff180218a42ff838f071a188c2b885791de61164558827306a60d54524837905d20ecc20b8ead0c3219f4351844108760f24004846b095a022c24a87d9071614dc4018d8c949317fc22c835307060e0417484df0c3210ec3518a4895730a1c12c4ab794de18a255ac24504192ace252873902a12ac622c8a3386a606bc30e82b105d119e62ff845904e60d4c51982e90cf21862557c18701992ab6176823d06952aae2c0837295532c8c590834a8d83166c11286c0954f3e0c0f54aa58af215cc7574aa18ae6395a124c249049a0d4454ec4190be52a6e1d983d6952f15e42b98d36945716bc5154973835e06b412d81f104aa1dac0f546298c522a5c314859b12e62a523e6c0230f992a6620a8372952f15cc76c42b385661aca54ac5790ae63b6a549c5790ae6363a124c647049a09240d64a8b895a14dc2484a89883605f2541c9a10b671d4c3b688a6871f0e3c2bd85b30ae62a0c0b583cd0062384a541c21b005a358a53fc45914b1294610d8031005a35724f4c9e90f39251e0e7828304b116ce1c7857b14a2251c2d9857314fe0f347094a7f87261e5478886b71c25295623e89ae94970e4c2d685c0928f1624528857b071e15e42b9894702d60f2c1b98377173a0e14525846b18ee039c7018da9050e26ba4a3c58914a215ec31182130396073c14182a30b6615cc2bc85ff14aa2e745cd8e3d128e0dcc1bb838307020ba424285690d4618624a3c3cb07261e6479d8f1d1c051f4615f884a8b670ecc52a835482d705ac2d285b30b8207ac37987d0871f251c1c78a6f8bfe3f022d3c01f0b4d29ae10981ee94d33cec25246878bfe110421f847f09bd0bae348868705d61ab251fc2a70cc10e3e1c7857b1c62166c2c1838f147d1f361e787cc94cf07b452fc76b04ad29761ca8a5987660d5252ac5730af2116471e4a518ae615ec1c78e2c8f9b1f341af4a4f829a02ca526c45906a5292e2ff8383070238f45cd845909be1102524c4850ad128fe3728a3d8af238ca51dc0e708ae110251bc5ff01ce116c44e8441069e11fc1c084de946710ec29a8353095a125226fc4d909be15a2516c45906a926d62ff84429283007400784a48b4f006c6ae438f8af60e3c2d389010af625041c785a7076615cc709835106aa0de422289b506b50e3e23c890108f225042bd83b9076600c42c48573071e0f5c67982130436072c0e78d6305460794035824b048a0272512c3971f6e10b2510c5731c79286e14781c8941b15e46b44a098b361b92502c4cf07fd27e6387875293db1eac21545a788ea15cc709416b872605ac3ce85a713d31bcc0f549e7870a0d4a346c38106e50e3e1d985b30b4a07ac3a687530a4e1eb41c785c08d171a342b7868a93c7086c0f5435b879a0d6a4f0c01111e9277e1e581710199277625f839693b70d4c1a884ab0a1a15a24ecc7ad0f05275e1bc844506a5274600986ec871f0e3c1aa8445084d273e1788882939b0dec1b049a18f5a3cac445c4cf105118a62b9862913423ab473f8475111527263a981ea938b008c1e78f23072526de1a8835506f211141b089b59ed210aa4d0c6291cfe25042c489a1118d26be09b800f003a268e09887270949268623583770796197c4cec4cf072d266e00d86ec93331bb43b68254932b003c37846298c5226044b44629928218a42c18981132a11d4463499785460a3a4cac5791d5d26062cd89738b061b924b5c2731fb518a6450862912d315e474046298b06231c450895f0b0611ac1ba87f10c8e0f2c31483930cbf1e643ce8f3b0de6229a314c5830c4625a414186290c56073c0e685d703b6197c2d28ad092d30f2c3dc49678836038a4afc5830442256e0ec81ca92b30f1c1aa4955801e1bb24a0c941128f15cc2bd8e3a928315cc4a04945882a09342f949418b36160c2bd894092870a0c0e749418af215c42fb8e3c925f0e5c495c46b07960dda490c4cf06e60dd41e5846b07fd240626788f78f063edc1ca48f5803a1bb2473c2270395231e2678783057e1ea47a58f0f05061c1e0f78213039d021600d80d1001a1b9c383808491870afc3c048b3804a0d82453c2bf110d22862cd85810dc922363ae88149117133c15f87830f523c3c3cb81ed0b660e52443c1ed04ae1fce0f887e184b606c23ecc023079e3e941b047cd87261f1e1bc877587660d42303c6070dc503ee011877481e7000407d80f3027f095409f81308f830e1401580648f7f0ee41c947b9899e0afc1cb82590ede1e723c1c4cf085d1dd61e783628a8b0ecc396440d860a15120c5c40d03151c8e0c88fa08d6f00947b844f18e4613c20ebc4a303ad035636980d48caf1b5432b46558daa19520b1c19102c51ad636886b48d671b4435b46b18da21ac2329c6d10d65065636a865281b7065406d40d7832a035a2f5c6d70bd504ee0c9813a8d3b1b4c34e469f8da61a7a2f3c6d70bcd1d8e3c187628de31dd4378476f8eea1dba39ec7750e791cae3ba872a8e131dd438447058eea1c1239dc7b90e751ca63dc87288ebf1f643af47398f9a1ce238fc7cd0e3d)) (q (ReplayFast.packedGroup 6 0x3c3c26a875a8f3f06d408581b706e60e1457f837708d61b742b083430846013c22d8b5f180e3ef458e81370c4e22fa3bac29d06d21dd41ca436997fa0a74266836917dd1c5638a8775853a199c2ad85530f321e743c886f3081213945f784cd058a1d6e5fe8667067a0cd433981ed0b560b243a4440997fa0da62bc879e85270b140f7426d826e22b2085c5650aa609b41fb8293036a2ff41b481fd164e042c78a4369852615942a983f507ee253c2cd8c0b053a0f2c1b484091e5a11761608bb488132ff40da829d07723c545934369852615942a983f507ee253c2cd8c0b053a089c1e581b5058a3cb41d98009036e072c2b2856106a20e2c02f8f8f018509b614981b5053a10244a5826d001211743ad8c010eea0da410981eb13d21d341d98f1106a20de458943698aca158419e80c70692040406e888f06d11dd66008bfd068e0cd45a9822904361dd23adc59b03cd11761498c0b0eae1e1422e426d929610241498bfd036a0a7436f86db0aca156c1a3833d0eb608244fe89fb0b5227d44f483c9042627fc78a826d1801252e1498bcd053a1b7c36c894b079e177c1138b528eb710241498bcd036a0a740db8347067a0cd43ad83fd145208341098f1516a608a41e789ae8eb70a4c5e681b5053a15942b0855b07160d441d983c91e2a2d4c3ad83cf042627a2204c29317fa2f340da829d068e0cd40f8840903fa2c9c1fe810b1e2a2d4c3ad83cf042608a44d7cb6503ce166c605410b85262f340f8840907fa2bfc00f85650ac20e2c0d8855b06a626bc222810b17de2e04234800f0c1e1bc45a187af0ee210aa4d7c343067a1cbc073827e914b116c1aa47758dbe1b6c51389e90b52288a0dac1b503e20a742b28561006200a40168293179a0e2c5a983cf0eb6084c3ba89e88eb70a4c5e6829d16a60f3c5fe85650ac20e2c1368c01114a0d420dac5650aa62d8c016803105260fdc5b981ad036a2d4c5fe826d0eb626bc6004b7380620a4c2048b63805a00c414e81b70dba1b642b2855305260fdc5b1826d03ce084c0df856f03d619143a68b53179a301c78883cf0d6d2d8e1498b6318012db62fd8b3a96d329ec0a3893e96cb134c1628f8084731b7c36d823896c715942a98347066a0fec114834896bf2e0422d8bee969704f43dd4b47806207325a1c1b70dba1b642b085531e1910262048bfc962b084c0664ae980a216a402147d580a2010c2f287d48cf71abc33d470f8e1e02ca562c9f901652a464c58979024a21c2508c68514211e9603687a4951f16b42d58a64951b082404c48a58aca0d1c19a82290aa60fec45289af84361e32490c3790b1d22961d9884d843627a2374cc1b009e2fca149c5730525163e1e78023091b3c841c9446f8bca0f3454642939e5e0a4c2b98bd10e5e11bc0c08bb70e5e2fc40db848d0032231a0c0c1b70dba1b642358181109912363978bf10dba1b6c4db83b3069a23dc30c84cd0bee305a237c5730e5e2fc423786df0dba15842a98bb7114a12344268a8f0b162a4224ecb15135e2ba2237c1b70dbe1b642b28553124211bc24e859b0bb2253c1fb449d9242163c2b2855307ea0a4c374857309391ba636f86dd0dd111be562846e967f00c41ba4b3b836e166c2b849218ae60de427a8be5006206dc4908bf0914b06dc2ba8c0f114a0d4a598c5fb09212cbe2ad833d00d605b2595c02903ba01a2591c6af18312b162c686df0dba1b6c562858f159d2b162c680510cce19a436f86dd0ab6154c27a858f09ca2b12590c1a904112c7657f89af17012c4e5e6802506bd2c3e2ad8553086213924f4c9e907252b2e36e86db159619ac53c4b0982e602ca580cbef1e962ed2578c1b70dbe1b641f285d88ca319440f74aed8f221d4250ec02b06e92856449877e914b111445246fd943a1b7c36e86d90df9284650886df0db2285450c4adf97f21abc5fd4a158b722852518cc0b0d5e301a409c343066a0a3a0c4c18916c91c16382878a86931b7c36c83488e971d2c4094a2983ba2b7a50ec3bb0dbe1b7436c8a290b7228c24f5c5b914390d264ff834913d527fe1dd86df0db227ec2dd89fe95bf00a40e54add85821e0256dc01f156d2b560b4816d05de0462569c50709d52b46037800a959b0bcc10649ad848617c2494c9ad028e24a2563c031039d2b0e1148031047e073255fc38306a52ade305835e956303340628a4b848203924a1c213128528ce1e6839282d70f340b5474585420a3a384c315051d021e1c78623010e1c2454a85f70e8a03a24d0c1ad035e07c412d8a668e13021c2b98579071e292c74087090bee188c519846701d11d16233827914651c2613c80e88cbf11e44d74087862229242b9838f0c46002c0438d83152a01ac69381fd077239c432f82bf072607b43c083cd0ea20a0c7518f3b0b12095c4b581cf039a096c11f87450361021e1c7800b062229242b985790c46292c4d081db03ba076455884cf1d02021c6b981fd00d63412043c2791ae636ec644806b001e34141dc8159072a021c384879c95633a040d8874500d635ca4d0c1ad03e226843a987e303d6084c0e3828308f228142df862e94972a0c1c74a4987a21f6610d816a8e8b17dc0d4820d0d4a187c30d845f0cc51a8e34e8893093119e63a287971e1e0f4410d8a4b03d518a67c181ec86232adc314838f0c461f642b98bff036e) (ReplayFast.packedGroup 6 0xdf2027c1b70ae211ec02781390cd21c5a09cc04308f6013c28080910dbe1b6c19e833505922a042dc8a6d07361694532410b8bca28c2027c579067a0cd4164847b036e1b7436d86d9009e190c08586190c36111412d813917820b047ac850282731c543578179012206dc36c8571073e117453e404f809e15cc37f410b88f61ccc611404f9eaa1b740db86d90c8a0a0c235847b0216013c2b982c51601042e2b085530e5e123a06bc3e7076102f60fe81ea81231b7436d8091017a223c06b8ac1021618944a3410b8122035c36e86db1f1e272c44780bd15820d1c19e877503121b7c56785ad141608341a48b3b066a01ac0448239045221545ad80a5145d035e0c483b302160f5c44786dd012202f436f81890eea16a455e8347067a16d4503820d06922cec0da856106863ef406b8139160a08e43128f148273064c36e80910dbe06243ba85a9053a0edc1da8ae906d21b3c09c8f8f138e04842048a570c46204a204c52906161e8a06bc6df0dba1b6c46085a9118902f63ba818915d202f4315862301221b7436d8343066a035c2d4828f14b5035e3ba818915d202f4315862301221b7c36e8343066a0a3c52b40bf9e2a083205ec46b03120ecc048877506d2042c36f86dd0ac20d0c05e849f08da02fc0278c2b07ae1bd46038fbd0bca230205fcbfb0dfa2fe205ec36908d6102408581b5036e0ddc3ba818915d2148c14e83b707720ed404886dd0db61b3c2b285530eba1ef440a88b90d621ad42db832506160c241fd80a301ae02f42d48a2f017e215205ec6df0dba271c05e885088132b8c37e8ae083131dd444781890dea102423586fd1ef6223c08581890dea102423586fd0f1e22843ba847915291bf60db86dd0db2085a37ac4230bfe2cec4fd440983120a74204890117e510260da888f1f1e024408581b70dba15842a98343066a2db4248828f06ea26f4529838502423ef445e41898aca156c0c483c9111e024414e8775036a1b742a982391e2a1bd42f286250812139c5f786fd099e2aea37ec775021615942ad81890dea15841a181b5036e223c1e482391e2a17943128375070a3ef47c78091053a1b742a984e717de133c45f812313811bd62b2855b031206d41e4888f04723c547c780910dbe1b744e386250122042c0da81b70dbe1b742b0834306ea2af41c281231f7a2302312c6db0db2156c2a9833d066a253c21c89f6869315842a985ff166108e62db80910aca154c1a3833507f608a437e418981221b7c36e8a9f0eea1b6c2d18aa2825b2504393812c81233e3c38c810b036a0a740db85650aa60d0c19a89f501220d2411c89470c4a013c147818913ee10e41bb83cb07f6073c10980bf013602641d981f113d11ba646e812110c5189e468812310b9189638c8f8f13ea02441a486e904730da436e86d90eae189c5fd862504721e4c1b48bfb0eae0a7408581b5036e08e4235837707961ee45e14239853a133c3ba810b036a15941a3842f140a24043d483cb07662a6c787809b0472038c58a81ea8c4b0da45fd829d021606d40db85610aa6124461583770c4a0f2c50246278f0a0da4085804f1856189c085804f06d21dd436f86db06860cd405c828f1786291452185ab0f01127649289a9028e29821a4c9f51f1e0d240488947093a1ba619e855b0db61b642a98335129d12764fb85650ab60f4e1e483bb886e0d52048c9f51f1e1c640488349068e0cf410685650ab60f243ba810b053a1b6c36c85531e321a2c273804f07a60ee459a83550c4a0eea1e9c6df0db60f4c24e8a8f14c5127636f86db125216ac4d58147124d0f4e4f788f1028e25821ddc5650ab60f243ba810b053a0ee459a83d708b6189c24e434986d22cdc14e83d30ab6154c275856507921dd41a3833d066a0834166875b03fa09940a689ee812302440c4888e84cb232c4b2814b12b9062636d86d90ab6154c19e8335167617fc4a7409180d60a743ba810b036a062413280910dd109960c485530db61b642ad833d066a108c4a741898aca154c1fd836903120a72048c10b036a06dc2b2806b0aa60fec1bb83350dba1b6c36c833d012217dc30c894b0ab6154c049c43109cd02460358347066a08a42b2855307f63e3c38c809301220d2413281730de90d263ba86df0db60eec2dc8a2b13d5024e1a38335045215942a983fb02160a741a4878d07a22d3c02780928f1b0d1c19a82290aca154c1fd87750f1a16c43f449f5821606d40db85650ab6154c19e888f13ea2cbc4fb885b011e139c2ff8b3b07f60ddc218835493f70a743ba810b036a1ba24fbc6db0db20cf419a894a8dd30c4437449eb8dbe0eec4f549f5911e06d436d86d90ab6154c19e87591e321a2c27389af81ce002a4a7c4e712970b1c345488f86d2223c3ba4947836a002a447c57318151c6638c87748fa717945f947758eea2fc427a8bfc8f3f084c4a347758eea0a745418bb68eeb2e842bb8bfc82f32ba40bc475b8dbe1b6c11c89f7140616a4500423983e21b7c36d8f0904711c562f287d28dff28c438c436986d20a7437f84cd0ae613d45f846ff86d2199c2ad85530dfe13d427246ff86d215cc1b486ff05822eda37fc6670dba0cf419a82c90dfd109e26a8f0f03da16d433943698cce042c0da81b717fa1c541e5837708d60da43ba83b315d20d542228b0f0f3e2fbc16284270f52))) (q (q (ReplayFast.packedGroup 6 0xeda301c2ab0222051625b81448b83086c2e044a18942180c0ca48e7855a18543324247848e0392462c45f08c605e2460c7f10ab62aaa45fc37508260dda45ecac503dd1d063d984d10e8122d61d784110761225e28483c8911f0e1450e487780360f4439f486b8f3a0e5a42ec7690f52095c216825b088a046a42ac619055a187a428c3c307550bae2cf82ea88af10442ff82d10bfe26d422b8440907f16741d847b7885a1edc339481d83ca0732409c4790cf51fa635d886a8fcf15cc59447d5833a065c3e9c02d01891f0e23c8f4a8f47065c0cd8877024a26c23c9c19d032e1e3e01783e701891e360ce819901311e165f1857317bd1dd6388870a8ee30b9434e475b8ac615542c3858909291d5e5348258854b0a940e640cb85520a840e640938a0e14ac04940c981920014065474f80c601a420f817c841f20cc090881c8417082c19c820e8e93008c1e786408e670a840d744978476103c09a4493892e153c249472f87860d4238cc4b309560dd238bc589006213b4275852d090a0dda101c203040a02e238ac06f07ce0eb2387c3650d0e0d4428683528e1b0ddc2ee85df0b360d2a323c60d153217c220ac647153217ca121c243082a183423d46ff805a160c47346fd8b0e22c237bc47708551bd62c1802903ba0ff4514895f035e089436e80428dbf1c3c3e746dd80521b7415581ae8dbb018c0868b2a8d9f1b3c36dc6db07a20f5472946db9cd20f3c72d44338b0610ca36cc6ab0c3d1b3e6bb8d6d079a35ba358c4b9096a0d4a348c68b0d2217dc35645e38bb2178c12185f28d4714ac0bc84ad0f851a1e045853306a612ac0bc468586aa0ebc1a884b30a5a141c20981788ab714ac2ad464f899a289231fca150d3918e60d882a90359078e0f181ae8c571cf43ce447b806211ea312c0d10095183620e85f08bdb07742ed45e1805a160c11381ce8bb706b417681ae8ba300c41bb45b5812e16d22dcc4cd085d16d620883fa8b5f191432684af0cc916b629c86ca8b4b1624563404d826e01321ffc4cd07fd15a623a8a048acb0bd405c456189c626d22adc4ad0285154e1e883968a930f041c181788a7b14ec29e85e28a07134c33a4501833a066c01481dd00c513d60ce819702e620ca26fc19d032e066c45a881d014e21ea20ac4150b9626b223dc58906e511b620e85ec88bb14dc0c24457895614cc0bc44338bb6178c4a281ca8863138c1d7440980d6037441f809b076f0bcc3ac43b5895e198a1d3c4ab086212421bfc5430a8e152433583010d450ac6158866485330a643028194869714d41a5437d819614dc1b4c317030d0d2e18c863f0d910d2617a86aa868f093c07243438dca1ab219ec60d05e215c42cd86aa866b17ec7d342d18a12143422042cf813e026c12380e282cb155c0b28457053b046c08b82ab1f790a460108f7d040e02cc49581328087010c5564239808628da0f3c04313b506de0218686836b010c26f41438086050a045c04301150606021829082f3010c2b440b980860d2a027c2cf065a0b42021c0431ea6013a048c173050e25f2027c0910086167c7a6404381720244027856f00862bc40bc8573179a05e4048804f0ade010c0f383ed1e8205e4027856f0dbe1b640db80430bb6084c0f383cb01222bc401181ef0e9a3c441b185790ae6300c2fa872f0ee105e6027856f0dbe1b640db80430bb6084c04881e707da0f2c5788bd116ae008c0f7874d1e220d8c5fe84f50aea0604607410b80460d7a028c02907fa077404a806680870cf419a82c90216010c028847b0dba1b642d18bb7058205e20bdc4bf07960ec2085c47b0dbe1b7436d833d066a0b240bd8bb70582042c54084331509042e0bd847b009e06d45db82c1021617d4607833d066a0b24211855b0aa619a47ad84e9159505ee19e8335059211ec11c817b0cd6024436f8347067a16c42d789f314c60f0c10642398b4605ee02781b502f617d42bc85e082f708e419e8335009e06d4164810b0846024436f86db068e2a042dd85b90bca285c536822907ce1bdc31c817b14e908e602787e7036b0dfc23d86af0686304a085c04f08f60d240da85f90bfa08e40858c0d0d5e304a11ccb231845042e1a4804f036a17f423d823905820cf419a82c90dbe1b7436d8695150a2a040858f63183508e611c8bb8836b0d240278bf1053a06d21a4c04f08f6010c1a485f50bfa2fd434a8bf08693013c23d834917fa30045f785f90fa90d2619e833505920144027847b0dba1b641a485f906d22edc6078c130582193c5434369808601442f2869518310d263e98bf0868715cc518429d8bea1c3211cc6af178106d656f8bf283272da44e141898292247a027c091036e013c05dc59d0ae1013e027847b036e1b7436c855b0aa60cf419a80bb0f0a2edc16081890326225c3218187087209f40738758832711ec36c855b0aa62fc4274874e8313013c23d8c0d0f0a2edc16081b70ae21b7436c86af1826191414182590ed23c3c0f780910dbe1b6c34285bb074a2a043348748817702ec0278c0d08f602441a3833d066a2edc16482c1142221fc114417988662a1a05dc04f181a02440db8bb70ae20e9c0bc821b01762d5a0bcc3cb02f104e609c8a1682f3013c23d82c1036e1b7436c81ef10961d3414185270c8a17446094139943219a4509404f836e15c402780910b3a) (ReplayFast.packedGroup 6 0x2b5c337405b8cd20a6c0ce8197028e20d411b803f05ae06342b383450da20c0415d88530656056440b859901b6150420786b3137e16dc2f84035832e08bc0a3819d106a19a409c818d03320cec2ae805b006a0c8c14a829f052e25fc4e089770dc226fc20782b704fa0af431186351376148c35a88150eba21f416ac6130d590af62b183410cc50ade2b183410c66198a01ac22f028e065c01a82fd05f625b40d9897e8567168c60a40d58ace0d142e485f0806b08bc0a3819d032e20d401a80578476015a01ac22f028e016c0cb82d70272158c0c68853101200d44bb80d513820ac4300861310fa0a2634e89c281ab08bc0a38197031a016c16b86e1137e214c40487ef0676157406a86ad0c020aca01ac18d045e051c02d82d70e161c4433480ed006a04ea06ac22f05ae051c09c8197033221f44e180d50d3a18142d5860112ee2204132426f82b2036a02dc1970dae015e37089be806b065c11781470ace0d1401a86d70be626fa01ac22f032e051c334819d106a00d401b86f10f5e01044cf80ed04b60b5c0c6819910a60cac3da83a300b6127402b834d1371015e02d819d032e06642b3855d0336111427f811d00ae058c039808507922ce4037878f08920a245ba422f8cd20d040ce8197031a066419d855d068a066c46f882705fe08bc49f86ad0c020adc3098611120a047449882d3052e03d42518ad9057623b4370893b04761c2c3888773027609bc019819f03c90aee01f82370eea04ea15bc55d06760664117893f0d5a065c46f82ff0cd2159c1a2893d0be624ec15d82d505a60adc4798905057a23b42ca8bb2857b0cec1a28b20857706640ce8827047612a414f86d50c02063442987ef0567162c32b422f832e066446f82ff0cd20b6415d893d0d260a7c254822f0d161b4c0cc819d104e15540c68567068a0ccc2f9893b0476103c42987ef056619547cf86230b6e1b32159c199068a159c2f9858b127508be3698199033a209c0cb88df027215540c68567068a0ccc60a82bd0d9209f4294822f0be624ec11d85e5056508be0cb819911be14a4369819d104e0634117893b0476103c42981830fde1a6432b422f832e066446f85290da60674413818d0ace0d142f885b70d66204440a8817027a214c32b822f0d3223fc3ae85cb080a24b215ec623027230543698199033a209c0cb818d0ace0d142f98c09127608ec2c985a910a6248c24e87ef09420d3449842bb85b21b4c34981970332237c17f819d104e19a409c8563068206342b3834505761a2c13e8c150be6198c3328c091276188c30085e50476194c40788171126214c34e829709fa241430a893085771a4c2b1855506820ccc15d86cd0d9219842cd85f70d1d0aee0cb819911be19a43198121121904e62aa81990666199c09c86c9057618cc31882bd098a19a42658147126604ac48644cb832e25fc09289ba898b065c0cd855d0676199c355819d031a06642b38345131a211c53d8919115a29cc52086d30a0a0b9424f8525052a0c0c2f98a770476103c0c142bd8cce157419d86ab032e066c15e8325098a052454844c5832e066446983278242242215ec19703320c9a15dc1390aba0cec33386ab032e066415d82bd064f05340a5866d11c90af6333855506661b2431186cb033a06643ee82bd098a0c9c0a48823081e101448d85c71225131619284a9053e157419d86670d56062436984cb098a06740c681990ace0d143ae87ed0be6065434b81830bce0524411823b1235179e0ce8197105a08ec4c742bd8aba0cec33386ab03120c942aa83330d9616dc36486230bce0af23eec197033226440a4891c8313065c0cc81888bcf06740cc832702920c1c41188f9081e172448d4327833a065c416840f080a263c2e38986864b065c0cc819b10be052443842bd864a0c8c19384cb098a065c0c681990ace0d14254875d0fda1f6c2f981950d2a179c4c7814912350aee3338555066604e436585b70d92188c2ae833b0d5606740cb818d0ace0d140cd85f310ca0aec4c6884714f622b453c8a770da60b9414f84a90476103c3ee817510a50aee0ce8197031a0aec15e8669028e27044e18835111a26fa432c19d031a06640cd8919127e24f4413886512760aec15e888d8da60a7c254823b081e214c3eec7ef0fba065434a85e690fb051c28289c28cd3065c0cc819b10fa051c43241938daa0a7c2548b4b0ca904e62ae833b0cce1aac0ce81970332159c1a2827d032619a44238139111a08ec4a2488d833224642ae833b0cce1aac53d850505ca065c4c6852906161b440c68567068a223442988170d72188c49489458be629da494c18d033622b40ce88470ac60d0420781830952198c53c488d832e2634294830b033622b40ce88470da2158c1a0818d052a0a7c14b8a4114f228e43708a77081e198c47386230c6a29c435c8a7309362232370c567068a17ca09cc55d0676199c3558197033209f40c98669123229ec172898d0616067442386d10ace0d142db85f114ee16ec11d840f0272066c456819d108e065c4c6818d068a0ccc11480a3024229040d989d5007e0a6c337c0d911721b820c9c197033219bc33581928cd3065c0cc8669031306244c94105820a0502493c3c30f4a0ebc38a818106a124961e6835306aa0de41d98fa506b523c61a2833b03320674546450b8a16)) (q (ReplayFast.packedGroup 6 0xcec35585f70cee15c202cc03500ae05340cc819702961554199851b0a3e1324263851d11ba09f446c815f033200d402b814b029a065c28e88d90a3e09f419d855d0ba6016416c82d311ca233c19e86ac80b3015c01a814d0296065c0cc851f04fa147446c85d7119a0bf42e985b70336216428d88dd01aa238c14f819d103e1b84470840f0476158c0c685671f3e164c2ca88d511920d941c5817500b20d2c0e74057833a065c2b3834500ae20b40ae86e1006a0c9402d87dd095206340cb819900ae234c27c815b01da09f428f875d0fb61fb414f819d105a263c09a86570af2221209ac19700ae00d402d87dd0b16263a076c035064a016c3ee81970332015c46984f90aaa06342b38345066603b409a85f10d9a263c311858b032504d62b383450be6065c02b85b702b600d4192805b0fba12a40cc88d309f20634076875d0fb6263c2f3858b026903b601a805b0fba065c02b85550666146c26484c70a3a262c4c380ed131e05bc2e685d302ee05d436486370ae105d635d817482ef065c1b283e51306164c5ef41758ac6155424a416f8aaa0ccc0afc6cd0d9618ec31b815f0b3e15c20afc5550ace0fd42448bdc81db159c1a285c70be1016e0ad819700ae00d40cc815f01da016c28d851f1316035413e415b832e015c2b383450dae056a076c19700ae06644698035064a158c1a084a3093e129c4c4898b1306035413e86e10bce05bc331866511ce18d4308897112f2062416f80ed052e0c14391416f832e0674416819911a601f41a6898482bf065c0ce882d0ace0d140aec40f02b5016e01a81970332015c46984f9031a1d743bf88070eee016a0adc5f3131d016e01a81970332015c46984f9064a04e42b1834100b61804332405b832e0664469833b0aba1dc44c986ad0c222624077844e80af00d4192819d032e06340cc833b0aba066c0a485211046015c13e86d10dc2246c207805b0d561ab434886010b3e056c3ee86110c262454481811d09e6128c07a877f16f21ddc267844a82b7066401a81490dc2246c290819700ae09f4368819d1046103c2ae833b00b61ab430086ab0d22167c192829f0952162c0c68bdf0cae130c5a5405b80b6066401a81490dc2246c02b81390d1604ee60a8c1d0bca302202dc19d033200d40a488230dc2246c207819700ae09f436881750a420c9409c85630682063419d855d0b6e1acc40a80d90d56062427b875d09521f7402d866481b30cec2ae859b0d21016e300880f112620540c6819909ee1a743ae82df0946240c30a891480af066401a81490ace0d1402b85f31235015e0ba8199006a0524192805701b204ec2db819d0332052441188f9014a103c11d86d70a420c940c684a900b61d743b0821c80b706640ce81970676157427b84f30982247c48a86ab0d5a19dc02d85d3019211645a640d9806a05240cc85550666036202bc035029215540cc833300ae036636686cb0c4603643ee815b09ee247c33b805b0c7618f448b812b1211056e01a832509520a7c0ce81990292208c207823b0dae05d4290818d067615741a2819303061d742ca87ed11d2065430086ad0312202c16f8b21120503660cc814901b20c9202bc19d033205244118521064a16dc2e785d50bae244c053805b00ae04ee3ee80d9856e0c9a02bc4a900ad016e0cc833b0aba13dc279891f122a05fc3564057833a0664411840f04761b5c2b1818d0ace1d743be854b0fb63e6c34d813507b203642c9835700660e2c4884035806a159c1a28945033600d4456805714f212a414f805b033224640ce8847032e26341a0818d068a08ec207815f02760b74170815b02ba28e44f886fb006600fc7f289d482bf065c0ba898c827705dc207823b03060cac0af859902e611ca02bc05b006a066c4568199033a211c0cb898d0272158c0b7805705360a5414b89d5148228e437082b714ee09f420785290562066c45681991232065c4c6818d0c0218543098a7116d213fc251863e80b700d40cb898d0272066419d85670aba0d1436b86d10da62b9453b827d16d219dc2f885c50685015e01a819f02de015c0cd88ad033224640ce8847032e263409c856306820634195849912a2224c09d89d5007e075c538805b0cc904ee01a819f02de015c0ce884702721b8409d840f14ed067e0cb898d03320c2c181827d056e29020b7c199006a24640cb898d0676157416e82e514720b545b4413b833622b40cc8919032e26342b1818d0932224c158805b14e213fc25181770305016e300861116d2141434e4057833a211c11d86e114ed00d609c819d032e06340cc8669045e051c16b8835006a14fc2a385430946127c25489b91376270402d80d504fa04ec0b7805710a505be2b1819705360a5c4ab89770c2a0ac209dc5630682065c40b88090d6a188c33086010c220a2206ac563068218c4331405b832e066417d830112fe0adc13e4035832e08bc0a3819d106a0b5c3348139068206340cc833b006a255c01f82370536016c13e80d5137e1b5c207826b05f625fc15b89c10b2a04ec37d80db01d603b43898977027a1d1c32b816f0c02067c140413b853608dc01f819703320cec1a2807300f60564132813b04221cc40cf81d502dd09ae14d8237007e0cac15d859904dd03560ce8197106a06342b383450be2171c06a89b3019225b4202826b05fa) (q (ReplayFast.packedGroup 6 0x1d0a1bec84507e6089c2f086ff0b8a12a41be45c5908a0fcc11385e10dfe0df402f83728b771ce40aa45ad88f20a1c316842b0f5a1f8a2cac3b10b2a0eb22d4c1f91075168e3248599863216b22cac39908f6156c0c64483850e015a236c48306e9093e29e818680cf17bc236824f049a019a2c9c3cf094621aa153c2a70cc9162e1e787d68a9b084c4ef454b879603322a4c4770f05151e0fc85408a871ab43444541857e20ec3b58f3e8a7f05c440145218266053412c451f858207ba28ec3590f05146e6d480e71c59143e012860b076d14166d280e71c3d13f60fe81ec899305cc26444f98a76061a09ac267026913de1db8f690ded13ce38d876489870cd415f84c289df018c0868068898b0de426244ed82aa1cec3b644cb84c60bf2264c47d0265131e01283d5043605cc45e44c5819e019a261c75303d9024623e80908983008c37642a3839e0a8c0e544a9849611ca253c2c30e81128e01186f08943077437f417b8f161ebc0bd449f88ee3dac1db449d88ee21d224bc47506c111ce0e581cf0546079222bc287115d113e13180fc8863009421842b1899e0ac20bac17500cd112e1d18062809304dc024444991061a3a210c0070012108221ac477004a0d8a218c47708533dcc37b442181ba3cc4062840d8636061a202c0250f561bda1ecc4cf0de21ebc21443b788ee22ca1d3c47506c50e8e5bd81410976019a1cec54d0aae123a04cc099013a14543ac437f88d606321b2c379079611ea04fc09912ce027a1a5c2ad0cc90d2615584b11f790d1e0ab8152868708840e4432385de0bb4191833905de0bb40718098867b11dc0128f6c866b0094376432b8d2a19ca193c3cb03190c9601286068647027c20d8098860b073c4cb81ca86070edc04e42ff861a0bfa180c32d06720cdc147881c85ff0c3c2d242fd857e095a17dca3512de048c44d412185f625d4090889e85f704ac092886c85cb066c0cc811485c3084c0e442df890205e216ec4cf07290b667b3813085af0f941d888c107590b56283850d075d05ee1b1817b085d0b4e27181d708ae0ec215ec4cf1e710aee16184d11e950ae62748034856f156c1d842b382ae07c404f42b18f5610b214fc6d108190a6e03689268533077436e42978b021c3214ac5010de90a261c0854884df1a141d6418b894e062a0afc41102bd09ae151873284cb166c19a4105896e041211dc46706a508de2cd87e8845f01b442842118a560e9a0ebc59f086107562c186c0833f00ac1ce4195896a239a0c9c06f0f2506362c485d08313162459f418389720ac20bfc421068d05de289834882eb0abc0a0416f85ea143c355415f88260d420aec4ef0a9a13b20adc47d06c104f66bc8d8d079a35f209dc56b02730efc1a88413075904d607f871b000503b623b8a0481b701b41d740d98b0e15c206ac57f0741016e2fe8fa280b30d1419985830451015e357862e807f0f4442640358ac60d040ce8197031a066419d855d033604e401a8057029a052c42c881f0dc2238436b840f00b200fc2db805b04fa036418086ab0d662394407843509ee0b64449877d0d3a12a4300866511c5016e01f85b700b2066401a8057029a06740cb814b103e1b84470840f0dae063419d855d01aa160c02d84970fb61d7427b84f311ca236c35586ad0cee05fa02dc03500ae05340a580d5007e01640cc819d032e207c37088e1081e1b5c09c85630682063419d855d00b6188c35d86ab182a239427b82d90b561dfc3dd8265112604f434e86010cca238c2ca829911922204467405b8332065c2b183410cc6162c471403f832e066401a8057029a052c0cd88590aaa0ccc01f805b0d9a18ec31e88dd024a234202dc03f0ad6066401a8057029a065c0a586e111c204e419d855d0d2204ea01fc059033200d402b814d033a065c0a5881f0dc22384207823b0dae066c42c81390676157402d86ad11ca13dc16c803f04fa1a2c1808c150b52235c06d84a3094e236c1a688d481b7065c0cd819910b2158c0c6877d030610d414a829f0d6a23444718623147d00fe0cc803500ae05340cb814b01da233c2ae833b0d5a239416c84f700b2067440f86e111c2103c11d86d70336216409c8555031a159c1a283330d9a1b2c06a85fb0d1e1dfc3de859f112622e434f85a90b56235c13283c9041201cc0d480db007e2322076c057032e00d40a6814b0332157419d86ad11ca0b6427b8059033a207c37088e1081e08ec36b819b10b215540c68333052e03b4366862301aa1eec0c1813d05f60a6446882b711c503560cc81970336216424f84a911ba035447140ed806a015c0a681970332052c2ae833b0d5a239437088e102721a2c159405b80b2066401a8057029a06740cb814b103e1b84470840f04761b5c0cd885902720634300805b11ca13dc16c869d100e1d74251849f0952236c46e88e30c2a0354467827d052e0dfa02dc059033200d402b814d033a065c0a5881f0dc22384207823b0dae066c42c818d0676157435585f700b6184c30b88e311b615c414f84a909e619dc3ae827d06020ae4195405b8aba0cec3558059033200d402b814d033a065c0a5881f0dc2238411d86d70336216409c818d0ace0d1419988cf05a60a5c02d827d0d220c042cf832b10a6166440b86b30b76233411480a308e601cc1e4820d11ae01fc132405b8aba) (ReplayFast.packedGroup 6 0xe5c3ce86f3006207c40ce8197017e0024061821303d50b262fe85fb0591016641a805906760d141b6884d0bfe0164016820903e20d040ce819703320cec1a283330336208c06180c5058e162405f8213079600d42b8828f0872039c21b820d0cfa073404d87e903520ecc09089e9175e2de41318bea817f00b419d8345017d13d623b847d17ed0d8657c813716f1016641a8341068a0ccc14780590b121694114859b10b101661998341051e20d40f885630aaa159c1a283f7092a21d4109822900b2166c3f28871041214040128361175e2bd45a08bbf079e11f427a80390c810d86104850103e20d845858b6117ee07ac23b84f50ea600e419a4361804a14040ce819703360a1c23e859706c2228c42187b10dc600dc57548718ac6155424a833306820a3c0ce8197175a2d145ed8bc517920a1c23c87b110e121d6104850110fa21d4426487d8ac6159c1c58555092a0ccc1a0828f10fa2bac5a08b6116a20a1c23e837b148d21f643e83cf15f222061198bde90fb15542b383f70ac6125443e833306820a3c1198bb30b2e301243ec33306820a3c57a8597161521d62b1856707162f2c1a984590aea2f5a1b0c5011e2221d4575801f06c20dec5a848758a02008c07d836115f20dec5ef42338ac615542b3835706f60fdc1c5823290e31e040f582b50ea600d479589dc90db003c435c7030dc52196132883490bf096c17d485390be2f144298bd290bf0f3c1ea8be690b31f94426460b832e066447e80a511b11396305810a8593155419d855d06660b242728034909b15542ae884c8f4705cc0cb87a312f5214e1e683d11689214641a85550aba17fc426c4e7102d20d62aa855d09d620d2104c33b068a08223f5c33b068a1faa420cb170aee2c92119c19d032e08ca41ec4e3102920d601a833b06660b32416cf8304610c865e78573179508ce1908233107a02ac4174233833a065c11948238aaa06740cb8567005a030c062822707e9207625f82b50069205e19d8333102b0b1c01a45d78f5a3cac00385d6902311944ac8abf02f11196230846502f1203e3588183069606ba405c02715a115960d781b103b21592404c6b10cc5201e25b81cf063602e2258c4b102811fd603780cc8fdf198c1da84b5087d12de0e6823f039d12c625884b7087d044625b81108fdb092c07247e98352187a391c7e90e463a5a3f4c4cf09a63aa23eec06d00151f6e20d83508a230a3c2c381ca848b091456644698a2211a23ebc47908551f2e2c486768f871bdc4eb83b685f70afc53341a3805a161c10f895a82330afc3a9876d1076068c12b4115822a0464288816c8243048417d41118222050225ec4bd09a6134470f47bd89a238423ddc5870b12124a1ccc509073213aa3dacfd302651eae28c84e88f3f155c24a44f9818613e40634793805a071a3b1c763102d1e462fc80070eea10fa3c7c5f908811dfe12a87671e22056a3bec5f70c3e186425c82ad0cc503f609b800f01f91dde2fc8459087d141e1bd8ada8957141c255852b02f11dd63ba83528ab722d443083b08117156c1e0808b07611dd61aa855b08811dce7d587ca8ee309e40d745238b0a38fa14fc523053d0df62c0837c8cef00a433b404d801e0132169c59f05a50a6619f829882cb039c0b246d18b0e1b421f9c02d07e5180601786008ed700bc5684765849a10523b0c24505ea0832127c06f005a089c1f6824f01991d7e1f287f0856f01bc1f3802f056d1d761f3884083c709cc0f14757879a15a23a3c3cb08511d0e1d886810bb11cce01287328da706bc0d881db04051b461468223039d19c636886d30ce11cde26683cd067903b61e680ec8e671eac2a440d58b3a0352339c5871c7d12a623a867a82c712a40b1463b9e761e4412b863b0ce503662fa80d88e630a1c3e1472389a23a8238dce8d0b3e399a38ac24b01c51c4e29a86c68ca31abc328471184260a4a386c4bf1ebd053623c8287094a21bc3938f3b0266053455c470b850e11e444c46fb84360a4a37ac7371ebd0a460b9829083d30a0c12d81cf0362084c0f881e88dc3007409b81308dbf05cc0aa46dd8f5a1f12342c2bf0d09049e12c812702a91b5e10d81ee8b3316142cc46d585821d5a360c5bf0ce90b2e37985e685730ccc2ae833b05960ae2359c59b0fc91a7e01081730d331a64252469d83f2230a15bc373056e0dda34dc4d1058616ee01081730b7612922d1c5a30c851a6639381328d2f1434349c511059d1a4616580348cef140433b468f8b3e22c215bc19307ce0adc38a46538f52194c3d7468989a60e520b7c61d02de186a342c79f03dd19de2f68a2903ba0ff40e681af047a0c5406580b88cdf032c02145998c92190c2cc83768cdb134c161866982e61fd2026c01d00990fce1f98227052e1782330c61f0c320ab41da465780361bc232ac3b50c390b5e2ce82d68ca73c3c31fc76f114d18ee349863a8c7b167c3f2463b84b6187a0ffc3d103fd18de15f84cf118e11ac1bb83cb0f72250c7c0463384c60952317c2830b49171e1e885c68c5705cc15f88bc8c2707e40f541ff843607fa308c48906ed18161f883e102f1180624583f106ed17be1ca862b02a913b627682588bcf133c3d7879d0baf24bc3c145d5803a31122e9c423010d174606e809a8b9700842e4c21b154d171e36f844c8b8b008437844a98ebe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd142c083e50ebe00142f987430ae1064e03f833300ea15542b383450d9204842c083e50be61762090c33300ea064c1a0828f068a08a42d2407f866601d41a0828f0ad601fc0c9859d1586169203fc33300ea0d041478555032e0cec2b3855d033613ac273859b08060164158889706aa28b4108827f03620484140807f04be10e2158c33300ea0d0414787e90b4908ce15e88050561085e1a0819d03320cec1a2833317ba3e5c5544183879a101a049c03b0dd901fe1a285670be60d040cc833b06662e7c5cd8ba3174a13ec58c85e504c6056448340758b0e0ae42fe8571007606740cc833b068a0ccc163803500ea3e5c1cf859d074a08343ea81830452131c03f8b4516aa20845a0407586760ccc1638035097e161c15c85fd0ae2100c01d85550682065c2b3819b00b220d41328075012620743c687e900d60ecc00281cf0a220fec42681d10de21b8c3ce8703072a2d2457c836109e2011a0c1c4890319024e2c382b906760ccc16380350bfa15c441a8567112e1a0c2b1834106aa28b40498665042d0206012801d15ed01d62c382b900b20cec19982c7006a159c03a8009086e1e3444b835480eb155441a82650ace066c0ce87c107ea00a403280630b0e0ae42fe857106760ccc1638035032e1e8403a889700e20d5451680c90126060c0d987b080eb00a40cd819d0aaa1f04032883500b2157440e87e90b2e0d340e78329050611ac03a8b45169224945ac40758d3e00ee2aa8341033a06642ae83330336000401d8f97103a0ecc04082e505060a3c2c38075046616b43e0802900ca0d343ad800900d60ae434882e3102e05cc1948265097e11ac42983911f7204ca3adc03b010223c2348c199033a00ec7cb88348c4f13ac34842e5810200ec172800911e10b9601d8199033a3e5c40e85630aaa15740cd82e504661f040148065069a20d440b8735092a1d6c37e87e9039d0b96040834103320cec0cd82e48b5b02040cc819d00763e5c5cc801716f101d62018074846702041198af3002e2bba119c08106820cec1a283330022003c27d4081807606640ce8f9700b21e3403580750806020459c800f0a022baa040c03b033a06647cb8851106a3f0401d819d03323e5c02c878d00d606b42aa856707f602040dd875b0b12214c3d14081807606640ce8f9700b21e34002806b001201d40408333068a08a40e78341051d0206201819d03323e5c42888350fca0d0419d83450666020411485870dfa073c40b827f0cfa11643bb86350c3101e61e8839280eb08cc01dc6270f0a004c03a803b00f221d203ac7850c4e01d42d647858fce2c92313c841002a2e6c2b98b9e8b5b004c006850115dd01d62b18555068206740cb81990666066c20185ad051e124403a45ad8806161c15c40758b5a1e14091862700ea206a3c2c19d0332242c03a88428b5b06740cb8199033604ac3748075041d15fe22284f6810315fc2b8859d10c900ee01d8353088a02042808afd15de100c2338afb15ea2c1c2d68b0b0f0a2bdc2c282b88f0b158c2aa835708ee123c42c4081833a066c5888ae708061f04040403b832e066c3c28037007621ca040c33306820cec1a28aa90ac615542478b1f08ee21aa03cc5630ace004c0068079069a0204438846b0ac60d040ce819903361f045778403023a2bec13c84790156199458585fb1f2102061a08333051e14042c38aef08060ae203cc19d032e0664040881f00f2235a040c19d032e020403a883090eb216400680130ac615540ce819b10ea1f041b58aef08060ae424848758ac6159c438c501071521ae0ce8197033620cc43d80370a022b9a42cc19d032e0664419807511b920ae02c878c829f00842528739029d20760ce819900b202820a7c173029e2074415484d803a0084575483d89a616ea41cc47710dd1f5603787d4867b12fc19e48378dda3c4a417c2c5175520ae0108173156520961e586408ee71dcc373454183ee1502411c73b1ebd20860fe84c2898f2c6c5968b0d163e0afc2634819805201923f4c059068a0ccc2cd859704511e3e22c878e8807039c20147e5833206747cb8059036108ce0ce819904651ec62fd86488f0b06740cb819b105e00f440c42818682065c19d819b05022eec5c98b6f04ce0482319c47702f5182e435804a8be30f444ce42e3967a005c59c40a596ea056458f407f833a065c0cc807f05c602944f2807b11f5029605280a91349165e035878c85cb0b947f381168a870cec199883c88df14045cb8577179510e61308b86880706640cd845b022d0db653486328593159c2ae8402857302ac347884c84673e5c4264209879a123205fca6904ad02ae2aa82b8814f004c378407f833a065c05f807f014e020c41580ab106d029e0ce819703322084055881e80ff065c0cc807f014e01f446540bf817e01f430540bf833a066441c80831049016605f886500b102fe1a283330aaa159c05f83f5059208a4104850103e2158c1c5836d06a20ecc21c803f046510e657c888117890db610485010ace02fc2aa83f505920db2119cbd3160608cc5ff436d8ace0d142f88563071615541fa8b4915d62d445ac8b55168a0dec23742c9833a065c19d8345005a0db406240bf86760ccc1638035017e0164164833b0aba20d42cd88a10d76150a05fc5550ace01644268489031a0fec1e584bf0f0a) (ReplayFast.packedGroup 6 0x150e29684110171145e29981428a2b0dec02644f3850e09542798767088a1c0c1a98379009913ce12a84f301f9140610f81c689f706c40d6825b03a203f44eb804c89eb1adc3e48ab8850b17f4220843f09ae120405c41c182e611dc3a0410b93c60f543bc810a837f06fc0e0828489e316245a344e785160a340cb441d882e0e2a0b6c35106a61044140408f85f2145400581b1011e0bbc0b6410f89b61a0405c841d021d13962cf85f71fc5137e56a811686930d2408b44c786ee22fc05e42d189c61102052c0050b3a0ebc00385fd05a20292255c6b90ec6087211ec6a9047a0cb41144499863a1b22237c45506a911961f2859d0102160422a8451012602e400284850ebd115e79b839288730934306442d882e02e203dc41b00f508061008e1503fa33b2100c1f903ee345a069c49901a60802201c5fd090e110a1fbc2e7061e02aa14bc0310b120a5c0e74315806216240e58b47035e06b4142c31505090f7e22880b884233d84108822e87b316741e9c3c30299085e22c82168723115c55c4367899a0b04327842d0f523c3c26a86c103dd0d8625c8345882602e21a0c48b06ed0cee20f8350866715dc644432987be02e2192c2bf0bdd0c860fb8015154d099e3a9873b02a50986130825f04ce3a02130cde904c236ea17bc2bf058a3a32172c2c5057e343a171c339067e09fa16fc2ab16f50b5e073845b00690b4e2c4818d117e14b405c42cd9ec21e94222874683c3077c0f080aa8593145c17b8758858f0b1c6378c7d04c6316a163c2c7191e099c62e42c784c2097c63442b98a660d442088142856f0a0c0d542b58bf2116401a42b18b3e0ada14dc3cf07fd00d601a843e85130d541a983b3124100d601a8774850b00d43374281806a1192137c0350ac9091e01a8810847300d42ad4217806a1e42108c0350955022e01a808a841f00d44034203806a1b4a0f3c0350b2906de01a8604836b00d4169419d806a0b5a0cdc0351189066601a829a832f00d4101418b806a1c3a0c0c0350d4505e601a8686829f00d4144414d806a09ba021c0350085052e01a8238828700d40f34135806a06da090c035036903fe01a814281df00d40c040bd806a218205cc03502f102ae01a80b8814b00d42fe83b1116a110c1f482de812700d404083ad07620d34255836e81030e041df835080ff00d4017806f06e212ac1d8407d899a23da03dc095048d01d61e7805980461392020c36706a100ee376876d157100d62aa833b0aba0ccc0208627008201fc03a803b033a066419d83331f2e01646148bdb1666009437386ef00f6100c5c582cd006a0b14386407b808202aa02cc07f064206640ce8f970082155401d833b0aba0ccc012847d0c0e0de41668035097e13a42018a4d0c9601642b180750aaa01fc24a855d00820ccc19d82cd006a13a45268403097e00ec37687e3032e06640cd8b8f184a05647c3857d10c61ba441781370c5a140465c40598082157419d86ab0c121554199807500821b242b1807f092a00ec0cc81591f0e24e433589368083010403a807f007601642a1807b17ee2f6c23b802501261d4c4128199033a3e5c59981970192084c05e8c1080f701d402080590a8601bc0ce803b032e01ec27a80250c820f2c3e9407b80fe01042a18bc908f201ec237808080f72f240cc819d1f2e2c7c01d809310de1d4c25f8035056a13f45e7405980ea158c2aa807f092a01040cc819d1f2e048403d8059004200ec0528403026901660b98021033206747cb838d0076065c0cd84a308fa053c3d786410c0e1a7c43d83cb050a016403e815901de10ac10b407d832e0674419819b10f60cec1a2818b041a258a03dc12102e606640ce80411f2e01d42b1855500fe125401d819717b62ccc0a780ff080613d4419807d01a201ec4d38b0b12c614043f54135979205345d64121808201d42b1855500fe125401d8b4516c2009423e86e3094a19047888f57079601645a6842b088a11f410840598b3e158427180090761010603a807f0076016440e83b3024201045a28b4916c22d54012847d0de20c9415e878b06f22d3452685790269010603f8075007617143ce804117da2f6c1e78392808300ec010807f0dc6081c376876d029e17143ce878b0aaa159c1fb80750ac612540208bc5072a052c55c8bac8083008401d819d032e066c264847d02b6083c3a484df06f2010440c8af8824301ac41540ff80762ccc5b08b8b02b2053a02cc281080600ec1588025094a1c7c3718f1100ea048422c844500b203fc0ad8379059103fe59980ff184104d623e8beb01f62d7207fc03b171604d407f87e117510ac6090828108b201fc5eb807f0aea2f2a140c121088a01fc03a85630aaa125401d81970aba066c273828117b62f245e2847907b2133c45d811f13750a0603a84f5004a15542ae84e7006a0ad401d86ed0dc612943a98f111eae0a042158025007606740cb8641079603ec5a68a6b01910a062158bdc824301d42b1855500fe12540908193033a06641408bdb17922f1458f8479099e2404427807d12650a0603a803b004a13d43718f110423009478241938bfe10ea052c07f007602940a78b44824301fc03a85630aaa12542ae87350ace0f4c273407f86760ccc40a85550aba048427584e70bfe01fc7f1412180fe064c2aa856300ea138c24881210ace)) (q (ReplayFast.packedGroup 6 0x80c154c27701550a162bd8ed684831e1c3d487c283bf06b40d781f104b6165207dc47501f5043616a84b3017102d601086ec80d300140348063016a0904086419183be14020c7c02307aa1dec36b4151831e06440a8422d85520fda108c09515110686256848e81a708b416d81a101a506661e8821b1f01014e10d86d705221d32020c00700120f0c7b0872f0332014c1eb80410e320e041f383e30d2602e20ccc007033215ac1d2821081ff03fc709852306f20a142b580091c0611dc012849f02f61cac3b78521050e19ca291c285084638e42bc8e3d0a3708ec0744285850a380a241c0091ec21cbc3d2848185aa12cc21bc3eb01710a16716856b00120a147b083c3086e0eba142c0ff0a3633cc00985870b0638fc1428e3a8737114c240843a850b384c23e8287057e212c35085bf072103fe07f8009000e067471684830a4638fc31e85fd091215c42cc8377073611bc142448381fe38b47018009000e067471d85890c7a1f9c72082c30d5e0e44235837506ee22fc1f180b9029e11ba1d5c007055e00241b98341029e02e428c83aa81ff120c222800906aa0d4c7b08abf029e0f8c2d88e410b3e03fc1d845b18b121344241844506aa0d4c0a7800707c60d0471f8009033a38ec1bb846b058a19ea241c4830a4638fc71c868f1c8213443e287a9058a3c3c3db85b10461120e0048007033a38ec3f48e3d09061394720448388f210ac3d387df0906380a3f5c59f0dc91fa62bc8e388fcf0e0c23f83748fcb0a945bd40b193f202c2236c02116110abe1c1846c854b0abc15247db8efe39ec2698e628eff133c2688e6e8547073c15184730e8b0cc4147462b843618aa0f2c32f03c91c564a184ec8d2f004c252462b804218aa301c2bf0dbd17c626582bf0c061da218dcb710636073a226c3d10be205860b0844c8d0b0f2c03d46378772004c15e42cb859608c2317c62f035503f64a0871f01f9180e78786d685bf0be408e42718c060b7c138889086930d2408d460189ae02e228bc0310b1212ae44783850956145c1b944ab82be1a32184c30909551716012877e8993009426445638b1218da2a5c5830b89150e150856280ff0f9c03f424f8b06093a296c59f1f590b4e01882d286fb00b41be429589420a52294c2a910190c2e294830a8a0300b428042d18bfe0b421ecc30d0e890d8e284854286bb161430042dd8c9214d43224243883e017c38a420784861de2062c0070012031201cc7af0072007c37840c5819a031409787db149504ce2bd8dd2825f001c0048697156101ee0038009044e033201cc7a7040e007c23b8f1100720b741db803d025e05c41bc83631e0e003400889cd0066108c07483d507960d5c003800906a60d4411d894d026603340628241083601ec07281b10e5e1f840f4c5791c4d04ce6be872f199d00e600887a71e22007c23b82071efa001c004858303d20f6401c81cf050604c4099803d02e205cc1ae854b1ab500e60088213044e00e46ad43d98b061ebc3b787a91e1e001c342403982e600e405641e98f521e9c788801f08ee27340068ffd0b061e5c1ec87af0ede1ea47878007057e09640f4825687b3001c4af8583001234141ec85ad1cca08942678397039e0f2c1e78317019a35ca16ec7a71e22007c23b89cd001e379c3d38f11003e11dc4e6800d1a6a1ea43cb80330a5a0ecc1e182dd1d8514b61ab800906a20d5425981090136107c1c543998a5a0e62133c2bf04ce07ba25ac4b503ee07e4668433986721d623f1c3d5079e3b2a3f0ce431c460f3470a47d9857e20da3eac57d1d391f4e31884948f9315f477b47c19cbe11dc73c45eb897e3c9a187c6ed0231010e187804288170c740214235846a102c2f547b1899e21da145c28d051602aa1a4c349087d184601785850c21154e2cf84e3075112d666681fd1ac90f6e1e88a4f0aa50d86003851706e90a1624483e307b6161405c8361096a0dd400382848deb134437a87c48f4708c416282668f230d541a884130501044615581108f1b066c1aa47438aa216743a14785804e01ac06e84f8867701ec19d87ec8ef300c42c481ca82db0f8c1ed828102da1dd60a783548ec7341c206c5731a09031e062840d018d1d6e00482b48e8f00444cd474387d2178a3a0cda90aea36ba39ac5731c411c8667a857319e51ad628986aa86170c2c35a40ff81fe138404b471d8aa2157c247467d8cfa2222387c3e1005e0e041b846e987663dda369c3bf01711b461ea843082b700940ad46c180de06d2220c44308821ae624284550171093e2ce824e8d6f0f041df83e3029e161423680b8824f0b0c26983970f321e7439c8f3b024e054c12b80f70de1142e04d850b0139032e06580aa8d4715bc30e469f8ada18721a0c58506811a5e209841f018915662ac86968d230f741d646878bfe0b5a340c06d07b119be381871c86530fbc19442b983120ae423d466b88360f5a325c50d0171189e23a842a8c1b1c0439046098d860a342d746058ada17de0e681af039606fc0d645f38b0e00b436884b7015517be01686d08b5b3f742d645d98a5613aa2e2c22508660c640e745ad840609d40554597879e1f622cac2c114cd159e2c381db051607222b2c09f01c615643ac4563851e0cb413f455d8f123cac3e6421186ee1a34108455b850e11e43da40d780de035a2aac0770161) (ReplayFast.packedGroup 6 0x28ca36cc6d90ed923c600b801118c123b623b881e91d315f467246498c920eda3a5cdd10ae6374a185c74b0615239e72b85811cfd2396378879d1339238e62a8575189d052e22d814b078a04d2470c5771cfd16062c086b2817b161405e48df8aee372a26cc5ff09b123760d281a705f51196267846491b732dc2b98cbe88db326c2b98c9c886b11b47d7843491b3005c09948d78f0e3c3c4f148d58afa3a02469c5751a3923462bb8ec6919f15ec73348cd899e164a465c57b0afa3b32464c57b193922e62be88b8918b15f46c748c18aee35f245ec57d0aee3a0245dc5771d310af61dc82bc917315dc76d41b5836a022e2ff84e30b3e022a400c8011c5903be077872e89d315dc6b943138aee13a2175c31305d522ce6d585731b5122c66b485751ac522be71d85731c85229e63c88a38ae631da450c88f1c250cf66b185731ac9036e1e187a501b60f2c19e489f87ca30c40078cd4913b384c44dc5731c29224e1328e069123380c2b98e04911f15d470c458b99da004c6d1442585020d5219cc445084a162a071c2cf0672038a446c5770af634ca444c57b1cf922162be8d2c910715dc6ed450f86f2143a440c5771a4d21f62bd8eee90f715ec68348778a6a0baa43ac47510dd13a62bd8d8a89070f0c274848290e715f42bd8eb490e307dc12f82fa89031204435c72f07861e9407780da90cb15dc432448180da1cbc7b087a502761202432c57b1d551b362bd8e588a4715dc76c42858aee0a12224c4e30b3e08e62918742811700240eb88b5078208e41a9808b08750c4e366832d06261122208c411092a198a431c57d1ced218622c89e68bd71ddc2f5878e90b312fc3a1485388ce08ec1aa885186f20ecc24645eb88d617aa427c663090e10b2426c3cd0852111449248438bde1e12420c03101791b5616080110da920e60168f14906b01f43e3849e906700743b24831879a1a8214dc477053520be266873e8ecb1cfc1bf886e87e700c41f987650dfd16e61bf85b88dab007436a482b85821b5636a8943106d136626c8a3a904b0a1c01089988f371e6c1cb432b83da2bb41954705804a20e236cc017066919f60cd8618873717f42ab854f09d60e6a173c2e70d1511be2fe839b0cb219f221fc5b1091217f402d843f08a214bc56940bd8b6212242fe87e706ea22fc1bb82a702421b6423780bc8a5f14bc153467388a20a9a324c7050099176622c87770f1e19cc2ec44ab805612aa2d8c5b11039068613c8f9304763efc16f41438b0e192416e871d0342050a410c6c30c890dfe1e5837e80c309e47c9823b00c20b7e23382df06a9207e4f689d70c0d171614385c4903b085c3a18a2d0fce0d8c1bb45b18912121423f84590ce616c405c44db89c2136c1a985538712154a40dc459145a20661a9820987660de4104481786f22932325c02d1e2a06440f087a101561e4c155806882eb24ac437406582ea019211cc5ff07921164228859f04720baa208c4110c9520562ff889c902315dc775413d827a204476183cf1d5920461ea83d11d31203616080be900f15dc62747f183ee2b72363c5390d8d1fa616081c08f6f07e40fb8d068f570e241ee47a78aee3a12321c21b106d0e9e01183a6854f190c153864c8ef709fc177c2ef014117761f787f0886f0b0c12b40bd882602f21eec3dd086d0ea61a883550cee12cc1c5434f869e0ea226bc56d0ade17721a7c45107060d3a1d4c77b01020ea41f184d68ef71b242b5856f06aa114422a835107021e9c05c844307c6001c1bb46d98bfa1614208805b08760d341b043df8a1a0f7a331c12103250ab62b6869f0cc60cdc15686d88d3f15b434f877b0c311e9e228823681af035c29887a681af035c2b5875c8f4f03143b542f182ee1aac17881b08d7f1afc69547a3857e0b14730477b85e21aaa176c2ed04191d7e0ac87a2887b116c073843c8e8711642fc843a8d6b0a1c3c046558cc21ad419b82f10ca91b26242847f0a421b24242847f0a421ae41aa43a9810208dc1d446d38da634a40fb8e2e8da707f40fc8cf08d930e041a846bf9b0e0344655469380821f72348c45b13cd19ce2fc86610a2628b2306c601017110b622c8a2d0c0210b41a9460188aa25622f1c6e10c1a01322d8c38106a5162e1a3811a8aa70e1c05c43458a4211542a9834506a114b63b382548a471d6c516808b1499039606380e514960cc4557452187821b4a280c2c505263f3c36f44e980de1a4226bc46f017112662fe82d6891f0b7c0d8446588ee162a20cc42f1ece1b821f2c013002a003462d437399f215d4679436f83fa20ea0a4c993123e052453d423789ba1802049c3e50b0216740498081046e001441f83ad09ba135c0a780b908fe0dba11bc46507ca16041b9875f08320d52087c2370bc5024e1f28581021e024c41f800506e61d7c20cc581029e14d43a1423789321b242ee83311539024e087850901261604274819d8a5e1d0a087c3e50b3a0ea404983ad000a1d7c29587aa81270f940ce810f000a06d47d484db09c216741d682370172024c55f42378b02157c20c8417046e12441b7410f87ca16041b9859d0a5a043c1d484170bc61afc0a7410f87ca16041b9875f095a1674270810e833b0024003819c812716041f2859d000a024a1fbc5771db90c8e00480ab0646080a1d2c1d903b602aa16ac1d903b6))) (q (q (ReplayFast.packedGroup 6 0xa8e1518538890b322423fc57319150a8e2c482bf050e1e0442581f1042612ac2d282a30a8606c2180c213079623e208acd4710e237ea065c2a30602087c11180cb0229000e0f28002888336442b98d9887f71abc1c843d7865e1b2a1b8c2a51f790dae6be85731afd041676a85751d8d000e1b5810500060d3a082c3fb0cc204121b5c00306d60d3e1a785750af23b021a7cec50ae63b321a4c5751cd50c8e41b876d05ff084c31742c78ae62122082c1e5020a000c71085890b62240a082c10503cb1b241a7814f831206341f1814e8297022c2b04105800616242d888ca81c315dc76440bd858a20da01dc2c1007502be15f864280a70afc029403b804200ea032c2c10c85016e25b84f103ca2b0a015c105001e004c61d4003800612242c280af0bfe02f440e80070ae200d402d86830ce5000e057800301c2052c01580650497092c00780131865092e62e800d19ad052e00180af01c2052c28b819f0b120dc42d883d6833f04d462e80111b4104d600b890681c3000c057813500560194070410599c6003463340e18b12239a032c5ff01ce136422d8f9d102a0d2426f847f10b60cdc7de402b80561a441c289e708a2019433584510bfe04840708441067e092c082819e8523227c1f28011002e30ba0a5c0e7029504d605785ff0006162401885170b621acc3f380b5026a0c5415c860103b2076c1c08121017211042428323098e0cb417f86ad0d1504d601885890546084c3ca8173026a0b1c1488c7f002e31aa148c0310b120a1c148852c826b0004008800f1b5a36a42e38daa816b162401887e70bfe039c22d80b5026910fe1e8862a815f0e3405783fb8bfa12242c2881d087e001c11f88bf06ee15c41fd82a6815f02bc41e88610d19244e4898c2d001e332a489c013001a310a41ec83d015e000c48986010cc2162401882b900961f9c1c080b9090a06341e58915188e003c6a54915922a049c3804913922620f628b80af00061e5435c838d006216243f387168f2b1e54622801718851e56008800f1a911c5e4528165078a1c5c05c848508791ae635c8011002a30b235ccc45001a3332057c0af107a198429c466d9d06106e2b98e8a87af15d4647800f1b810dc6644804b001e36ea057c003000219b4015838513ce0f5c22d845107660194067841b0d720dc41e583930f2a3df40b980ae8cdb20f4001866d0b12012c2d88915922a003c65c85751991239e2d888e68cdb20f448986010b1200c415c87e7070202e4242818d079619b2489c0030b1216c402588e69217242c61f801318d5242e006800f19cd012e073804a91cf239c4858013187215d461e490b98ca15d463448e7801a003c473483d907a16242d8832691131764193483d911220f42c485b11c9d20f641e85890b620982444c90b1226222248acded0aea37e2489c861022d222600180111111242e41e85890b620d8a473cce50aea337a444c577197120f6143882582e61f2616184d309d91c066ac85791aa91a365498d970aea362a33ccd750ae635ca330c5f9145a11642d882f1157e198421d851905590dae51684590b620d4c55f841706d6198a08dc2450235173674785751cfd16066de85731b7509160d78245036114e629c857312d114e641e8e7c864f0c9c4448e0286c7045c130ce4d0aea38fa0ffc3271c05045e2bb857b0afa3bb205ac8a51f3a0d8c346404b8062162425587e71fba116c4528fbd011e045a001c0031082000c02585890b6202d40ff8573016a07fc2bc8d8e83ff16246c585b1118902d605a81ff0ae616240ff85b1107907fe1ab8e7d00421b9c33c88e6816b16240ff85b10ae602d43b6826106db15d477f4261857e2ae20ffc0310b0209841b681ff1de90db6412825b036207c42e5831084c307fc775404b8b12012c2d885731215012e02587c900060db4343826087f714e42e683fa8007000c38085890b6224462b988c58aea365a380c0030b1216c46c785791b15000e0108002809716242d840038b121bc4001879d0e02231402585b10ae620f62ba8e88864f15d42bb8e08809700c42c4883d1d0a0c5425587e70572074464483790702012c0688d050c0202e42038485064d23162c488c50b6223542b985751e01242e2ba85771c8923162c485b1118a2354484c5791df123560188589105523162c4803110563bc2304c76d0ea61822443c3cb080d18261608886868b11441a24047803a011a1d5c5850755158e2c3860888df00c42b1445388a611ba420c58910811f4e25787d285bf0b7c7c94771877e0d5235cc4510d710bc628982f087e716241f9406180c21dc2157c3c106a908fe2c282ae845b08fc1164609865e18221a4c0e706911f2646a8e0286db23146b1426184c238fc71e8da900420a1c1b6426184c200844cc82870f9120f6484883d1c8222646b1483d8062162441e8d930daa12ac627483d857e008441e86ed0ea616a477845d580421752484cd731d0a2266162883c85b3386c1c78e1481e711e4078c00101e6226421580f105b1021e0438e2e87c30f843464907801e31ba482c925088a10c2481c5751c4d0bf6376876d05f923fe2b98e7291fb03743c2832d0131011e09b804691f73c5466b48299e561eb4414454d899e0afc3e887b90a9a13b247ccf85019923de2bb888891e739942b98e668dd31e2479583cd0dd2) (ReplayFast.packedGroup 6 0x1b94193424d8aa6171c2df420780621624103824d0c8d16fe2a981270b121ff43f582c68aff154c093857f18de38042c482b11bfe368470280e9003a20e431b8cea8aff154c093858905621556281844f88de1ff2131c26301f9111e223844e824f029c09384dd8006384c001889a870b15e470a41278aa6145c44885550aa60e1425e850309ba15fc2df8c5b18e60f4409345bf8b7e003c45945bf8f6203e46d2457f9abe1e542ea876489bb320407f8d6b0f6238aa07cc2c309a2006c32b86ed094a1ebc3b6873901f21f121c2c5550afe029c1c284dc8aff320407f8d6b015f006c05745558aa619cc2aa8e0118de067c2bf8dff09a220ca2bfce0109a231bc1f3818d08d600744374555898e013c3398553005e15fc0ae84bd0aaa03a478a45558aaa11bc6d245558586082c4f885970aaa0f2c4ce864f0f321ce479d80f981f2054a2cbccef03fa388a2bfc02f07ce1a4c4598555858613440c6846b0f661ea43778f5f0e4103e607c84368aa7029c44e417b803605ea1c2c5530062143a03fc3850956279c040807e8aa70a44349850f9b46003c63844e19c1e37fc6af8e2b0a2e019400d8c7289bb13742b984e089bb359426e8c7889c3358c63b84dd8036019203fc56b00fd03fe07f8c8089b70ad416344cb800e11645168239055e0d4c3b8839909ba154c07244c9850e1322259c00d19dd127e06c82c688b717d432c867c886b0f3447243e5888a0a221eec0dd18e50e46143847d072213d42df884a878311f41fd41e985861b7a0b5c6af09a607a2053c0a7115d032e23b84cd1069029e06580a702d637fc012881b064d09762698e0c82d705ac06580ed1c0108663c5879d0f9907a6162879a836b11d442640d387aa086c21a40cb819605ac0698025057e0f340da821900121ba440d81690ea61db441d86d703de07c4109874103d2132c47e8d68843306d41e685eb06e61d040f48f17043217c445842198c5635a2069c025036a0afc1e686e902d21d4c3b683e5107607bc10c881b07822d9c5b58daf04ae15e412e80d28783003c2658c7c871f15743a94373879a05a20f4c01306e506d622d881906a9063e15b81ce82f700343b9416b814e1ff20b4c4570f8e2ada09dc5071c5903de2838e4081e31d4407b8f3b086d032e07885b101e2032c05384b303d2165c506816b04260e3c3658587079a00b40e782830f7103c640080cb014e0d5c0788e230fc211dc48240f1827603c42c3816881e300a439a816b0426073c1418025079a214c2b98da908ee03c437541698e6a0e3c0bd413b8ffa00941e6885311460f342b98da9001e1baa065c0a70b42131c09d80cb0ff605a209dc0d9098e19cc0b4813b02f715cc71f41698e6e388a09dc2c108ea12f433d40ff801e36ca053c0a7115d02f627e800d1f05029e44882c701fe38e4053875b08b2085c38982af1ec205a46d58cf5057e0564009813b18f2019c3d0835306f2009455b808b1c92013c48d85bd017904ee009801f0c0e3e242358858814f38bc053857f19e9029e7178e39031e39242cf80d91c8e11d40da8c79014e36ac233823b09b60d541bc8389078204ec00084970f0e3eac787817b1aca0f5410d855513c505ee03783dd1f5104ee287823a814f11d40da8c790fd6167c0bd8009014e04ec6b2849f09b61eaa24fc45f08c6066c1ee84e11f5106d60068606831f38bc0c78dab04760de4268849e831f38bc01286c681ff0b1c44881b501fe3d84397844506f213dc26340ff907a167c3f580d9098e15cc67980ff1c7e11d438b8c771016358c15f818e8e2f007c38b483d8ae6131c6798e4103fa0b0434181ec903f0b0427e41b58eb611647b0820b036a1c4c22c8f61055e05a402785731b5233cc15f815903fa23ba40ec475103d205622287c4896739142ba8e3887770f0c43f83bb06a218047b0822f09660f723fdc57914411f9e2228f608f570d541a98fa907821eaa38bc00d103d1c4e2fc82d68d9715e472646c9803e21d22bfc72f1ec20de42bf46c788ee1b1a254c2c509510e9e1ea83a68b830f542e040a7804615cc053417b88ea004c3038c7910163594011817a8ce719cc72042cd9ed2189a0bdc4750d8d029e23a82cd02f6029c67a46c78026207a356cdb11ca233ec35684d11f111ace26888748d5b0b14728469187aa2ada341cf0f048119ce2b98e488cdb0f0c4524607803e0dec303466b803a05d2332c02118a519862228a5c8c7f15dc43e462f83ee299a308c46714b20ef22e3c46f0a0505d60ba873e8643086c00d832086ff1334357867b06fe1e6a2d8ca3d1c5d168e0cd89588ac33cac08c452d83f21b4c78a8d848a07000c26344d993c20462263c2851001046e13c811a85ff1d4c3b682ff0a3d12de2668764891323fc73843d79db215cc76f43759b0615cc6c2416182c22672153c6f30c7d012e25c82a68007000c017804b0b0a12241ba88450c220d742fe88410b4612e42d882a7854e0f5c33242c7858e38e42bc8e3c87c30b1437887fb05450dde38986c706ed0db60f884fa85471abc28141e59dd615d477e40cb822e393a05ac02f07c1012e0f28589000600bc05a85b10096145c151836c80971624001802f0fce039c348804b0e2e0dc406540b58b1202d42d88517096e0db633683630b66131c2b9836c898f32dc4aa8dea896f16242d88003005e)) (q (ReplayFast.packedGroup 6 0xb145098163093a032c67f81f7077a0ecc2be872d1cb9058e16284d10146046427687810fe21cec3d6830703ea07cc0a987c5043a13fc0b14419849a21fc41c837f09a20b14217849d083233fc0fb86f9077a1d4c1d987ad102a0d5220cc4190e6e342224ec4d11ca6340400a870488330b1400a86f908321d4a217c1190e763cac3d687b30f8a11142178a590d1110be26882c502aa11dc09587f11a210dfe126887f10720dfc2f08283085e398473784a91a1d10be15f82590ed23c3c15f86f91a4a0d6468c437f86fe39847378d0f002a1baa1bfc5771d620d6476443479f061be2126c24d1e521dac0ae8123897a013c1be85890a2e00b412782c502520d742f78187131a048c2378ceb18de00341bf41238a2e16246ff8427047e048c1b888ac8253093c2c4837714fa0d1c2378e0b0252381a1a3ce290d5e3892127ce0d08de38aa126c839085e00b412685ef068e17841278283097a10e62c382c506ce16f4296840108ee15a21b3ce0f093a37fa1a3c07d085e029c3d18dfd1c2e134443f8e0f06ce11141aa83b30d121e643cb8739068e2172126c42f005a0b1443f84bd049a160c2f08283087216f42f48e0b063e231a2f4c4750f06240432785688b7b04546fe45698b06231c70244398e82383a126c0a71bfa093470b442f805a3874053858310fe17a21fdc0a71c210dfe63786471bfd09362db80a71c3a386c23c83fa83c3078412641759bb615cc6ee412d8af615dc778412989a60b14357816b0ca20f2c2de821308f62b2421c8778823f007409b812c80fb01f4281842f00fa15a428b815d06fe047c0948db718ba067c3bf88328253046423789e118c1047e2f7835d030e00b42c485170fca013c094877f002e145c2c4802d119e1a841628175115a047c4c646a1802e20cc649412988de04a21bfc04f0ad2057403e842f06fa162401683770d421b246df8dc31b6e0dfc6e246c98b8e375c6ea8dd9057e1d52350c6a10efe20e42bb8e850e1e3412360ce691cda39bc35782c514f91a862e3812984be0bec0fb812910723492094c2bf09a204a22b4c76b00f910d62bd8df2885f01f41be8589005a049c7258dad0ed6389426682c50bce1cf47af8f2919ed109e3d982bb0f520a0c78787110b4909b612f82c114be147a03ec87f00fa2274136872311be1c3c2bb88391a2904a600b81190e761eb43768155025210ba136c07d113a04ce2bb8eb0822b0b040d5876d0ed23cac1ca84271c2901f643f813300fa161c016815d022a10d42f082830d820b14350826d1b721b543c08c6303ee3c5c66e426d89a60b14027802d0ad21c3c6818f170fca09b464346a190721a82360cde30d8239ea21ac58707ee10d46e78ddf1b7215862b08182886b00b400b843509a61c3c2b48e751a060f3478b873f003e321a2b4c017004a20aa21ace6304be20e42b482fa88333cac3d686ed0a3a101a099c02d00fa21fc20c81330bc20a0c36486d906b210d4399801511f51b6626886f5093a36da364c6c906b210d46e246c99cde3764360c6d90d8104ce43f807d08321b240998359086a1cdc6df413382661bd626880170e091b2607083590f4d106601685870bde029c25e82270bc20a0c2f480cb083114b62968cea8bd33834715852d88ee231a03ec87f00fa045443c85e90a5a0fdc78b888309a61c3c440452d8bc21b24441802d0146005c01286ed0ea614b411846c985061cd22f4c5e907ee134c78b86c90d5a37843878d2e8d93377c3878d2a8bd317a426986c91dca32bc1e6801f00221cfa364c4d30d5a377c38788391a551ab61e6816a8bd33b9c6f18cb1079a005c2838edc8ad307dc68d411590fe029c25e8da71c6e178414181151c6e0b1470081ab1e2e1db44118cf0822b0b146d3802d18ea002c00f806b1f1233c203ec87f022a01f2254c0150e6510d600b8732822b04542f08283086a133c2f44435919e0afc12c84350ed9045608a84a9099e0d642b48e951b861c3c78b8d0c8ad315a41e688e086b3046479587ad133a1e0c46e83590dd912a6356877f1cda39a42548e6e8d5b046421ac7ad11a211d43d980e0822b1ab408a819f0d923244748801f08690456267802d0dea3c541488115061e007c61f870f18d51bd623a89d902311b26267856910ea0f3438b46ad91e21ab43648ca3003e0c3a364c47502321eb437687b3003e3292356c77f1cda1b24642407d90fe029c2c185e1050601f220cce2b1b4a0b1420c802518e63e243c28cee80fb1d0401688390d5a382c6d08e0d19d611d403e82c5100a1bd2356c7b9118e0d6423a86ac8e8337fc7158e2908ea0aea350cebf1cc61fc468d469988fa1a844ef86988e6b3ba46f18a5519611bae74983cd0dd5106623b84188e2f007c646470f83ee1d7a365c47d0dc11b1e2bd88108d83097c12a45e98af615dc7788e7d0bd23bba33ec2770c3d19ee01284770f69049e2db81268cd70ad44504659907233b232bc5510abe1244387464389a2190a327c4270f51039601783e700de01fc34980e486ff0b141bf4647899a19aa321c21b0a0118de00d86428c570f9c03f8693018917c625e82c5102517ae287858b0aff00a43ee44dd803a08ca093c0a709ba049a152c6c10b3e120c0454127824e145c2a9424d80c60a9405541278afe09340cf8553024e16fe6ad8c6f1c021ec46ff859f0b12) (ReplayFast.packedGroup 6 0x386206fc18301be03ac434418381be03ac00580031c1e054e53780a681d70a9400540df81d6037c05b87fc81bf037c075c869001603ac2b5806f0bf2116424082af0d3e132c156865b0fdd03ae00585f908b215c4516839f0caa1d0a06fc00b000600b40538e171c1e049c03789ae8017002c263407d81be0262005c00b0a2e01f40758589056221a42bd84190aee32ca095c5c710d103ae0058589016a0df403e82b1005a03ac28b812906ba381c6378dff1c0a049c00e824719d6003415e4129856637fa075c07d00161624158844e810f11bc7124083858e2604053400b8016020c043807d0b06282445c408780fa160c50485b0810704a4005c07d010e002c2c18a09064d002e005807d010e020c2f082830b06282405b8009005a03ac2a687d481d700242a68e0e810701f42c18a09016e020c1ac88ca810701f413285831412178414180b7001200b415f854d04b222ac0414087843a002c04380eb025615dc08c8f2b0f5a222c74c412b81d6002c0a9808681d7002c0758865010d03ae03e80870b3e120c2bd857701d634ca043c009005a029c15f80871c1e133c2a687310506386c2c388c7039e04ac1098fc6810f01f42cf86fd0906386c10086b48017002c15180871c0201f42c18a0910c5021e04382a300161784141858300fa20e450482bf0f0207dc4424087854601f4113800b10fe00b40c18e1f00fa00b40438e348547002c094422b879a1efa005c00b10fe01f411582a3044e00b44c088bd0601060e2cd81828603166c0c182b39c0a174c70542a38b06058c6ff428595423962115c00b043b23dc0538dfc8017002c43f81f5043a133c4148118843b133c70a82bf080219620fac8bb1c1d060e35d843282c715f42bd8a091d99002e43f800b02a70d6443441238f0215dc0fb8d32810738a47108e2708ea18b2005c0a710fe01f401682270b3610cc35d85830bc20a0c005806b057e09643b6873b1e561e042cb84cf118e0e540a98475010633ea03ec1230a0601f20abc0250d3101f6091807d02c607d40ab8e7b1cc61f6c16280e91ce607e419583bd0a8a39da0abc07d0246058c0fa81570bc20a0c1bf81830356046434e87690e763cac7878ebb09a61a241d982b28307058c09183f703e9055e0ab8e7b1caa0ce43ce86f3046207e47394157843a08ac004802d057e0a1408c873b1e56055c74b872313c2101c0aa8c97079614fa0abc1191e561cec15f81831d7a134c34489e102a60ecc0ab830683070464795818310f10a167548ebf1dce00943748118843b002401682bf07ee046439d8f2b043a3a5c6e48723080e0c04136421d82323cac2bd8ebb0306148a0fac12300fa38dc1fd8e011c3e07ce2f0828303561f243b681711e56221c03d4163824602dc094c28507f5048e10e807d03e607d41be8589016a00b409181290b8e0a8c1ae80e9048e058a151c5c7099a16242eb85770ff239fc74182c5054504a6091821d00fa07cc0fa837d005a04a42d080d9022d04a628b858906ee057402784d10d820b0c39884d91945048e03e80e900fa07cc0168129047e162405a835d017214640fa8247024504a610e807d03e607d41be802d06ce13340ae804f02510d9e71485f11c49087603e81f303ea093c07085c70f4d07d62c480b5005a0f9c3ae862b08f60eac54541f3843a07cc0fa85e105060d9c03e8009005a0fb42a686cc87db3a842078e5286131784141811f003a05c4342873e83e707d42f08283044e0d9c10e807d02ba013c0f987db0f4e0b141f684770e0a29cc00a8011092634044218c8483e7178414185b701460afc12c87691e1e13541ff84d1057608c4149867508ea11c40f9830887ff17841418009005a153434e8ed087db11dc1ff867b02e21a120fac3ed03ea08741b3840f0d99106600884dc881f103c08c84451e560d541d986891175055e0ab85d087db07d41b388f702321eb42c841f586ce04cc10e836703ea0fb40768e6e87db0d640704367843a01f42a985e105060fb41b38dfd1c1e133408a436780fa08742a985e105060fb410e84d10bc20a0c113807d001200b416283670a9a17a470585490bde10e401c878518dd0fb6004802d1c1a153471542b380120b1411882b302a5093600a801719c5087610e88f7049a3d8422283ed043a103e36e811887db04b410e424d843a22340758864843b154c05bc02d044e160c2f083ed0b3a1fd429e836880fb02dc28180b710fe087403e824d10720dfe2f0828306fe0a0c2078d030d3a34a2207c2830aee1fc4738437f9a6239ec0fb88c2849b20e4115c24d058a08ac72a8e971a261c8c2a081f70c223a9a115c37f002a08aa1bfcd1b1a061584695422b858a1be43a98f2b04560ce673a81831cc50c1e64c8183195509367548d311cf60054115c1f70985087605b802d07f617841418e37058a38043c08f150da5081e7c1883a82530b1409441f59d260d6476940eb802a032e01288ec816f01f412680cb0ed6057407585170b123ca4016804f016e058e46787b7059502de213802d02321eb43e2849b0586134439d815309fe055c0aa852502a211ac0c6837d0b12028c005833910ba030405b820708e6096c26a884714ee08ac3178671081e243a075c0cb049a1dac3d3846f01c1032e1bf807d049a21fc0ae8839083221fc26885e10506089c2db804f01d6)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc2ce8552815f0b040328837094a060c1098f3b0b06063a02dc0e1112203842aa80310d26145c07080af00b6024c28180eb01f2058c09380fe82c7006c46a40f9824e357a075c12718e5016e05780e1010e03e402d8e2501fe138202dc0e1015e03ac001805b1ac2109c235818d07c600c42c488bf029e109202dc0e1015e058c001805b1c6233dc006869a80b702bc02d8283057e09643b48f0f0df5058e0018c75188a190c63d40f98a0600c42c485e701f21ae42ea84b681f31cf41618503099a1b7a057c00301c2021c6b58e3719fa32040578e4b0126093a057c00d015d03ae28b80eb0a0603e4093c2ff099a3cac3d685b9072d03e604380e101d6140c1c6824e81d70a44070808701d6024c2818e2b1abe369407c8c7281d7049c7258d6701d631ec67b801b0d2e3cec0b181aa82d71674435415d810e0574027882502e60a0c18d898c82af1984433412b88b23d82070c86511ee038409585c702ae23020b1c28300b5055e04982c10062145c02d82830f021a4c25a412b81c2021c2bb8d9281c3021c09580e10582055c008801b0e8e0c8a0abc12b0a2e05aa070c5c701c104ae043812b025a145c049805b05060b0412c87810eda07e43a38cba8257024c2c4812d05821b5c3a88f3b056e12ac02d4129989e15cc62840d180360342043c12b010e381409580871bfa055c6ff80031c0200c46ad81291492224a0abc0030a2e31bc01880930d26381c675800d0b7d04ae47b8087810e2274043886481a303443054087810e04ac19e85c7118104ae04380930062145c349805b050612d446140878a06145c0ab80870b12282416385c70b12058a043c12b010e086c02d82830fa105ae2e388c882af145c049805b050616243f582c702ae1d1c3b68f1c82af055c2be8cc282af086c3e8405b8062162402d85a4826b15cc72c40ef80121e941e180ef075d04362c480090b3e02040f383e306c204343ba41239af615cc6bc40ff896631ca075c1271b59030e2b98df0816f15cc74d4073804200746244047801601bc0238265014e030c03980250afa15ec744881b1d0d01ce061806f0b0e002c023863d04ca233c053404780de002c07f80e70012030c2f7802d00e603ac11386ff09f2074406780b710f61e14012819f0dc615ec3818dbd008e322a05bc00b016e089c073806f0bde38346d08dff19d6134c3c2819f061231ba075c0a700e601bc2c3800b0bfa03fc2b880c301ce03ac68383bb0b4103ae0fc85a10776335c1728025002e18a2039c073001603fc07380c301d503fe005806f018620e424c80eb91ee38346758e05004a07f46d08013105903767498d09058a03aa061c00b00de030c13280dd014e03fc15f82650b0e009407585fd0ae2039c09a80170022048c30081571bde319c2a384091bea0f1422c8453109d055e073881b0afa1ba46f887530b51048e00b80e7049a206c47440ff8b0e002c31e80e711b204d206ec06f01ba126400540dd818601bc0058265014e0afc01280eb107204d400b82b511d1030e037800b0bde030c06e80e701fe089c2f080b70506048c0f987f10d3a136468f87851939048e15f8435002e097c19a876d04a503fe03780ff024504d619a81188247002c2c385fd0b4215c207fc00b01860eec09682c1004a03ac44640dd81ba030a075c015068d037600582b5022d030e03785870bde002c01680a7044e1bfc0e880c301d6002407384f9057e033c0f98e491b6603743c2802519fa13f44e8875281bb009407f882b0dc603746408703008d03ae26d800a81bb20ac6d940c3814e178414180b7044e17bc0058423005a38ac16082590eda1da478780c30012141427c883b12aa0f742cb40c3814e02dc41c859703d901be0058003018601bc53780e701ba219406f40dd81ba002c0618a6f11ee029a06ec00b018629bc053800b14de18fc36382bf072101be005806f056a0c9a037c06f01860374075857b00de030c06e80eb0016046439d82bf1072000c2be85770d0e3abc001878f1b9a1c3468b40eb8016000c16c40dd8016030c53780c300de037400580a702320f343c48f2b14660e5c1d984bf136a11ac7ba835a81bb1b1c05340c380de002c09180e7001203ac001802d018637f47308e5f1b6a1e8c26980170e1e33fc06e8e5b044e160c2f08309060a320c18b87fe81bb134c0b5865107c20f2c109801d1e62320a061c0eb11ee01bc005812301ce0024075802d1c1a382c0538da1058a134c01282270b0617847c48305050633ac18b81570186037409a41558d9a37f2091c06f071a03ac444800a81d7048c037800b01ce00240758003005a046439d8f2b03ae0afc09984d3080e05541e58171019a084c2bb826d1b95075e075811911ba0cd2091c1d70bc20a0c075869d057e20e409141d781d6002c0eb8003056a21ca0ebc06f01d615dc2be838d001617641b18ef30d5a3be2075c06f0016000c01680eb01ce049c0c182270b0617841828283062e01ec1e582bf04b21db479584071ca213d470e4183814e385a075c06f071a002c2ec82c681bf049c70b406f80de037c2be8fc881bf02dc00580030afa029c1c2406f81be01bc713857b1d9901be005800300de02dc07585ff0b3e138c0eb83b1116a0fac208855705d503ae0058003016e03ac45e80030af63c0477e8eb51dfe0bdc1e040eb814e) (ReplayFast.packedGroup 6 0x2fe05f87f30c51060e0d685db0202018a0b5c3cb091905962a7852b0a5d058e13a8205036102de05b8e9882bb145c642415b832e06b20abc5731d45054e7d88d0a82a3118455f412b825615e42b98ef682972a0c077413b80da04ea077ca9501dd03de55280f68277167c1e941338ae632a2096c0610a7104ae77f85751ddd039607280ea824f22940d882f91e7904666ce81178aea363208acc8f0af2322a017c35d005e161411f80b50171043e6548579195903fe76c85751dc503ee26686091e561eb40ab40f99a7e15d469940f79d6a15d475540f39cee15d473840ef9dae15d477040eb9e0215d477840e18f320b0c31d40c58af215cc779407f801a032a03bc02f07ce1dac03f869301c2031429b807681cb15cc48440e181020392068c00d01a1037e003862a81bb000c32b40db8a9e116a06bc28701e502ee04083aa815f009403940ad8a6a1f4a053c27905bd024614c8010808f011c008406f80de0042041c455055d002e005801080ef0fac06b40658bf2116411c85710ee20abc11b869f0972293201dc0030265005e1668496802b167441f83ad033a0efc087401180ca004400b8d5b007601dc6ff83cf0106005400b8326810737fc1e780230e7e054c12e40778022005c032803b014e02bc0ff4065802e00440418e0d1c0200ec6ad82c50381005e00b80110679005e008801700ca00ec3fe82c708b20a22032c011010600ec15f84c7038219ca00bc03b0022029c05d803b0022029c2ce849f002200ec0538017005216742a580650022005c01d8b71014e160c01483050426008c03b87d8810700ec008808280ef029c2c18029060a088410983570926082c011817301b61c947d580ad019e078419b828f012233ec18f807712c5036e105835702e6132467d831f1c8e07f44b140bb815e0b1a00bc011002e02ec06e8e3701b60b040088e1f00760f3c00884bd0cd1037605d80dd0076119406f40a5879e008c05240df802200ec3f48e2a81bb036c00b40bb8076004405389810b6200ec011801701760044053826513023f2c1e784cf1ede098206dc03b002205ac05340bb80760044053859b01b5005e00b80110e42003400888a6814b11d41f28428802f004400b80a5017631d401d83cf002204ea05dc03b079e008c008882f01ee3202052c03b002e0f3c00880a5027631d2052c03b0046005c3718f110022029c4c080fb014e09941b14017802e004401d84c10ea6029471b82c10da607b2052c03b0022029c2db802309821d4c3b687f9094a1ce47ab82bf040e095c12c82db01f233f427e8e48802f00ec0118011014e005c70f881d04ca38a200bc03b0046004400b82bf19e231d405e8e2e802f008c05384c10eda1d4c378859b057e09641418017000a18ca00bc5830e0d0046189801111ed00560008459145a21441a940118022029401d8017000221a41e7857b0aee045c4298de48023004405281a7034a165409640118b3e029400a8011017603bc44640bb8afe2232059c45509c6052c43b8344814b23dc075831280eb3cac3d686ed0a3a2672032c0650afd0156011881c809f1e2c3d780868023013c02a80110665015602784e9022a013c01d80a50166128c3ce878b06ae038402a80bb149a0de40ad81510736049c1c580750aa210b205dc9810db639a453f839280ab3214646805502b902ce052803b022a013c2fc80230256038405d811901b9029601d8115009e0294260875301661f6c2c98e6f046207e406f40b3930202cc73488cd1ce902ce26087530436184c06f40a5822a013c01d84c10ea6008c052857b01663a2c2bb8e850d6639c2059c38d01b2035438d86fb1d0d029607f89810166029447040b3816639d207fc4c10ea603fc4f18231191a05764c08c9282a33a5402a8e6c824f3a1402a8e6481bf399c4668e7280eb0dec06f80751a0103fe0fc8c8a8163008c1ea821b0162278a059c4c10ea60e3410d86fb0642184c38d80fe814b008c3718f7d09461e2c37687cf0ea60f5410d80a50df6278c2e083a70a0e184c2e180b3061608d208cc98111c1037e1bd80de822b013c45e40ff90d6340a027c8dd009d038e0718303059d013e075803b009e0c3a07cc4d105261ecc0a88675042a0a7a078c6f1043103ae01d84c1023102ee2c180ba81c3205c05240df83a60342057c5830b3a1fda052c0230d21021e24b89d70c4d016e2b5848080ab0f3c203404f803e201a01dc03b0052038402d8dfd010e38746ae804f1c26029405781830b06384c01480df097e13447088055111d037e0b982c30e2a1402057c6fb0ea615d439d8e1903d21c4c3de40a59b46037c2c180a51c1e134c08a8283039e084c28f80f104cd02962c580df0bd601962ce80ee809f038402d8d5d1bfa021c70e803b00520084057403b81c2021c02d8e1d1bfa0b0463885a71aba013c075800702e600ec006850f19da019470882b502ca38643538e150d2a3ed44c984bf08ba10f2032c17305822e5426884a70a02180c2768a51042a1bbc39c873b0ed21d443fc8e15086e20ec33a81fb053d00ee6fe8e1d0582019444c803b0d3616ec0c18e0f1c36384425f80a481d7038402d8dfd010e387463885a71aba02bc006850f19da03ac70880e70cd503ae070805b1bfa021c70e82c11aba108c26880eb1c1e06640c1858302b903ae02d80e10fba)) (q (ReplayFast.packedGroup 6 0x79a0c0c1dd134105f601381f282ef001c2fb40e7829a039c01380c282ab00ec0a640038006009c07b414d801603a47ee80ef027301840d0404b81261a3c02540c78016001c2c480c6824306a40e681bf0395047e2378c9c80f308a411e8078823332242378c9a822f35046cd80d11981038669e8cbb01a2365206cc33f066e083431c40cf9506002a063c0b701d102ee231867c816f19dc053823b09760dc2056c48f06a9022e29d85370319020615c8381070614640c040158b3a053409c8583130209dc17880150c420fa40cd404b800e002404082b901761adc0c583e306aa05340cd856f0096166203ec01d10da013203dc0230b9101e60ec81ac80df17ec2c3828d03ed019610a81fe80bf013c485405d9cc6092c0d3403f80360034312403b8a72009e00184590bf2009c333803b145a00fc1a984ad00c900fe01f8003008e055201fca2d076600fc01d80270bf211640018353095a017c02e804703e9017e1a9866700c90176269805c8077009c33384590e860d5402f803a80bb0384344403b804e1ddc22c85f906aa00ec3a186670a1213ac2988a4d03320e64001806500f6004201dc743004e199c22c85f906aa142452681990b4215c406c82ac804f009c2fc845900060d4c516805d00ca011c01d8e1c80cb105c4b5838b0cee0ff42c381771012186202ec45906a600fc0138557033100fe01385f908b2020c0328353145a105c1cf843b095a02e42438654804f085c389803f145a009c00883fd03ba25ac0be402788b20d4c1c383890cc61d6c10b8003004e125402e85370a66200a01fc81700de045c2248713000628b41d9807903a200fc045801100fa06b40f8810b1ca63a7c64a8dc7050e05cc08f403f945a0ecc03c81d100de045c00880ad035a07c401f407980de01e404580ad822e085c001898100fa163c75983111d6d022e2248981047e3b0a03cc06f022e112422c875b0bf21c4c00185b707f201f403c801106aa0d4c3be819d12d6105c164821110120e2c198861d0a9e12b404f8185032606a433f80b707aa23ac4a9814713a501e603e800300de045c22c875b0e2601e43ce86f300220d4c3be819d05920844198809f03e2278a03ec45900061bf41aa835308a61072037c4590eb617e410b871300060a940458a2d06a60ecc20b837900de02b403e832f1302088c1c588090a9e12b41fa8193019a031c25f817106d2033c0e381d1023204840128231046e15cc6458dbd001e182a11bce83191236ec732800f106108c66468e7f1b7e3a44007825e82430a940458a2d076611641a9837900de085c056898100061c4c2fc841700fa0cbc404838b095a064c25f875b0446153c1fa80cd02e20da40e381d10232187412d85c5024215cc1928ece82430c9476341198bf2116430e825b0e26000c08c83251d3e32542798dc68233000c142407d86a60e2c3be86b10d4a1874139807c815b17bc108406f88b20d4c5168417000601bc37e84530715022e001819c80bf0e7c032405d856a11640458230804f0ad41a98389070e04643ad8a2d0e2617f4013800304ca198c090848707ea02e421080c70a2608dc02e805f10aa18640c180ad05ce09ea11bc50d0a26187a0cfc5570a1a0a7207ac21b033d035e06b828708ee0094202899901ea268a056c631095e02b400184908123024400881dd005222a41fe8677052a08f417685870e8a071a0c4c3b505d206220c0c18105a503ee6c98d8301f635f210ccc5919a6003447a42098bb609ac055413f850e04fa0e9c00d003a063a091c37b0c91046651681d3046e121c3a14117822e00940018122822f045c00180110d0e353408c8c49001e08646b641198022045c1fe88a903e2096c00182fb1ad9045e059836b0022045c2c386770932046440d870111c6003c1b9411994de04645378011022e02cc6c085870cee09846bb411794de099c1048d9f022e367410b83111b29045e53781170413099c13685730af20a441048a2d1b1d0a461a984591b1d09b66c588c51036099e059836a84c329bc1338261001e1c4c40d8d5684c329bc130801084cf206c6294261894a1c7c3718703040e07c47c9881b09f6355a12fc47d0c0d097600f82fc82770aac7ca40b3827602ca108c96b05aa056a0bec21108950506225874f028205f212cc6770015094e2c283a0849f01b41e1872f04860272126c00f08d908fe2b98eca83cf003c0f34239801e121211ac5731d31074e1df83df03a508c6001835306aa025c20b889707921e7c0c9417f82fe177a113c00f040d08863c485b2843b0b040724219857e079a10ac00f002630d20c0c5190301082e6e7800f1931080604d824306a107de35e85ae838307040fb8c628283157c0a041ff98be003466c41fb81f201fc07b41f98d620d2a0fbc1c1002630da061c0c31bca15e46f440c38aea030a0f9c1f3196a15e465941f38aea15cc65e41e9994215d464d41e792821b8c314871f0e060db20b2c165080507860078c3883af15d469d407d80d601f204cc565013101f6055819700f9074e1aa835307121482099c133194d0706007800d19b902ce04582b5016506ae007800d19d1069e729881d1cd902ce2ff808b01660b4207cca9701f10696667857319a1067e1e8817a833b116415a8a2d06a6022c20b83c90aae0e2a0ccc54f095a13ac3a1418f8582) (ReplayFast.packedGroup 6 0x32147368475009634042508e6903ba00b42f6834903c6011c0888db702ce071c0ac8e6700ce060c2f280451269033605980c508fe106c250804b08ea1d5c4808d0907723a1a062c0b3009a322406284a11cfe399474187571cad0316001800a8167000c24440b18006002c18a82b903a20de403e40ab80621a4c2378dd4813b11bc6e84097835a06bc34082ec80230894008408d803a1992041c4f103a21694109817b06ca0342037ca5f03dd01ae001825880c7000c0058551012e0ea2023c467020d00f613a803c8083000c07d8d72807b0914037403b81be0c5415c824302a202b40188fdd0cee00ec090803d116e03a201ec11304d100ee0d8808d00dd00462f080110b060e941a180aa80730324066806b0fd900d605884c50215000e001803a804f03140f24003807200f42fe8041004e158c0018047006a058c7ee83a502b500d601c803d0bfa010401385630b0e040c00180470ae2080c171803503f2114430683c506a2107c03184e705de0a2a031c5871e06173c2b381cf032e001404e4039804e00f400180470082018c2fe85870ae2040c06f8499006a020c22885a10c1a00e41e2820306a20b8c20f82290ace065c3bd403d8082037c01e80270d1900f600180470082018c06f80830006011c0208063007a02cc23e8749004e0d3a01ec003008e02cc01e825b02fa003c0138127018500f600181390b8a00f40be40b3804e04aa020c003008e010401380910235025606c81ad035e176c17686a90662286a048c1dd0052036445483fd0bda024417686a9066214440c8406980d2078466f406980260034632404180d2000c19a8047004e010404a80b3069d010600183350ea60dbc020406980060cd40208047004e01a45378095066a1d4c40f80e4812b182407540698006009c012806906e60792034c003004a1b9c3cb822b018901060018047004a02542ff8027016601a4343803514de1114071813b0082234a09dcc3b04c6338a071cd210082350a04ac003066a000c02380270c12075c6a2408380da0f0c336808306a2038c20f84130a1608ba034c02703ba00a433b86050b0e0b5c034803480c70774014860501020ff4044806302760b5c04a4111843e088c055406983ba00a404088a905c6150c08884ef00d21e4a09cc02508fa04fa098cc8500fa36da042c0850f8e0342097c61905e20d5208ec3cf086203ba086c10d023703e400681f2821b266429c410986f601f2020c3cd0e7e190423584bf0081001e003819e820f001c08d4103800e0592074c0070539039e003857e81bf001c41c40db800e192a063c0070fb902f600384de811f001c04740ad800e3f7a04fc007129100d60038034812b001c2584081800e1e82037c0071f850136003887e8097001c78b4041800e110a01cc32f00dd00de2af80da80130f8c3c64007806e00e4073814d0846001c00585890f9605dc0e8804b001216941828283062e0cb415c8379009a0434049804101be2ad40d8825b04aa1d9c3ef808108f215cc08b805701c1013600380e70846002c01c8589009a0552045c0d101f102060aa800701ce108c00580390b1202dc025812a80f31a8c31086e50d550026073842301d2039c211800b007216240bb807904ea0e9413c8223006e244401c80e70846002c2c4817700f209d41d28223044a00243e58107000e04840ec809f129a0d54045818d08d608b4040831d04f2273c34582b906f206cc0ed820f082a096c0e8814d0ca60afc0b982fb0f6605244c785ab022d022e01c816d0b6901e60738423001600e42c48177036201e455a80e90072039c211800b00821624003804d816e013203cc0e70846002c01c858902ee076c0d881f10f960cb410282f305720e047df80e9023a1114140808b00f200e41f8812e80f300e410980e70846002c00380790bba11ac21587a900ef3c3c0f5404b81ce108c01c80c70096013603b834e806f00e401b80950f9601dc0268c9b009632da026c077012a00dc01c814d009a3b1c08680411df6074c69c404d803a01dc04a80390b1205dc0ec81d1029a039c21182b9018e0de41c0880f00963b14760804d1ba20afc05e80ad1a39012e01c8589009502b612381630b5a122c362828b04a101360a680e7001e04dc026866f088d01de01c80e708de053201bc0e70846002c08180390b1205dc0e88037021202b476482b900820de469d80d100ee364a056c103006e042401c858902ee076c0e887cb029a0a1c07384790c46001c09882b901020de47df85e31ba202dc32982bf0fae212c222821306aa02b42d28305139e0f6418c868a8263043401c410980721f2c65c810d193500de01c87cb01ce0e3408c80390b1205dc0a6828701ce11e42118007003a0ae404085e7099e08cc50289010e561cc42ad83cb076604c40b88147006e04e41aa810901d104e60038009121a209c0d980cd0485040e0a680e708f20a1c15d4039812a039c21180e9007203de07b81019fba04e204ac0e70846002a01cc0e708ee00942118007001600e445481dd07fa17b44db809500c604ec08183a2812b0254080403981ce108c0c08353088a1bdc01c851b03e506060738379076e1e2c0a68423054e002a0a6c53901ce108c005896b029905567fe80e6829b04e407440e7829a000c0aa80e7030a0afc023818102f9061615f8047004a))) (q (q (ReplayFast.packedGroup 6 0x1f0c0e040378006002400385ef0016037c0d182090366161c035826b009a17d405981b104de0cec01b861f08c600bc03181870172057c06440078006002c00480df000e011c135804d05061c241478317063200e4025806100e2000c005800901be0242038c2bf0f0207c40d8825b004a017a030c00300960114019801f049601740b483cb079a03240bf82308073000c005800901be09ac14783170e12001c023802d009a16243e582b9062a02d41bc81d100720f2c1f8819b06aa0ecc030824b0262115c00e848480c3000c00582b9000e00240168589016a1f2c18a80df04d60a3c18b870900720fc40cd8383036e0d54289832d066208340d8825b061a146418c868b07660f2c1f9804702ce013414182550eda1da47958f0f072611b4071836f04fa3b2c76886af1d9d001e001800b0012037c135828f062e0cc41968709005a0a0c048820d036206b412d854304e206ec030804b01ba02f401c83f1036e1e44047800680c3009408640539e1e278c015400980c20a0c040800900e2014c001806101020024038808b0062002c18a81d90b12105401d81b303b60ae4121838305060a5c1948959078e11a405081f1032e075410e87808117000c018800b062a07642c4841503660ae41c083830506014c14b83ef0b460ca2029c003001600c42c4803b0d261f2c04580b70162014c05540b7823e15cc06c408b8006002c3e58175016211b421f8caa80e3000c040800b00c200c4004831503b2074415c83790f96162414180d1065a03a4045820d016e06c412d80f104aa1da478780f305821e0436b80710ae60382079c00300160c540e882b906f21f2c08b857306de34ea068c00300160184004831503b60a3c001800b062a076c0ec81d105720e041bc80310f9603a404580b304a617d4137861f01e2066c2d083e30681022e04581f280e301a44cc8071003607f461c40719a66034465940098006002c03087cb0062162434680b700121a4c02b857318a202c46aa40578006002c3e580d90162354a004c0610d1a02b4038805705720e040a780090319015e00180610d1a1624005803101e20c540d980e90102076c0ec87cb050611ac02b828d0bea18d4059826f0c35015e001800b060a0cb410681b104b609540d284410ece1db43b487df04323c3c02b881f1b2903c605684e500e103a605680e7812601c2040c061010235cc48880c78006002c3e58c470062162405b80b11a950206030803f015a020403880030436002c3e585890076021406c815d190e1134645408591e6000c10d83d1010a36e46dd81611b79021600d821b001e1bc437186370f3a3df41ed40818006018401f800b00621f2c2c480810076021473a8c8d1cd236fc03385e6810b000c03082b900160c5401885890076076420a803f0366076c12183830f960a5c1948959078e118c23480a103e2065c0ea8115010a02c46db40858006002c0188589007602c40018db905963712040c061007e01c4056403f8006002c18a81d105720de405687cb012601b433c803f0102322c0688d06810307f4206403f8102278c3a68703090a00fc3b140819a12021464640618006018400588a905420204096800300160ff40ee802900ca050204bc00311da03ba030c09701020a0c03080030096009447680f280c3000c02580250016018407384c101e2129437187530e3e1c9c38188ed190e36e473184fb0dc207c423e87c113c6031a073c003004a23b46b840c781aa39d202ac003018e15cc6b98e7100aa3a0a063c0031aea39cc02a8e8a812f025c0408538812f020403082390b010206001804b0016039c4b5806101d20194057808101f6040c001800b12d60844032828d020e003c1988097018e1d2a04bc0030506002c0dc81c5035e25cc0ef825b043609543b7804f0fd6025c6fb404f8006375c0278dce820f000c005821106620a0c0838127035e25cc0ef825b043609543b3876d1e221eb408981c502561f0c64c412b8fd6025c66341278372044e063846c820f000c00581038aba16ca040c00301ce002c074896b00c2040c032c0030016020401481dd00c9040e001800b009603ec26085b281f7000c073800b01d208441468061050616cc001804b0f121ca43d687c31b1231343658d5081d3000c00580e9035a06bc0f8885e81ef000c1ba40eb8006360c01180031b06172476c407b8006313403d8caa81d3000c005828301d603a202fc00300bd03ae001800b03b20774073806100960a0c12d8277051602bc02fc25513321dbc02f81c081cf012c14180eb04b6039a075c0030506002c074c1b103e2230a073c2550ece1db478887ad00061f0c07740618006018400540e589822722071c0031a46336c32f8d1a81b3000c08c8ca6819b17b413f88a8817b155c38c80bc818b235c1d340bf879a0dec00f835e816725ac154407580ea16ca053c111038d0226058804a80e72024358896b0cb90186030804680cf006c4ca404b8006002c00180671cb23a940258a831d35019e033804b0469019e001815715062a82032c44b01120ff2030c0a70e5a08ec03084bb078a0e2a025c285071a012c02682bf01ee268403980bf00ca01b41e18f61049e08042ac82050eb1012e001804b001607740d781ad04b607c417d8e528097000c00580e70121011642b80c5026a0314059804d019a) (ReplayFast.packedGroup 6 0x17042c680690052077401a400d8026161c2c180170066007c0068015003b000c1ab801b0dce1bc43cb878b0032017403183cd1cea20747484019809a015200ac1f1003e081c006c003003e00cc00985870b06005c0f8801b03820034007802b121603140da8ccb009a336a009c06b002e001c00c85e10026010c01d401380020064504801b00d6005c0f880150482032c787824b03da0b040d58c41002631b200ac0030032006c0058001004a01ac00b81f1000e070407286f104261e2c3ce81cf03921f3400281d1007a035455a807300290066001801b004a01ac00b81f10032028c00e81c100f603ac2e586e306f61afc6ef870300910066001803b000200642fa800b00d6005c00d8007008e084c0e781c9005a2ad43b0867d088a244c202404783e2014200cc1f1000e006401d8047005a073c10980518d0607aa023c017003200ec03580438036244c065403b8006006c035801703e2001c0e08003004a2a9c37182130e06073c0e4802d03a231346a885151b05007600b81f10036090402980ca8033000c03580170036002c00080950ec206a40398621088a0064368802b01950066001801b002e00940f880a30382081c02a4017800607c400d800b000225ac00380df032e005c12d81a9062a012c00e837906a20d4c39783b300a20f1404f84450c2e183c30a819b003200ec0e4857105ba084c021840b044a16840f5868b0e9a1d4c37984bf1e221cec79587ad072a013c07e87c3008e180c643403b8006006c005800112d60de41a98145088a001c2c185870f76070c1fc804b0076011c10d83d5141e22540928a1e808f000c33c84410e1604e40ba8137189900ee001804b004e361c2208d5701ae35da013c00307ae012c218813d004315cc3f1401d8006002c00b81a9062a012c0f8801b000225ac032801d0042042c013858300b60edc27b878b088a0a2464f80671ba9009e001800b002e06a418a804b03e2007400380268043000c00e800b002e06a418a80df0096096c0f880070042009e0e48213076e01dc3c340218b0e11042e28678803b000c005801703520c54025800112d6065c06f81f10036001c03280f70216000c12d801d0b06161c73a85c51dc90076001800b0352072400e82250ea6377c4aa8caa802f000c00582050002037c00d81af004e118c02383510486005c3ac809a802f000c00588a9000e00044b5819701be07c400d806d002e16941098225007600840468aa700f202ac237824c80f3006c64680b11b7d0086001800b003622a406f80210ae601bc058805780ae3552037c11f0909015e6e9843f1b790086001800b003622a406f8057023200842e4800f013a021201dc003001622a402c857300750166001801b1bba02c4654403b8006002c454801b1bb602c465340178006002c000806d000a011c1a88379004e117c22288a912d6001c0cb80df03e2012c1c580790216008c00b803b0ea607ac10981cf0ada160c2c382e902de3b7c75e83111dc9005e001804b01be002c45481af03a2001403680790046042c00380170102016404181cf042601bc1c781ea8107160c2c38cc480b3008c00780e500b202a43054081800601b40028001000e1c7404085870bea073c18e864c8103000c00d800b1b862a0c6eb40798006002c00d8037003e13dc0018d71044e3542023c003004e111400581af03a222a406f801b07660d341e1809f05720064025804700f201f66c18c4d0212354203cc0df025201d600d84f706f6354c00780ca80c3353c62581231af9011e025801b008e018403784f706f63744007840480df000c00588a908d9018623b89c4808f000c025801b001606bc0e888a9007a0f3c2c781690266000c007837b1bb500f60018eb91b9e042464c403b8006006c376855d0415009e001800b115200040d7820506aa0d4c4ac83c5013e00c40de838b0d6201e200dc0030002040400540018006001c00580010036145c33b802903ba0ff402585830d1a071c0f88213006a07ac34180fe8037009c000868d03e6030c00d800f0076025c025403b804e030c05881f2804f000434681f3007a0d3c013804b0b1200ea013c00303e6011c013801b01de025c36887e70235011e00180ef0d02024c0fd403d80060004346803d004e160c01d804b07ca047201dc00300021a34003800b0076020c07c403d800603bc000868d001603d407680f90096162401d40018006001c00580df0002012c3e584f10b4a076c088803d0006000402582b906f2001c00584f103a21f2c0f9807d0185000600180070016000402380070bc2013406f806f009a0d3c001814b0015000600180070bc2002c02680df005a3f74030806f0102096c13a85f300ea000400185b315061e2408780ff017e003469340018006000408281e90b66194c0068789010e346a03ac07504ba07a203ac00300ea0bf400f810e8103000c00580df009a001c2f0802d1fba018403781b103e207cc08d801f040d01be2e681531f8a045400683cd003e05a2031c35f06f20d441d983931cca0dec64240618006002c0ee85ed014d011e2f688a9019a0cbc06d4037800631346258a83188d00760f8852905c207aa004c2bf00dd001e001800b0012037c135800703460a2c2c3806b007a007401b81f30236025c04480c2803b00dc003858700d600740f940398006)) (q (ReplayFast.packedGroup 5 0x3c3b7804e800b000c005800d035a001c1248009002a00042c18a090bc2004402583fd003600140098041002e0dec62b8c4301ae311a00bc0030b06002c0008a09001a06b40038249002a01cc0d88277074a00441fe85e1015e089402584f7088a0d5409783b302d6135a009c0030b06002c0008a09001a06b40038249002a006c00883fd0bc202bc02583cf014a05a4009800f053637ea00ac003001600340d68001036209dc1d282250b06004400385f50d8619342ef871d073a05e2009c0030016000400681ad036209dc1d28011009602942c1800707fa0a2446d860f0c2a2082002c003000e00242c1800b001a06b400081b104ee0e9411281cf000a006c00883fd0bc202bc02581d903a2004c1e7816901320702009c00300f9002600180130022012c005800d0362096c1fe801b0012037c00a802500ba16cc32982fd0f1200e200ac0030016002406f801b00260044025800d07fa005400f80170496007200bc0030026002c00480df0022012c00a801f1506000c005801b0022012c00681b104b60ff40e082fd00390056001800b01be006c008804b001a0ff4022803300e20a1c65740098006002c00d80130022012c00681ad03a20ff40048037002a236c0528cab149232a200ac03d01a6327a004c0030022012c005801b002600340d8825b07fa0054010801706f20dec1a984450046002403a8d828013086c0044023804e3632010c0030016006c00683fd035a07440088013002a012c09e80230042000c0058d8715063602011c3d5079a018401e4017803e08841af401580961b3c11882370a0e15cc0078056802700042c385f5074216840018011001600340d68001036209dc1d2800707fa1af432686450e3a1ac40ca8f8a8023005400980030016001c00681b10b4a0054109825b0012004200ac00300160004003800d036209dc4b585a50222084c12d8009007d00460018001001600340d8827712d6001c2d281110022006c1fe80c7010a01e2009c003001600341fe80d90ae601bc02c400d8006002c000896b000e003402585a50026044417a8015005e17d405d40158006003402580070b4a002c056801301820634235800112d6044417a81f1042607ac3a987ad0036162401881210f9606243108445085601640ba857312aa329a009c00d009602b400b80e7000e003402585a5002e08f2006c003002e002c0038029000600b4011800d0026160c00b81f1003600540418cab00562072016c00d0026161c00b8007005a04a40018133009a11b4019c00306ae033c022402d8006002c014c02903ba17b435481c6802b000c011800b0b92278c085874d0a4e) (q (ReplayFast.packedGroup 3 0x1c2fa81428027000c0028011001600341fe81b10d6206541aa8353077e0e2a007c00300160034002804d035a093c1fe801103a202bc02580090032063c0078573022e0dec660400f8006002c0068005009a06b412783fd0022012c65c8edd00fe34ea004c0030022002c00683fd000a013405781ad049e006c02581b104b6092c485828700bd001600180110096002c00681ad03a20ff400d8005007a000c0058001001a0ff4008804b0012160c504801b035a001423681d10026003c47940139bb2048c764400f8006006c00380090bc2002c00683fd000a004402581ad0362096c2368249002a02bc160880d04ae) (ReplayFast.packedGroup 1 0xc005800d000a000400387eb0b0e00441fe804d015e012c0d8825b00120bf400c4007801e000c00980110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31737 : (runProg 6 (evenMask 217) (s31737,get4 s31737 0) p31737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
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
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h11 h13 h21 h50 h66 h75 h77 h83 h85 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u9 := (R u13 (R u11 (R u1 Z417 1) 11) 13)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1121,Z5499,Z1121,Z1121⟩,⟨(R u48 Z2032 48),(R Z6660 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,(R Z7515 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z265,Z4934,Z265,Z265⟩,⟨Z1359,Z5748,Z1359,Z1359⟩,⟨Z2218,Z6805,Z2218,Z2218⟩,⟨Z3143,(R (R Z7720 u89 89) u116 116),Z3143,Z3143⟩⟩,⟨⟨Z486,Z5114,Z486,Z486⟩,⟨(R u32 Z1576 32),(R Z6012 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),(R Z6984 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3351,(R Z7847 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u11 Z743 11),Z5257,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u98 Z1845 98),(R Z6212 u116 116),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2613 113),Z7148,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4754,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨(R u83 Z1181 83),Z5561,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u112 Z2076 112),Z6702,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2998 u114 114),(R Z7540 u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z299 u66 66),Z4994,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1440 96),Z5813,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z6860,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3184,Z7775,Z3184,Z3184⟩⟩,⟨⟨(R u11 Z518 11),Z5147,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨Z1624,Z6074,Z1624,Z1624⟩,⟨(R u48 Z2405 48),Z7013,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3422⟩,⟨⟨Z900,Z5274,Z900,Z900⟩,⟨Z1906,(R Z6384 u118 118),Z1906,Z1906⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7204 u89 89),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3675⟩⟩,⟨⟨⟨Z159,Z4825,Z159,Z159⟩,⟨(R u96 Z1235 96),Z5658,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2134 u97 97),Z6730,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3045,(R Z7556 u116 116),Z3045,Z3045⟩⟩,⟨⟨Z342,Z5051,Z342,Z342⟩,⟨(R u21 Z1484 21),Z5860,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u13 Z2302 13),(R Z6877 u118 118),(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3252,(R (R Z7803 u116 116) u118 118),Z3252,Z3252⟩⟩,⟨⟨(R Z614 u75 75),Z5186,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1653 96),(R Z6126 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2458 48),(R Z7030 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3454⟩,⟨⟨(R u83 Z980 83),Z5304,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R u98 Z1955 98),(R Z6528 u89 89),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7245 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3761⟩⟩,⟨⟨⟨Z187,Z4913,Z187,Z187⟩,⟨Z1316,Z5720,Z1316,Z1316⟩,⟨(R u98 Z2177 98),Z6756,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3101,(R Z7704 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z403,Z5069,Z403,Z403⟩,⟨(R u32 Z1533 32),Z5946,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2335,(R Z6912 u118 118),Z2335,Z2335⟩,⟨Z3317,(R Z7824 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z690,Z5213,Z690,Z690⟩,⟨(R (R Z1789 u33 33) u51 51),Z6162,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z7088,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3542⟩,⟨⟨(R u83 Z1023 83),Z5414,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z2010,(R Z6608 u116 116),Z2010,Z2010⟩,⟨Z2838,Z7276,Z2838,Z2838⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5505,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2045 48),(R Z6670 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2965,(R Z7519 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z276,Z4947,Z276,Z276⟩,⟨(R u11 Z1379 11),Z5752,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2229,(R (R Z6833 u89 89) u116 116),Z2229,Z2229⟩,⟨Z3153,(R (R Z7724 u89 89) u118 118),Z3153,Z3153⟩⟩,⟨⟨Z492,Z5127,Z492,Z492⟩,⟨(R u32 Z1581 32),Z6020,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),(R Z6988 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3380⟩,⟨⟨(R Z774 u77 77),Z5261,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u98 Z1859 98),Z6224,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z7156,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4767,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R Z1198 u85 85),Z5581,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6710,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3009,Z7544,Z3009,Z3009⟩⟩,⟨⟨Z310,Z5003,Z310,Z310⟩,⟨(R u96 Z1450 96),Z5830,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z6864 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3207,Z7781,Z3207,Z3207⟩⟩,⟨⟨(R u11 Z530 11),Z5163,(R u11 Z530 11),(R u11 Z530 11)⟩,⟨(R u32 Z1635 32),(R Z6082 u118 118),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2411 48),(R Z7017 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3428⟩,⟨⟨Z920,Z5280,Z920,Z920⟩,⟨(R Z1918 u97 97),Z6394,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2748,(R Z7209 u116 116),Z2748,Z2748⟩,Z3701⟩⟩,⟨⟨⟨Z163,Z4860,Z163,Z163⟩,⟨(R u96 Z1242 96),Z5671,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2158 u34 34),Z6739,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3049,(R Z7560 u118 118),Z3049,Z3049⟩⟩,⟨⟨Z350,Z5057,Z350,Z350⟩,⟨(R (R Z1514 u85 85) u89 89),Z5865,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u13 Z2310 13),Z6882,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3260,(R Z7807 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R u13 Z622 13),Z5195,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1657 96),Z6138,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2467 48),Z7039,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3512⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z5309,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R Z1974 u118 118),Z6574,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2822,Z7258,Z2822,Z2822⟩,Z3820⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4922,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1328,Z5727,Z1328,Z1328⟩,⟨Z2185,Z6761,Z2185,Z2185⟩,⟨Z3108,(R Z7708 u89 89),Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z5077,(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R u96 Z1547 96),Z5956,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2344 u77 77),Z6916,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3323,Z7832,Z3323,Z3323⟩⟩,⟨⟨(R Z719 u77 77),Z5225,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1798,Z6178,Z1798,Z1798⟩,⟨(R u112 Z2487 112),Z7092,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3557⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5427,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2017,Z6616,Z2017,Z2017⟩,⟨Z2865,(R Z7280 u116 116),Z2865,Z2865⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u118 118),Z5534,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2058 112),(R Z6682 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,Z7532,Z2984,Z2984⟩⟩,⟨⟨Z283,Z4968,Z283,Z283⟩,⟨Z1413,Z5776,Z1413,Z1413⟩,⟨(R Z2238 u75 75),(R Z6837 u89 89),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3157,(R Z7728 u89 89),Z3157,Z3157⟩⟩,⟨⟨Z501,Z5138,Z501,Z501⟩,⟨(R u96 Z1601 96),Z6034,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),Z7001,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5265,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6232,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u50 Z2643 50),(R Z7161 u116 116),(R u50 Z2643 50),(R u50 Z2643 50)⟩,Z3658⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4775,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u32 Z1212 32),Z5585,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2110,Z6717,Z2110,Z2110⟩,⟨Z3031,Z7548,Z3031,Z3031⟩⟩,⟨⟨(R Z323 u5 5),Z5024,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1457 96),Z5834,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),Z6868,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3232,(R Z7786 u116 116),Z3232,Z3232⟩⟩,⟨⟨(R u11 (R Z536 u9 9) 11),Z5173,(R u11 (R Z536 u9 9) 11),(R u11 (R Z536 u9 9) 11)⟩,⟨(R u96 Z1645 96),Z6092,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),Z7021,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3436⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5286,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1923 u97 97),(R Z6504 u89 89),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u50 Z2752 50),Z7213,(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3708⟩⟩,⟨⟨⟨Z173,Z4898,Z173,Z173⟩,⟨Z1255,Z5692,Z1255,Z1255⟩,⟨(R u98 Z2164 98),(R Z6743 u118 118),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3074,Z7566,Z3074,Z3074⟩⟩,⟨⟨Z354,Z5061,Z354,Z354⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5870,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u13 Z2314 13),(R Z6896 u118 118),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7811 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z5199,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6146 u116 116),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2474 112),Z7046,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3522⟩,⟨⟨Z989,Z5363,Z989,Z989⟩,⟨Z1993,(R Z6584 u118 118),Z1993,Z1993⟩,⟨Z2829,(R Z7266 u116 116),Z2829,Z2829⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4926,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1347,Z5733,Z1347,Z1347⟩,⟨Z2200,Z6797,Z2200,Z2200⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7712 u89 89) u116 116),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z473,Z5093,Z473,Z473⟩,⟨(R u96 Z1558 96),Z5964,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,Z6952,Z2348,Z2348⟩,⟨Z3327,(R (R Z7836 u116 116) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z724,Z5236,Z724,Z724⟩,⟨(R Z1813 u97 97),(R Z6191 u89 89),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7121 u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3564⟩,⟨⟨Z1095,Z5459,Z1095,Z1095⟩,⟨Z2021,(R Z6636 u118 118),Z2021,Z2021⟩,⟨(R Z2890 u118 118),(R Z7284 u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨Z88,Z4734,Z88,Z88⟩,⟨(R u21 Z1163 21),Z5541,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2070 112),Z6692,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2993 u114 114),Z7536,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z294 u66 66),Z4978,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1426 32),Z5807,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,Z6856,Z2242,Z2242⟩,⟨Z3175,(R Z7770 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R Z509 u66 66),Z5143,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1605 96),Z6048,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,Z7008,Z2401,Z2401⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5269,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1899,Z6370,Z1899,Z1899⟩,⟨Z2648,(R Z7165 u118 118),Z2648,Z2648⟩,Z3666⟩⟩,⟨⟨⟨Z153,Z4805,Z153,Z153⟩,⟨(R u32 Z1219 32),Z5603,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2122,(R Z6725 u116 116),Z2122,Z2122⟩,⟨Z3041,(R (R Z7552 u116 116) u118 118),Z3041,Z3041⟩⟩,⟨⟨Z333,Z5035,Z333,Z333⟩,⟨(R u21 (R u13 Z1474 13) 21),Z5852,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨(R u112 Z2285 112),(R Z6873 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3236,(R Z7797 u116 116),Z3236,Z3236⟩⟩,⟨⟨(R u11 Z574 11),Z5182,(R u11 Z574 11),(R u11 Z574 11)⟩,⟨(R u96 Z1649 96),Z6102,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R Z7025 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3446⟩,⟨⟨(R u83 Z970 83),Z5293,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1934,(R Z6520 u89 89),Z1934,Z1934⟩,⟨Z2795,(R Z7241 u89 89),Z2795,Z2795⟩,Z3756⟩⟩,⟨⟨⟨Z177,Z4904,Z177,Z177⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5704,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u98 Z2170 98),Z6747,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3081,(R (R Z7700 u89 89) u118 118),Z3081,Z3081⟩⟩,⟨⟨Z378,Z5065,Z378,Z378⟩,⟨(R u32 Z1523 32),Z5887,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,Z6908,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7819 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u13 Z676 13),Z5205,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1783,Z6154,Z1783,Z1783⟩,⟨(R u112 Z2478 112),Z7050,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3530⟩,⟨⟨(R u83 Z1016 83),Z5372,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z2002,Z6592,Z2002,Z2002⟩,⟨Z2834,Z7271,Z2834,Z2834⟩,Z3830⟩⟩,⟨⟨⟨Z260,Z4930,Z260,Z260⟩,⟨Z1353,Z5744,Z1353,Z1353⟩,⟨(R u11 Z2205 11),(R Z6801 u118 118),(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3134,(R Z7716 u89 89),Z3134,Z3134⟩⟩,⟨⟨Z478,Z5104,Z478,Z478⟩,⟨Z1572,Z5998,Z1572,Z1572⟩,⟨(R u48 Z2352 48),Z6956,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3335,(R Z7841 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u13 Z738 13),Z5247,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1818,Z6202,Z1818,Z1818⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7139 u116 116),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3615⟩,⟨⟨(R u21 Z1102 21),Z5480,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2026,Z6648,Z2026,Z2026⟩,⟨(R u113 Z2927 113),Z7291,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3876,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1133,Z5501,Z1133,Z1133⟩,⟨(R u48 Z2038 48),(R Z6664 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,(R (R Z7516 u89 89) u116 116),Z2958,Z2958⟩⟩,⟨⟨Z267,Z4935,Z267,Z267⟩,⟨Z1360,Z5749,Z1360,Z1360⟩,⟨Z2223,(R Z6830 u89 89),Z2223,Z2223⟩,⟨Z3145,(R (R Z7721 u89 89) u116 116),Z3145,Z3145⟩⟩,⟨⟨Z488,Z5116,Z488,Z488⟩,⟨(R u32 Z1578 32),Z6014,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),(R Z6985 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3352⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5258,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u98 Z1846 98),(R Z6214 u118 118),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z7152 u116 116),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4757,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u83 Z1191 83),Z5562,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2083,Z6704,Z2083,Z2083⟩,⟨Z2999,(R Z7541 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z300,Z4996,Z300,Z300⟩,⟨(R u96 Z1444 96),Z5814,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z6861,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3190,(R Z7776 u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u11 Z519 11),Z5152,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1628 32),Z6076,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),Z7014,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3424⟩,⟨⟨(R u50 Z901 50),Z5275,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1907,Z6386,Z1907,Z1907⟩,⟨(R u50 Z2745 50),Z7206,(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3677⟩⟩,⟨⟨⟨Z160,Z4843,Z160,Z160⟩,⟨(R u96 Z1236 96),Z5659,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2135 u97 97),Z6731,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3046,(R Z7557 u118 118),Z3046,Z3046⟩⟩,⟨⟨Z347,Z5053,Z347,Z347⟩,⟨(R u13 Z1485 13),Z5862,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u13 Z2304 13),Z6878,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3255,(R Z7804 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R Z616 u75 75),Z5189,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1654 96),(R Z6128 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2461 48),Z7031,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3455⟩,⟨⟨(R u83 Z981 83),Z5305,(R u83 Z981 83),(R u83 Z981 83)⟩,⟨(R u98 Z1957 98),(R Z6532 u89 89),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7246 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3762⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4915,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1317,Z5721,Z1317,Z1317⟩,⟨(R u98 Z2179 98),Z6757,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3103 u116 116),(R Z7705 u89 89),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z404,Z5070,Z404,Z404⟩,⟨(R u32 Z1534 32),Z5950,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,Z6913,Z2338,Z2338⟩,⟨Z3319,Z7827,Z3319,Z3319⟩⟩,⟨⟨Z697,Z5216,Z697,Z697⟩,⟨(R (R Z1791 u33 33) u51 51),Z6164,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z7089 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3543⟩,⟨⟨Z1029,Z5417,Z1029,Z1029⟩,⟨Z2014,(R Z6610 u118 118),Z2014,Z2014⟩,⟨Z2839,Z7277,Z2839,Z2839⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3880,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5506,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u48 Z2047 48),(R Z6672 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2978,(R Z7520 u89 89),Z2978,Z2978⟩⟩,⟨⟨Z277,Z4950,Z277,Z277⟩,⟨(R u83 Z1395 83),Z5760,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2232,(R (R Z6834 u89 89) u118 118),Z2232,Z2232⟩,⟨Z3154,(R (R Z7725 u89 89) u118 118),Z3154,Z3154⟩⟩,⟨⟨Z495,Z5132,Z495,Z495⟩,⟨(R u32 Z1582 32),Z6022,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R Z6989 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3384⟩,⟨⟨(R Z775 u75 75),Z5262,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1869 u116 116),Z6226,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u50 Z2639 50),(R (R Z7158 u116 116) u118 118),(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4769,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,Z5582,Z1201,Z1201⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6712,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3018,Z7545,Z3018,Z3018⟩⟩,⟨⟨Z320,Z5004,Z320,Z320⟩,⟨(R u96 Z1451 96),Z5831,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),Z6865,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3208 u118 118),(R (R Z7782 u116 116) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u11 Z531 11),Z5164,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1642 32),(R Z6084 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),Z7018,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3430⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5281,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1919 u97 97),Z6398,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2749,(R Z7210 u118 118),Z2749,Z2749⟩,Z3703⟩⟩,⟨⟨⟨Z164,Z4868,Z164,Z164⟩,⟨(R u96 Z1244 96),Z5679,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2159,Z6740,Z2159,Z2159⟩,⟨Z3050,Z7563,Z3050,Z3050⟩⟩,⟨⟨Z351,Z5058,Z351,Z351⟩,⟨(R (R Z1515 u77 77) u89 89),Z5866,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u13 Z2311 13),Z6884,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3261,(R Z7808 u118 118),Z3261,Z3261⟩⟩,⟨⟨(R u13 Z628 13),Z5196,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1658 96),Z6140,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),(R Z7042 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3515⟩,⟨⟨(R u83 (R Z985 u81 81) 83),Z5310,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1977,(R Z6578 u116 116),Z1977,Z1977⟩,⟨Z2823,(R Z7259 u116 116),Z2823,Z2823⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4923,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,Z5728,Z1330,Z1330⟩,⟨Z2189,Z6762,Z2189,Z2189⟩,⟨Z3109,(R Z7709 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z459,Z5080,Z459,Z459⟩,⟨(R u96 Z1549 96),Z5958,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2345 u77 77),(R Z6948 u89 89),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3324,(R (R Z7833 u116 116) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z720 u77 77),Z5227,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1799,Z6179,Z1799,Z1799⟩,⟨(R u113 Z2511 113),Z7094,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3559⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5430,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2018,Z6618,Z2018,Z2018⟩,⟨Z2866,(R Z7281 u116 116),Z2866,Z2866⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,Z5537,Z1148,Z1148⟩,⟨(R u112 Z2061 112),(R Z6684 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,(R Z7533 u116 116),Z2985,Z2985⟩⟩,⟨⟨Z287,Z4969,Z287,Z287⟩,⟨(R u32 Z1414 32),Z5785,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2239 u75 75),(R Z6838 u89 89),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3158,(R Z7729 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z504,Z5140,Z504,Z504⟩,⟨(R u96 Z1602 96),Z6035,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),Z7002,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5266,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6358 u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2645,(R Z7162 u116 116),Z2645,Z2645⟩,Z3660⟩⟩,⟨⟨⟨Z141,Z4778,Z141,Z141⟩,⟨(R u32 Z1215 32),Z5586,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2113,(R Z6720 u89 89),Z2113,Z2113⟩,⟨Z3032,Z7549,Z3032,Z3032⟩⟩,⟨⟨(R Z326 u5 5),Z5028,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1458 96),Z5836,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),(R (R Z6869 u116 116) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3233,(R Z7787 u118 118),Z3233,Z3233⟩⟩,⟨⟨(R u11 (R Z538 u9 9) 11),Z5178,(R u11 (R Z538 u9 9) 11),(R u11 (R Z538 u9 9) 11)⟩,⟨(R u96 Z1646 96),Z6094,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),(R (R Z7022 u116 116) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3437⟩,⟨⟨(R u83 Z967 83),Z5287,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1924,(R (R Z6510 u89 89) u116 116),Z1924,Z1924⟩,⟨(R u50 Z2753 50),Z7214,(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3710⟩⟩,⟨⟨⟨Z174,Z4900,Z174,Z174⟩,⟨(R (R Z1275 u9 9) u17 17),Z5695,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2165,Z6744,Z2165,Z2165⟩,⟨Z3075,(R Z7697 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z359,Z5062,Z359,Z359⟩,⟨(R u32 Z1520 32),Z5871,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u13 Z2315 13),Z6900,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7814,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z5200,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z6148 u116 116),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2475 112),(R Z7047 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3524⟩,⟨⟨Z1005,Z5365,Z1005,Z1005⟩,⟨Z1994,Z6586,Z1994,Z1994⟩,⟨Z2830,(R Z7267 u118 118),Z2830,Z2830⟩,Z3827⟩⟩,⟨⟨⟨Z247,Z4927,Z247,Z247⟩,⟨Z1348,Z5738,Z1348,Z1348⟩,⟨(R u11 Z2202 11),Z6798,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7713 u89 89) u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z474,Z5097,Z474,Z474⟩,⟨(R u96 Z1559 96),Z5974,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),(R Z6953 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,(R Z7837 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u13 (R u11 Z735 11) 13),Z5237,(R u13 (R u11 Z735 11) 13),(R u13 (R u11 Z735 11) 13)⟩,⟨(R Z1814 u97 97),(R Z6192 u89 89),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R (R Z7122 u89 89) u116 116),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3566⟩,⟨⟨(R u21 Z1096 21),Z5460,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2022,Z6640,Z2022,Z2022⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7286 u118 118),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4739,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1164 21),Z5543,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2071 112),Z6696,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2994 u114 114),Z7537,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z295 u66 66),Z4979,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1430 32),Z5809,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),(R Z6857 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3180,(R Z7771 u118 118),Z3180,Z3180⟩⟩,⟨⟨(R Z510 u66 66),Z5144,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1606 96),(R Z6058 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z7009,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3412⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5270,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1900,(R Z6378 u116 116),Z1900,Z1900⟩,⟨(R u113 Z2718 113),(R Z7166 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3668⟩⟩,⟨⟨⟨Z154,Z4812,Z154,Z154⟩,⟨(R u32 Z1221 32),Z5624,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2130 u97 97),Z6727,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3042,(R Z7553 u116 116),Z3042,Z3042⟩⟩,⟨⟨Z334,Z5042,Z334,Z334⟩,⟨(R u13 Z1476 13),Z5854,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u112 Z2286 112),(R Z6874 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3248,(R Z7798 u118 118),Z3248,Z3248⟩⟩,⟨⟨Z591,Z5183,Z591,Z591⟩,⟨(R u96 Z1650 96),Z6104,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R Z7026 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3447⟩,⟨⟨(R u83 Z971 83),Z5298,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R Z1946 u34 34),(R Z6522 u89 89),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2796,(R (R Z7242 u89 89) u116 116),Z2796,Z2796⟩,Z3758⟩⟩,⟨⟨⟨Z184,Z4907,Z184,Z184⟩,⟨Z1307,Z5705,Z1307,Z1307⟩,⟨(R u98 Z2171 98),Z6750,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3094,(R Z7701 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z379,Z5066,Z379,Z379⟩,⟨(R u32 Z1530 32),(R Z5930 u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2329,Z6909,Z2329,Z2329⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7820 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u13 Z677 13),Z5206,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6156,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z7084 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3531⟩,⟨⟨(R u83 Z1017 83),Z5380,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z2004,Z6594,Z2004,Z2004⟩,⟨Z2835,(R Z7272 u116 116),Z2835,Z2835⟩,Z3831⟩⟩,⟨⟨⟨Z261,Z4931,Z261,Z261⟩,⟨(R Z1354 u89 89),Z5745,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u11 Z2208 11),Z6802,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3138,(R Z7717 u89 89),Z3138,Z3138⟩⟩,⟨⟨Z479,Z5106,Z479,Z479⟩,⟨(R u32 Z1573 32),Z6002,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),Z6957,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3337,(R Z7842 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u13 Z739 13),Z5250,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1828,Z6203,Z1828,Z1828⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7140 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3616⟩,⟨⟨(R u21 Z1104 21),Z5484,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2027,Z6652,Z2027,Z2027⟩,⟨(R u113 Z2930 113),Z7292,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,Z5502,Z1138,Z1138⟩,⟨(R u48 Z2039 48),(R Z6666 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,(R (R Z7517 u89 89) u118 118),Z2959,Z2959⟩⟩,⟨⟨(R Z270 u5 5),Z4936,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u11 Z1370 11),Z5750,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨Z2226,(R Z6831 u89 89),Z2226,Z2226⟩,⟨Z3151,(R (R Z7722 u89 89) u116 116),Z3151,Z3151⟩⟩,⟨⟨Z489,Z5122,Z489,Z489⟩,⟨(R u32 Z1579 32),Z6016,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),(R (R Z6986 u89 89) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3359⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5259,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u98 Z1848 98),(R Z6216 u118 118),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2615 113),(R Z7153 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4760,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨(R u83 Z1192 83),Z5563,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2084,Z6706,Z2084,Z2084⟩,⟨Z3005,Z7542,Z3005,Z3005⟩⟩,⟨⟨Z308,Z5001,Z308,Z308⟩,⟨(R u96 Z1445 96),Z5815,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),Z6862,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3191,(R Z7777 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u11 Z522 11),Z5160,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1629 32),(R Z6078 u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),Z7015,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3425⟩,⟨⟨(R u50 Z902 50),Z5277,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1911,Z6390,Z1911,Z1911⟩,⟨(R u50 Z2746 50),Z7207,(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3680⟩⟩,⟨⟨⟨Z161,Z4848,Z161,Z161⟩,⟨(R u96 Z1238 96),Z5661,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,Z6734,Z2136,Z2136⟩,⟨Z3047,(R Z7558 u118 118),Z3047,Z3047⟩⟩,⟨⟨Z348,Z5054,Z348,Z348⟩,⟨(R u21 (R u13 Z1486 13) 21),Z5863,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨(R u13 Z2305 13),Z6879,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3256,(R Z7805 u116 116),Z3256,Z3256⟩⟩,⟨⟨Z617,Z5192,Z617,Z617⟩,⟨(R u96 Z1655 96),Z6134,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2463 48),Z7035,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3456⟩,⟨⟨(R u83 Z982 83),Z5306,(R u83 Z982 83),(R u83 Z982 83)⟩,⟨(R u98 Z1963 98),Z6570,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2818,(R Z7247 u89 89),Z2818,Z2818⟩,Z3763⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4916,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1325,Z5723,Z1325,Z1325⟩,⟨(R u98 Z2180 98),(R Z6758 u116 116),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R Z3104 u116 116),(R (R Z7706 u89 89) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z405,Z5071,Z405,Z405⟩,⟨(R u32 Z1535 32),Z5951,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,Z6914,Z2342,Z2342⟩,⟨Z3320,Z7828,Z3320,Z3320⟩⟩,⟨⟨Z715,Z5217,Z715,Z715⟩,⟨Z1796,Z6168,Z1796,Z1796⟩,⟨(R u112 Z2484 112),(R Z7090 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3553⟩,⟨⟨(R Z1041 u116 116),Z5422,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2015,(R Z6612 u118 118),Z2015,Z2015⟩,⟨Z2841,(R (R Z7278 u116 116) u118 118),Z2841,Z2841⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5508,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2048 48),(R Z6676 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2979,(R Z7521 u89 89),Z2979,Z2979⟩⟩,⟨⟨Z281,Z4966,Z281,Z281⟩,⟨(R u83 Z1404 83),Z5764,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2236,(R Z6835 u89 89),Z2236,Z2236⟩,⟨Z3155,(R (R Z7726 u89 89) u118 118),Z3155,Z3155⟩⟩,⟨⟨Z497,Z5133,Z497,Z497⟩,⟨(R u96 Z1599 96),Z6030,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R Z6990 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3385⟩,⟨⟨Z777,Z5263,Z777,Z777⟩,⟨Z1871,Z6228,Z1871,Z1871⟩,⟨(R u50 Z2640 50),(R Z7159 u116 116),(R u50 Z2640 50),(R u50 Z2640 50)⟩,Z3654⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z4773,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u32 Z1203 32),Z5583,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6713,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7546 u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z321 u5 5),Z5007,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u96 Z1452 96),Z5832,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),Z6866,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3210 u118 118),(R Z7783 u116 116),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u11 (R Z533 u9 9) 11),Z5167,(R u11 (R Z533 u9 9) 11),(R u11 (R Z533 u9 9) 11)⟩,⟨(R u96 Z1643 96),Z6086,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z7019,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3433⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5283,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1920 u97 97),(R Z6498 u89 89),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2750,Z7211,Z2750,Z2750⟩,Z3704⟩⟩,⟨⟨⟨Z165,Z4875,Z165,Z165⟩,⟨(R u96 Z1245 96),Z5681,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2161 u34 34),Z6741,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3051,Z7564,Z3051,Z3051⟩⟩,⟨⟨Z352,Z5059,Z352,Z352⟩,⟨(R (R Z1516 u77 77) u85 85),Z5868,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2312,Z6887,Z2312,Z2312⟩,⟨Z3262,(R Z7809 u118 118),Z3262,Z3262⟩⟩,⟨⟨(R u13 Z634 13),Z5197,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u98 Z1749 98),Z6142,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2472 112),Z7044,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3519⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z5312,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1989,(R Z6580 u116 116),Z1989,Z1989⟩,⟨Z2827,(R Z7260 u118 118),Z2827,Z2827⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4924,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1332,Z5730,Z1332,Z1332⟩,⟨(R u11 Z2193 11),Z6763,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3115,(R Z7710 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z471,Z5083,Z471,Z471⟩,⟨(R u96 Z1556 96),Z5960,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2346 u77 77),Z6950,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3325,(R (R Z7834 u116 116) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z721 u77 77),Z5230,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1800,Z6180,Z1800,Z1800⟩,⟨(R u113 Z2512 113),(R Z7119 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3560⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5453,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2019,Z6622,Z2019,Z2019⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z7282 u116 116),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1151 21),Z5538,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2064 112),(R Z6686 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,(R Z7534 u118 118),Z2988,Z2988⟩⟩,⟨⟨Z289,Z4971,Z289,Z289⟩,⟨(R u32 Z1419 32),Z5788,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2240 u75 75),Z6848,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3163,(R Z7732 u89 89),Z3163,Z3163⟩⟩,⟨⟨(R Z506 u66 66),Z5141,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1603 96),Z6036,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),(R Z7003 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5267,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6365,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2646,(R Z7163 u118 118),Z2646,Z2646⟩,Z3663⟩⟩,⟨⟨⟨Z146,Z4779,Z146,Z146⟩,⟨(R u32 Z1216 32),Z5592,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2115,Z6722,Z2115,Z2115⟩,⟨Z3035,Z7550,Z3035,Z3035⟩⟩,⟨⟨Z329,Z5030,Z329,Z329⟩,⟨Z1466,Z5837,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R Z6871 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,(R Z7788 u118 118),Z3234,Z3234⟩⟩,⟨⟨Z565,Z5179,Z565,Z565⟩,⟨(R u96 Z1647 96),Z6096,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),(R Z7023 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3443⟩,⟨⟨(R u83 Z968 83),Z5288,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1927,(R (R Z6512 u89 89) u116 116),Z1927,Z1927⟩,⟨Z2754,(R Z7239 u89 89),Z2754,Z2754⟩,Z3715⟩⟩,⟨⟨⟨Z175,Z4901,Z175,Z175⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5697,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u98 Z2167 98),Z6745,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3077,(R Z7698 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z360,Z5063,Z360,Z360⟩,⟨(R u32 Z1521 32),Z5872,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2316,Z6903,Z2316,Z2316⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7815,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z5201,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z6150 u118 118),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2476 112),(R Z7048 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3525⟩,⟨⟨(R Z1010 u19 19),Z5368,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1996,Z6588,Z1996,Z1996⟩,⟨Z2831,Z7268,Z2831,Z2831⟩,Z3828⟩⟩,⟨⟨⟨Z258,Z4928,Z258,Z258⟩,⟨Z1350,Z5741,Z1350,Z1350⟩,⟨Z2203,Z6799,Z2203,Z2203⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7714 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z475,Z5100,Z475,Z475⟩,⟨(R u96 Z1560 96),(R Z5986 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R Z6954 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,(R Z7838 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u13 (R u11 Z736 11) 13),Z5241,(R u13 (R u11 Z736 11) 13),(R u13 (R u11 Z736 11) 13)⟩,⟨(R Z1815 u97 97),Z6198,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R (R Z7123 u89 89) u118 118),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3613⟩,⟨⟨(R u21 Z1100 21),Z5473,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2024,Z6644,Z2024,Z2024⟩,⟨(R u113 Z2921 113),Z7287,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4745,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,⟨(R Z1173 u19 19),Z5555,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u112 Z2073 112),Z6698,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2996 u114 114),Z7538,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z296 u66 66),Z4983,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1431 32),Z5810,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),(R Z6858 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3181,Z7773,Z3181,Z3181⟩⟩,⟨⟨(R Z511 u66 66),Z5145,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1607 96),(R Z6060 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),(R Z7010 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3413⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5271,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1901,(R Z6380 u116 116),Z1901,Z1901⟩,⟨(R u113 Z2719 113),Z7167,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3670⟩⟩,⟨⟨⟨Z156,Z4816,Z156,Z156⟩,⟨(R u96 Z1229 96),Z5649,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2131 u97 97),Z6728,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3043,(R Z7554 u116 116),Z3043,Z3043⟩⟩,⟨⟨Z335,Z5044,Z335,Z335⟩,⟨(R u13 Z1482 13),Z5857,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u112 Z2287 112),(R Z6875 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3250,Z7799,Z3250,Z3250⟩⟩,⟨⟨(R Z612 u75 75),Z5184,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1651 96),Z6114,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),(R Z7027 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3449⟩,⟨⟨(R u83 Z972 83),Z5300,(R u83 Z972 83),(R u83 Z972 83)⟩,⟨(R Z1950 u34 34),(R Z6524 u89 89),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2797,(R (R Z7243 u89 89) u118 118),Z2797,Z2797⟩,Z3759⟩⟩,⟨⟨⟨Z185,Z4909,Z185,Z185⟩,⟨Z1311,Z5706,Z1311,Z1311⟩,⟨Z2172,(R Z6753 u89 89),Z2172,Z2172⟩,⟨(R Z3099 u116 116),(R Z7702 u89 89),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z380,Z5067,Z380,Z380⟩,⟨(R u32 Z1531 32),(R Z5934 u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2332,Z6910,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7822 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u13 Z679 13),Z5211,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R Z1787 u33 33),Z6158,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2480 112),Z7086,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3533⟩,⟨⟨(R u83 Z1018 83),Z5381,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z2007,Z6602,Z2007,Z2007⟩,⟨Z2836,(R Z7273 u118 118),Z2836,Z2836⟩,Z3832⟩⟩,⟨⟨⟨Z262,Z4932,Z262,Z262⟩,⟨(R Z1355 u89 89),Z5746,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u11 Z2209 11),Z6803,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3139,(R (R (R Z7718 u89 89) u116 116) u118 118),Z3139,Z3139⟩⟩,⟨⟨(R Z483 u9 9),Z5107,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1574 32),(R Z6006 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),Z6958,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3339,(R Z7843 u118 118),Z3339,Z3339⟩⟩,⟨⟨(R u11 Z741 11),Z5252,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1843,Z6204,Z1843,Z1843⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7146 u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3617⟩,⟨⟨(R u21 Z1105 21),Z5486,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2028,(R (R Z6656 u116 116) u118 118),Z2028,Z2028⟩,⟨(R u113 Z2933 113),(R Z7513 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1142 u85 85),Z5503,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2044 48),(R Z6668 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2962,(R Z7518 u89 89),Z2962,Z2962⟩⟩,⟨⟨(R Z272 u5 5),Z4941,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u11 Z1376 11),Z5751,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨Z2227,(R Z6832 u89 89),Z2227,Z2227⟩,⟨Z3152,(R (R Z7723 u89 89) u118 118),Z3152,Z3152⟩⟩,⟨⟨Z491,Z5123,Z491,Z491⟩,⟨(R u32 Z1580 32),Z6018,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),(R (R Z6987 u89 89) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3375⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5260,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u98 Z1857 98),Z6222,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z7154,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u83 Z1193 83),Z5564,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6708,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3006,Z7543,Z3006,Z3006⟩⟩,⟨⟨Z309,Z5002,Z309,Z309⟩,⟨(R u96 Z1446 96),Z5816,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),(R Z6863 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3205 u118 118),Z7779,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u11 Z529 11),Z5161,(R u11 Z529 11),(R u11 Z529 11)⟩,⟨(R u32 Z1631 32),(R Z6080 u116 116),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2410 48),(R Z7016 u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3427⟩,⟨⟨(R u50 Z903 50),Z5279,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1913,Z6392,Z1913,Z1913⟩,⟨(R u50 Z2747 50),Z7208,(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3699⟩⟩,⟨⟨⟨Z162,Z4854,Z162,Z162⟩,⟨(R u96 Z1241 96),Z5666,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2146,(R Z6737 u89 89),Z2146,Z2146⟩,⟨Z3048,(R Z7559 u118 118),Z3048,Z3048⟩⟩,⟨⟨Z349,Z5056,Z349,Z349⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5864,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u13 Z2308 13),Z6880,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3258,(R Z7806 u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u13 Z621 13),Z5193,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1656 96),Z6136,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2466 48),Z7036,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3510⟩,⟨⟨(R u83 (R Z983 u81 81) 83),Z5307,(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨(R u98 Z1968 98),Z6572,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2821,Z7257,Z2821,Z2821⟩,Z3764⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4921,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1327,Z5724,Z1327,Z1327⟩,⟨(R u98 Z2182 98),Z6760,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3105,(R (R Z7707 u89 89) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z441 65),Z5072,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1546 96),Z5954,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2343 u77 77),Z6915,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3321,Z7829,Z3321,Z3321⟩⟩,⟨⟨(R Z718 u77 77),Z5221,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1797,Z6177,Z1797,Z1797⟩,⟨(R u112 Z2485 112),Z7091,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3555⟩,⟨⟨(R u21 Z1044 21),Z5423,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2016,Z6614,Z2016,Z2016⟩,⟨Z2864,(R Z7279 u116 116),Z2864,Z2864⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5524,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u48 Z2050 48),(R Z6680 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2982,Z7531,Z2982,Z2982⟩⟩,⟨⟨Z282,Z4967,Z282,Z282⟩,⟨(R (R Z1409 u75 75) u89 89),Z5775,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2237 u75 75),(R Z6836 u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3156,(R Z7727 u89 89),Z3156,Z3156⟩⟩,⟨⟨Z498,Z5137,Z498,Z498⟩,⟨(R u96 Z1600 96),Z6032,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R Z6991 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3388⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5264,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1873,Z6230,Z1873,Z1873⟩,⟨(R u50 Z2642 50),(R Z7160 u116 116),(R u50 Z2642 50),(R u50 Z2642 50)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1209 32),Z5584,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6714,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7547 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z322 u5 5),Z5013,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1456 96),Z5833,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),Z6867,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3222,(R Z7784 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u11 (R Z534 u9 9) 11),Z5171,(R u11 (R Z534 u9 9) 11),(R u11 (R Z534 u9 9) 11)⟩,⟨(R u96 Z1644 96),Z6090,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),Z7020,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3434⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5284,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1922 u97 97),(R Z6502 u89 89),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u50 Z2751 50),Z7212,(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3706⟩⟩,⟨⟨⟨Z172,Z4889,Z172,Z172⟩,⟨(R u96 Z1247 96),Z5686,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2162 u34 34),(R Z6742 u116 116),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3054,Z7565,Z3054,Z3054⟩⟩,⟨⟨Z353,Z5060,Z353,Z353⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5869,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u13 Z2313 13),(R Z6895 u116 116),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3264,(R Z7810 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z5198,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6144,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2473 112),Z7045,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3521⟩,⟨⟨(R u83 (R Z988 u81 81) 83),Z5362,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1990,(R Z6582 u118 118),Z1990,Z1990⟩,⟨Z2828,Z7265,Z2828,Z2828⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4925,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1333,Z5731,Z1333,Z1333⟩,⟨(R u11 Z2198 11),(R Z6795 u89 89),(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨Z3121,(R Z7711 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z472,Z5091,Z472,Z472⟩,⟨(R u96 Z1557 96),Z5962,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2347 u77 77),Z6951,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3326,(R (R Z7835 u116 116) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z723,Z5235,Z723,Z723⟩,⟨(R Z1812 u97 97),(R Z6190 u89 89),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2515 113),(R Z7120 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3561⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5455,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2020,(R Z6632 u116 116),Z2020,Z2020⟩,⟨(R (R Z2888 u116 116) u118 118),(R Z7283 u118 118),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1162 21),Z5540,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u112 Z2067 112),(R Z6688 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,Z7535,Z2991,Z2991⟩⟩,⟨⟨Z293,Z4974,Z293,Z293⟩,⟨(R u32 Z1425 32),Z5801,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2241 u75 75),Z6849,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3165,Z7769,Z3165,Z3165⟩⟩,⟨⟨(R Z507 u66 66),Z5142,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1604 96),Z6046,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),(R Z7004 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5268,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6366,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2647,(R Z7164 u118 118),Z2647,Z2647⟩,Z3665⟩⟩,⟨⟨⟨Z152,Z4799,Z152,Z152⟩,⟨(R u32 Z1218 32),Z5597,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2116,Z6724,Z2116,Z2116⟩,⟨Z3037,Z7551,Z3037,Z3037⟩⟩,⟨⟨Z330,Z5031,Z330,Z330⟩,⟨(R u13 Z1472 13),Z5849,(R u13 Z1472 13),(R u13 Z1472 13)⟩,⟨(R u112 Z2281 112),(R Z6872 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3235,Z7792,Z3235,Z3235⟩⟩,⟨⟨(R u11 Z567 11),Z5181,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u96 Z1648 96),Z6100,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R Z7024 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3445⟩,⟨⟨(R u83 Z969 83),Z5291,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1932,(R (R Z6516 u89 89) u118 118),Z1932,Z1932⟩,⟨Z2787,(R Z7240 u89 89),Z2787,Z2787⟩,Z3733⟩⟩,⟨⟨⟨Z176,Z4903,Z176,Z176⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5702,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2169,Z6746,Z2169,Z2169⟩,⟨Z3078,(R (R Z7699 u89 89) u116 116),Z3078,Z3078⟩⟩,⟨⟨Z377,Z5064,Z377,Z377⟩,⟨(R u32 Z1522 32),Z5883,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,(R Z6906 u89 89),Z2326,Z2326⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7818 u116 116) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z671,Z5203,Z671,Z671⟩,⟨Z1765,(R Z6152 u118 118),Z1765,Z1765⟩,⟨(R u112 Z2477 112),Z7049,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3528⟩,⟨⟨Z1015,Z5369,Z1015,Z1015⟩,⟨Z1999,Z6590,Z1999,Z1999⟩,⟨Z2833,Z7270,Z2833,Z2833⟩,Z3829⟩⟩,⟨⟨⟨Z259,Z4929,Z259,Z259⟩,⟨Z1351,Z5743,Z1351,Z1351⟩,⟨(R u11 Z2204 11),(R Z6800 u116 116),(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3133,(R Z7715 u89 89),Z3133,Z3133⟩⟩,⟨⟨Z476,Z5101,Z476,Z476⟩,⟨(R u96 Z1561 96),Z5994,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),Z6955,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3333,(R Z7840 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u13 (R u11 Z737 11) 13),Z5242,(R u13 (R u11 Z737 11) 13),(R u13 (R u11 Z737 11) 13)⟩,⟨(R Z1817 u97 97),Z6200,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z7124 u89 89),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3614⟩,⟨⟨(R u21 Z1101 21),Z5476,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2025,Z6646,Z2025,Z2025⟩,⟨(R u113 Z2924 113),Z7289,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4751,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u83 Z1180 83),Z5560,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u112 Z2074 112),Z6700,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2997 u114 114),Z7539,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z298 u66 66),Z4985,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1432 32),Z5811,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z6859,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3182,Z7774,Z3182,Z3182⟩⟩,⟨⟨(R u11 Z517 11),Z5146,(R u11 Z517 11),(R u11 Z517 11)⟩,⟨(R u96 Z1608 96),Z6066,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),(R Z7011 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3417⟩,⟨⟨Z883,Z5272,Z883,Z883⟩,⟨Z1905,(R Z6382 u118 118),Z1905,Z1905⟩,⟨(R u113 Z2724 113),Z7168,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3672⟩⟩,⟨⟨⟨Z158,Z4817,Z158,Z158⟩,⟨(R u96 Z1232 96),Z5652,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2133 u97 97),Z6729,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3044,(R Z7555 u116 116),Z3044,Z3044⟩⟩,⟨⟨Z336,Z5048,Z336,Z336⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5859,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z2295,(R Z6876 u118 118),Z2295,Z2295⟩,⟨Z3251,Z7802,Z3251,Z3251⟩⟩,⟨⟨(R Z613 u75 75),Z5185,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1652 96),Z6116,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),(R Z7028 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3452⟩,⟨⟨(R u83 Z979 83),Z5303,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨(R u98 Z1951 98),(R Z6526 u89 89),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2807,(R Z7244 u89 89),Z2807,Z2807⟩,Z3760⟩⟩,⟨⟨⟨Z186,Z4910,Z186,Z186⟩,⟨Z1315,Z5707,Z1315,Z1315⟩,⟨(R u98 Z2176 98),Z6755,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3100 u116 116),(R Z7703 u89 89),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z382,Z5068,Z382,Z382⟩,⟨(R u32 Z1532 32),Z5942,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,(R Z6911 u116 116),Z2333,Z2333⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7823 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u13 Z680 13),Z5212,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6160,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z7087,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3540⟩,⟨⟨(R u83 Z1021 83),Z5389,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z2009,(R Z6606 u116 116),Z2009,Z2009⟩,⟨Z2837,Z7274,Z2837,Z2837⟩,Z3852⟩⟩,⟨⟨⟨Z263,Z4933,Z263,Z263⟩,⟨(R Z1356 u89 89),Z5747,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2217,Z6804,Z2217,Z2217⟩,⟨Z3141,(R (R Z7719 u89 89) u116 116),Z3141,Z3141⟩⟩,⟨⟨(R Z484 u9 9),Z5110,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1575 32),(R Z6008 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),(R Z6983 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3341,(R Z7846 u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u11 Z742 11),Z5253,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R Z1844 u34 34),Z6208,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2612 113),(R Z7147 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3618⟩,⟨⟨Z1114,Z5487,Z1114,Z1114⟩,⟨Z2029,(R Z6658 u116 116),Z2029,Z2029⟩,⟨(R u113 Z2936 113),(R Z7514 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31737 ok31737)
